import Mathlib

def wishpool_target_prop : Prop :=
  let hasDecomposition : (n : ℕ) → SimpleGraph (Fin n) → ℕ → Prop :=
    fun n G k =>
      ∃ (m : ℕ) (cycleLength : Fin m → ℕ)
        (vertex : (i : Fin m) → Fin (cycleLength i) → Fin n)
        (color : Fin m → Fin k),
        let usesEdge : Fin m → Fin n → Fin n → Prop :=
          fun i u v =>
            ∃ a b : Fin (cycleLength i),
              b.val = (a.val + 1) % cycleLength i ∧
                ((vertex i a = u ∧ vertex i b = v) ∨
                  (vertex i a = v ∧ vertex i b = u))
        (∀ i : Fin m,
          4 ≤ cycleLength i ∧ Even (cycleLength i) ∧ Function.Injective (vertex i)) ∧
        (∀ u v : Fin n, G.Adj u v ↔ ∃ i : Fin m, usesEdge i u v) ∧
        (∀ (i j : Fin m) (u v : Fin n), usesEdge i u v → usesEdge j u v → i = j) ∧
        (∀ (i j : Fin m), i ≠ j → color i = color j →
          ∀ (a : Fin (cycleLength i)) (b : Fin (cycleLength j)), vertex i a ≠ vertex j b)
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (decAdj : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := decAdj
    G.Connected ∧
      (∀ v : Fin n, (G.neighborFinset v).card = 4) ∧
      (∃ k : ℕ, hasDecomposition n G k) ∧
      ¬ hasDecomposition n G 3
