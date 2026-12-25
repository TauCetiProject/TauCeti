/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Bipartite

/-!
# Regression example: the bipartite exchange on a single edge

On a single edge with one-dimensional fibres and link `1`, the constant field `(d, d)` is invariant
under transport. Negating it at one end gives the field `(d, -d)`, whose connection matrix
`H = !![d, 1; -1, -d]` satisfies `H ^ 2 = (d ^ 2 - 1) • 1`, which is Hermitian for real `d`.
-/

public section

open Matrix SimpleGraph TauCeti
open scoped Matrix

namespace TauCeti.Examples.BipartiteExchange

/-- The links `1` along `0 → 1` and `-1` along `1 → 0` on the edge of `K₂`. -/
abbrev link : Matrix (Fin 2) (Fin 2) (Matrix (Fin 1) (Fin 1) ℂ) := !![0, 1; -1, 0]

/-- The two-colouring of the edge that distinguishes its ends. -/
abbrev ends : (completeGraph (Fin 2)).Coloring Bool :=
  Coloring.mk (fun v ↦ decide (v = 1)) fun {v w} h ↦ by
    fin_cases v <;> fin_cases w <;> simp_all

-- The field `(d, -d)` obtained from the constant field `d` has `H ^ 2 = (d ^ 2 - 1) • 1`.
example (d : ℂ) :
    connectionMatrix (fun v ↦ if ends v then -!![d] else !![d]) link ^ 2 =
      (d ^ 2 - 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) := by
  have h0 : ends 0 = false := rfl
  have h1 : ends 1 = true := rfl
  rw [sq]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [connectionMatrix_apply, Subsingleton.elim a 0, Subsingleton.elim b 0]
  fin_cases i <;> fin_cases j <;> simp [h0, h1] <;> ring

-- The constant field is invariant under transport, so the exchanged field is anti-invariant.
example (d : ℂ) : ∀ i j, (completeGraph (Fin 2)).Adj i j →
    (if ends i then -!![d] else !![d]) =
      -(link i j * (if ends j then -!![d] else !![d]) * (link i j)ᴴ) :=
  (ends.forall_adj_ite_neg_eq_neg_conj_iff (D := fun _ ↦ !![d])).2 fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

end TauCeti.Examples.BipartiteExchange
