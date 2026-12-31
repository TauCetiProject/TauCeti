/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ConnectionEnergy.Bipartite
public import TauCeti.Examples.Combinatorics.SimpleGraph.ConnectionEnergy

/-!
# Regression example: the bipartite exchange on a single edge

On a single edge with one-dimensional fibres and link `1`, the constant field `(d, d)` is invariant
under transport. Negating it at one end gives the field `(d, -d)`, whose connection matrix
`H = !![d, 1; -1, -d]` satisfies `H ^ 2 = (d ^ 2 - 1) • 1`, which is Hermitian for real `d`.
-/

public section

open Matrix SimpleGraph TauCeti TauCeti.Examples.ConnectionEnergy
open scoped Matrix

namespace TauCeti.Examples.BipartiteExchange

/-- The two-colouring of the edge that distinguishes its ends. -/
abbrev ends : (completeGraph (Fin 2)).Coloring Bool :=
  Coloring.mk (fun v ↦ decide (v = 1)) fun {v w} h ↦ by
    fin_cases v <;> fin_cases w <;> simp_all

-- The field `(d, -d)` obtained from the constant field `d` has `H ^ 2 = (d ^ 2 - 1) • 1`.
example (d : ℂ) :
    connectionMatrix (ends.negOn fun _ ↦ !![d]) edgeLink ^ 2 =
      (d ^ 2 - 1) • (1 : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℂ) := by
  have h0 : ends 0 = false := by simp [ends, Coloring.mk]
  have h1 : ends 1 = true := by simp [ends, Coloring.mk]
  rw [sq]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [connectionMatrix_apply, Subsingleton.elim a 0, Subsingleton.elim b 0]
  fin_cases i <;> fin_cases j <;> simp [h0, h1] <;> ring

-- The constant field is invariant under transport, so the exchanged field is anti-invariant.
example (d : ℂ) : ∀ i j, (completeGraph (Fin 2)).Adj i j →
    ends.negOn (fun _ ↦ !![d]) i =
      -(edgeLink i j * ends.negOn (fun _ ↦ !![d]) j * (edgeLink i j)ᴴ) :=
  (ends.forall_adj_negOn_eq_neg_conj_iff (D := fun _ ↦ !![d])).2 fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

end TauCeti.Examples.BipartiteExchange
