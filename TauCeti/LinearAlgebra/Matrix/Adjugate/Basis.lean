/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Cramer's rule in the coordinates of a basis

Let `b` be a basis of a module `F`, let `v` be a family of `p` vectors of `F`, and let `σ` pick
`p` coordinates. Write `A` for the `p × p` matrix of the coordinates `σ` of the vectors `v`.
Combining the vectors `v i` by a row of the adjugate of `A` gives, in the basis `b`, the
determinants of `A` with the corresponding column replaced by another coordinate column: this is
Cramer's rule, applied to each coordinate.

## Main results

* `Module.Basis.sum_adjugate_smul_eq_sum_det_updateCol_smul`: Cramer's rule in coordinates.

## References

* M. Raynaud and L. Gruson, *Critères de platitude et de projectivité*, Première partie, proof of
  Lemme 5.4.2, which applies this to the relations of a presentation.
-/

public section

namespace Module.Basis

variable {R F ι : Type*} [CommRing R] [AddCommGroup F] [Module R F] (b : Basis ι R F)

/-- **Cramer's rule in coordinates.** Combining the vectors `v i` by row `j₀` of the adjugate of
their coordinate matrix `A = (b.coord (σ j) (v i))` gives, in the basis `b`, the determinants of
`A` with column `j₀` replaced by another coordinate column. Here `T` is a finite set of indices
containing the coordinates of the `v i`. -/
theorem sum_adjugate_smul_eq_sum_det_updateCol_smul {p : ℕ} (σ : Fin p → ι) (v : Fin p → F)
    (j₀ : Fin p) {T : Finset ι} (hT : ∀ i, (b.repr (v i)).support ⊆ T) :
    ∑ i, (Matrix.of fun i j ↦ b.coord (σ j) (v i)).adjugate j₀ i • v i =
      ∑ l ∈ T, ((Matrix.of fun i j ↦ b.coord (σ j) (v i)).updateCol j₀
        fun i ↦ b.coord l (v i)).det • b l := by
  simp_rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct,
    Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum]
  conv_lhs => rw [← b.linearCombination_repr (v i),
    Finsupp.linearCombination_apply_of_mem_supported R (Finset.coe_subset.2 (hT i))]
  simp

end Module.Basis
