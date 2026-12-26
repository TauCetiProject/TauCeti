/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.GeneralLinear
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.InverseTranspose

/-!
# The similitudes of the dual form

Let `G` be the Gram matrix of a nondegenerate bilinear form over a field `k`. If `h` is a similitude
of `G`, so that `hᵀ G h = r G`, then its inverse transpose is a similitude of `(G⁻¹)ᵀ`, the Gram
matrix of the dual form in the dual basis, with multiplier `r⁻¹`. So the automorphism
`h ↦ (h⁻¹)ᵀ` of `GLₙ` carries the group `GSim(G)` of similitudes onto `GSim((G⁻¹)ᵀ)`. This file
states the equality for the Hopf ideals of the two groups in `O(GLₙ)`.

## Main results

* `TauCeti.GeneralLinear.comapOfSurjective_inverseTransposeCoordinateIso_similitudeHopfIdeal`: the
  inverse image of the ideal of `GSim(G)` under inverse transpose is that of `GSim((G⁻¹)ᵀ)`.
* `TauCeti.GeneralLinear.isAlt_toBilin'_inv_transpose`: the dual form of an alternating form is
  alternating.

## References

* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form.
-/

public section

open CategoryTheory
open scoped Matrix

universe u

namespace TauCeti.GeneralLinear

variable {k : Type u} [Field k] {n : ℕ} {G : Matrix (Fin n) (Fin n) k}

/-- The dual form of an alternating form is alternating, on Gram matrices. For a singular `G` the
inverse is zero by convention. -/
theorem isAlt_toBilin'_inv_transpose {R : Type*} [CommRing R] {G : Matrix (Fin n) (Fin n) R}
    (h : (Matrix.toBilin' G).IsAlt) : (Matrix.toBilin' G⁻¹ᵀ).IsAlt := by
  by_cases hG : IsUnit G.det
  swap
  · simp [Matrix.nonsing_inv_apply_not_isUnit G hG, LinearMap.BilinForm.isAlt_zero]
  intro x
  -- For `x = G y`, the value of the dual form at `x` is that of the form at `y`.
  have hx : G *ᵥ (G⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
  have hy := h (G⁻¹ *ᵥ x)
  rw [Matrix.toBilin'_apply', hx] at hy
  rwa [Matrix.toBilin'_apply', Matrix.mulVec_transpose, dotProduct_comm,
    ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- The inverse transpose of a similitude of `G` is a similitude of `(G⁻¹)ᵀ`, on Hopf ideals. -/
private theorem similitudeHopfIdeal_inv_transpose_le (hG : IsUnit G.det) :
    similitudeHopfIdeal G⁻¹ᵀ ≤
      (similitudeHopfIdeal G).comapOfSurjective (inverseTransposeCoordinateIso k n).hom.hom
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso k n).hom).2 := by
  have hG' : IsUnit (G⁻¹ᵀ).det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det G hG
  let π := Ideal.Quotient.mkₐ k (similitudeHopfIdeal G).toIdeal
  let θ : coordinateHopfAlgebra k n →ₐ[k] coordinateHopfAlgebra k n :=
    (inverseTransposeCoordinateIso k n).hom.hom
  -- The generic similitude `M` of `G`.
  obtain ⟨r, hr⟩ := (similitudeHopfIdeal_toIdeal_le_ker_iff hG π).mp (Ideal.Quotient.mkₐ_ker k _).ge
  have hle : (similitudeHopfIdeal G⁻¹ᵀ).toIdeal ≤ RingHom.ker
      (π.comp θ : coordinateHopfAlgebra k n →+*
        coordinateHopfAlgebra k n ⧸ (similitudeHopfIdeal G).toIdeal) := by
    refine (similitudeHopfIdeal_toIdeal_le_ker_iff hG' (π.comp θ)).mpr ⟨r⁻¹, ?_⟩
    rw [map_genericMatrix_comp_inverseTransposeCoordinateIso]
    set M := (genericMatrix k n).map π
    set Γ := G.map (algebraMap k (coordinateHopfAlgebra k n ⧸ (similitudeHopfIdeal G).toIdeal))
    have hΓ : IsUnit Γ.det := by
      have h := hG.map (algebraMap k (coordinateHopfAlgebra k n ⧸ (similitudeHopfIdeal G).toIdeal))
      rwa [RingHom.map_det, RingHom.mapMatrix_apply] at h
    have hinv : G⁻¹ᵀ.map (algebraMap k _) = Γ⁻¹ᵀ := by
      rw [Matrix.transpose_map]
      congr 1
      refine (Matrix.inv_eq_right_inv ?_).symm
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv G hG, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [hinv, Matrix.transpose_transpose]
    -- Invert and transpose `Mᵀ Γ M = r Γ`.
    have h := congrArg (fun X ↦ X⁻¹ᵀ) hr
    simp only [Matrix.mul_inv_rev, Matrix.transpose_mul] at h
    rw [← Units.smul_def, Matrix.inv_smul' (A := Γ) r hΓ, Matrix.transpose_smul] at h
    simpa [Matrix.mul_assoc, Matrix.transpose_nonsing_inv, Units.smul_def] using h
  intro x hx
  rw [HopfIdeal.mem_comapOfSurjective]
  exact HopfIdeal.mem_toIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hle hx))

/-- **Inverse transpose carries the similitudes of a form onto those of the dual form**: under the
automorphism `h ↦ (h⁻¹)ᵀ` of `GLₙ`, the inverse image of the Hopf ideal of `GSim(G)` is that of
`GSim((G⁻¹)ᵀ)`, for `G` invertible. -/
theorem comapOfSurjective_inverseTransposeCoordinateIso_similitudeHopfIdeal (hG : IsUnit G.det) :
    (similitudeHopfIdeal G).comapOfSurjective (inverseTransposeCoordinateIso k n).hom.hom
        (ConcreteCategory.bijective_of_isIso (inverseTransposeCoordinateIso k n).hom).2 =
      similitudeHopfIdeal G⁻¹ᵀ := by
  refine le_antisymm (fun x hx ↦ ?_) (similitudeHopfIdeal_inv_transpose_le hG)
  have hG' : IsUnit (G⁻¹ᵀ).det := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_nonsing_inv_det G hG
  -- The dual form of the dual form is `G`, and inverse transpose is an involution.
  have h := similitudeHopfIdeal_inv_transpose_le hG'
  rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
    Matrix.nonsing_inv_nonsing_inv G hG] at h
  have hx' := HopfIdeal.mem_comapOfSurjective.mp (h (HopfIdeal.mem_comapOfSurjective.mp hx))
  rwa [inverseTransposeCoordinateIso_hom_hom_apply_apply] at hx'

end TauCeti.GeneralLinear
