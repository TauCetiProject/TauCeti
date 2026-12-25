/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.Data.Matrix.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation

/-!
# Isometries that move a vector along an isotropic vector

Let `R` be a commutative ring with involution, `J` a hermitian matrix over `R` with the form
`h(x, y) = star x ⬝ᵥ J *ᵥ y`, and `τ` an element with `τ + star τ = 1`. Let `u` be isotropic and `z`
a vector with `h(u, z) = 1`. For a vector `e` for which `c = h(u, e)` is a unit, the **scaled
Eichler map** is the isometry
`x ↦ x + h(e - z, x) u - c⁻¹ h(u, x) (e - z + s u)`, with
`s = h(e - z, e) - τ (h(e, e) - h(z, z))`.
It carries `e` to `z` when `h(e, e) = h(z, z)`. So `e ↦ (scaled Eichler map of e)⁻¹` is a section,
over the vectors `e` with `h(u, e)` a unit, of the orbit map of `z` onto the quadric through `z`. No
division by `2` is needed, and the only denominator is `c`; so the section is integral wherever its
data are and `c` is an integral unit. Over a field with `2 ≠ 0`, the transvection
`Matrix.unitaryGroupOf.orbitSection` moves `e` to `z` instead when `h(e, e) = h(z, z)` and its
denominator `h(z, e) - (h(e, e) + h(z, z)) / 2` is nonzero.

If `c` is not a unit, the scaled Eichler map is the identity.

## Main definitions

* `Matrix.scaledEichlerMatrix J τ u z e`: the matrix of the scaled Eichler map.
* `Matrix.unitaryGroupOf.scaledEichler`: the scaled Eichler map in the unitary group of an
  invertible hermitian matrix.

## Main results

* `Matrix.conjTranspose_scaledEichlerMatrix_mul_mul`: it preserves `h`.
* `Matrix.scaledEichlerMatrix_mulVec_self`, `Matrix.unitaryGroupOf.inv_scaledEichler_mulVec`: it
  carries `e` to `z`, and its inverse carries `z` to `e`, when `h(e, e) = h(z, z)` and `h(u, e)` is
  a unit.
* `Matrix.scaledEichlerMatrix_of_not_isUnit`, `Matrix.unitaryGroupOf.scaledEichler_of_not_isUnit`:
  it is the identity when `h(u, e)` is not a unit.
* `Matrix.scaledEichlerMatrix_mem_matrix`: over a star-stable subring that contains the data and
  the inverse of `h(u, e)`, its entries lie in the subring.

## Attribution

Adapted from `New.topEichlerMatrix`, `New.gram_topEichlerMatrix`, `New.topEichler` and
`New.orbitPoint_topEichler` in `src/Lib/SiegelWeil/OneVector/FinitePlaceDensity.lean`, and from
`New.Floors.IntegralPlace.topEichler_mem_unitaryLevel_one` in
`src/New/Spanning/Frames/StandardLevel.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
The source treats the split form over a finite product of local fields and the last frame vector.
-/

public section

namespace Matrix

variable {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
  {J : Matrix n n R} {u z e : n → R} {τ : R}

/-- The matrix of the scaled Eichler map. Write `h(x, y) = star x ⬝ᵥ J *ᵥ y`, `c = h(u, e)` and
`s = h(e - z, e) - τ (h(e, e) - h(z, z))`. The map sends `x` to
`x + h(e - z, x) u - c⁻¹ h(u, x) (e - z + s u)` when `c` is a unit, and is the identity
otherwise. -/
noncomputable def scaledEichlerMatrix (J : Matrix n n R) (τ : R) (u z e : n → R) :
    Matrix n n R :=
  1 + Ring.inverse (star u ⬝ᵥ J *ᵥ e) • (vecMulVec ((star u ⬝ᵥ J *ᵥ e) • u) (star (e - z) ᵥ* J) -
    vecMulVec (e - z + (star (e - z) ⬝ᵥ J *ᵥ e -
      τ * (star e ⬝ᵥ J *ᵥ e - star z ⬝ᵥ J *ᵥ z)) • u) (star u ᵥ* J))

theorem scaledEichlerMatrix_def : scaledEichlerMatrix J τ u z e =
    1 + Ring.inverse (star u ⬝ᵥ J *ᵥ e) • (vecMulVec ((star u ⬝ᵥ J *ᵥ e) • u) (star (e - z) ᵥ* J) -
      vecMulVec (e - z + (star (e - z) ⬝ᵥ J *ᵥ e -
        τ * (star e ⬝ᵥ J *ᵥ e - star z ⬝ᵥ J *ᵥ z)) • u) (star u ᵥ* J)) := (rfl)

/-- The scaled Eichler map on vectors. -/
theorem scaledEichlerMatrix_mulVec (x : n → R) : scaledEichlerMatrix J τ u z e *ᵥ x =
    x + Ring.inverse (star u ⬝ᵥ J *ᵥ e) • (((star u ⬝ᵥ J *ᵥ e) * (star (e - z) ⬝ᵥ J *ᵥ x)) • u -
      (star u ⬝ᵥ J *ᵥ x) • (e - z + (star (e - z) ⬝ᵥ J *ᵥ e -
        τ * (star e ⬝ᵥ J *ᵥ e - star z ⬝ᵥ J *ᵥ z)) • u)) := by
  simp only [scaledEichlerMatrix_def, add_mulVec, one_mulVec, smul_mulVec, sub_mulVec,
    vecMulVec_mulVec, ← dotProduct_mulVec, op_smul_eq_smul]
  module

/-- If `h(u, e)` is not a unit, the scaled Eichler map is the identity. -/
theorem scaledEichlerMatrix_of_not_isUnit (hc : ¬IsUnit (star u ⬝ᵥ J *ᵥ e)) :
    scaledEichlerMatrix J τ u z e = 1 := by
  simp [scaledEichlerMatrix_def, Ring.inverse_non_unit _ hc]

/-- If `u` is isotropic with `h(u, z) = 1` and `τ + star τ = 1`, the scaled Eichler map preserves
the hermitian form `h`. -/
theorem conjTranspose_scaledEichlerMatrix_mul_mul (hJ : J.IsHermitian)
    (hu : star u ⬝ᵥ J *ᵥ u = 0) (huz : star u ⬝ᵥ J *ᵥ z = 1) (hτ : τ + star τ = 1) :
    (scaledEichlerMatrix J τ u z e)ᴴ * J * scaledEichlerMatrix J τ u z e = J := by
  by_cases hc : IsUnit (star u ⬝ᵥ J *ᵥ e)
  swap
  · simp [scaledEichlerMatrix_of_not_isUnit hc]
  have h_isometry (x y : n → R) : star (scaledEichlerMatrix J τ u z e *ᵥ x) ⬝ᵥ
      J *ᵥ (scaledEichlerMatrix J τ u z e *ᵥ y) = star x ⬝ᵥ J *ᵥ y := by
    have hs (v w : n → R) : star v ⬝ᵥ J *ᵥ w = star (star w ⬝ᵥ J *ᵥ v) :=
      (hJ.star_dotProduct_mulVec_comm w v).symm
    have h1 := Ring.inverse_mul_cancel _ hc
    have h2 := congrArg star h1
    simp only [scaledEichlerMatrix_mulVec]
    set r := Ring.inverse (star u ⬝ᵥ J *ᵥ e)
    simp only [star_add, star_sub, star_smul, mulVec_add, mulVec_sub, mulVec_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_mul', hu, huz] at h1 h2 ⊢
    rw [hs x u, hs e u, hs z u, hs x e, hs x z, hs z e] at *
    have he := hs e e
    have hz := hs z z
    simp only [star_star, huz, star_one] at *
    grind
  ext i j
  rw [conjTranspose_mul_mul_apply, ← mulVec_single_one, ← mulVec_single_one, h_isometry]
  simp

/-- The scaled Eichler map carries `e` to `z` when `e` and `z` have the same norm and `h(u, e)` is a
unit. -/
theorem scaledEichlerMatrix_mulVec_self (he : star e ⬝ᵥ J *ᵥ e = star z ⬝ᵥ J *ᵥ z)
    (hc : IsUnit (star u ⬝ᵥ J *ᵥ e)) : scaledEichlerMatrix J τ u z e *ᵥ e = z := by
  rw [scaledEichlerMatrix_mulVec, he, sub_self, mul_zero, sub_zero]
  set c := star u ⬝ᵥ J *ᵥ e
  set s := star (e - z) ⬝ᵥ J *ᵥ e
  have h : (c * s) • u - c • (e - z + s • u) = c • (z - e) := by module
  rw [h, smul_smul, Ring.inverse_mul_cancel _ hc, one_smul, add_sub_cancel]

namespace unitaryGroupOf

/-- The **scaled Eichler map** as an element of the unitary group of an invertible hermitian matrix
`J`, for an isotropic `u` with `h(u, z) = 1` and `τ + star τ = 1`. It carries `e` to `z` when
`h(e, e) = h(z, z)` and `h(u, e)` is a unit. -/
noncomputable def scaledEichler (hJ : J.IsHermitian) (hJu : IsUnit J)
    (hu : star u ⬝ᵥ J *ᵥ u = 0) (huz : star u ⬝ᵥ J *ᵥ z = 1) (hτ : τ + star τ = 1) (e : n → R) :
    unitaryGroupOf J :=
  ofMatrix hJu (scaledEichlerMatrix J τ u z e)
    (conjTranspose_scaledEichlerMatrix_mul_mul hJ hu huz hτ)

variable (hJ : J.IsHermitian) (hJu : IsUnit J) (hu : star u ⬝ᵥ J *ᵥ u = 0)
  (huz : star u ⬝ᵥ J *ᵥ z = 1) (hτ : τ + star τ = 1)

@[simp]
theorem val_scaledEichler : ((scaledEichler hJ hJu hu huz hτ e : GL n R) : Matrix n n R) =
    scaledEichlerMatrix J τ u z e :=
  val_ofMatrix ..

/-- If `h(u, e)` is not a unit, the scaled Eichler map is the identity. -/
theorem scaledEichler_of_not_isUnit (hc : ¬IsUnit (star u ⬝ᵥ J *ᵥ e)) :
    scaledEichler hJ hJu hu huz hτ e = 1 := by
  refine unitaryGroupOf.ext ?_
  rw [val_scaledEichler, scaledEichlerMatrix_of_not_isUnit hc, Subgroup.coe_one, Units.val_one]

/-- The inverse of the scaled Eichler map carries `z` to `e` when `h(e, e) = h(z, z)` and `h(u, e)`
is a unit. -/
theorem inv_scaledEichler_mulVec (he : star e ⬝ᵥ J *ᵥ e = star z ⬝ᵥ J *ᵥ z)
    (hc : IsUnit (star u ⬝ᵥ J *ᵥ e)) :
    (((scaledEichler hJ hJu hu huz hτ e)⁻¹ : unitaryGroupOf J) : GL n R).val *ᵥ z = e := by
  have h := scaledEichlerMatrix_mulVec_self (τ := τ) he hc
  rw [← val_scaledEichler hJ hJu hu huz hτ] at h
  refine (congrArg (_ *ᵥ ·) h.symm).trans ?_
  rw [Subgroup.coe_inv, GeneralLinearGroup.inv_mulVec_mulVec]

end unitaryGroupOf

/-- The scaled Eichler map has integral entries when `J`, `τ`, `u`, `z` and `e` are integral and
`h(u, e)` is a unit of `O`. -/
theorem scaledEichlerMatrix_mem_matrix {O : Subring R} (hO : ∀ x ∈ O, star x ∈ O)
    (hJ : J ∈ O.matrix) (hτ : τ ∈ O) (hu : ∀ i, u i ∈ O) (hz : ∀ i, z i ∈ O) (he : ∀ i, e i ∈ O)
    (hc : Ring.inverse (star u ⬝ᵥ J *ᵥ e) ∈ O) : scaledEichlerMatrix J τ u z e ∈ O.matrix := by
  have hv (i : n) : (e - z) i ∈ O := O.sub_mem (he i) (hz i)
  have h {v w : n → R} (hv : ∀ i, v i ∈ O) (hw : ∀ i, w i ∈ O) :=
    star_dotProduct_mulVec_mem hO (Subring.mem_matrix.1 hJ) hv hw
  have h_row {w : n → R} (hw : ∀ i, w i ∈ O) (j : n) : (star w ᵥ* J) j ∈ O :=
    TauCeti.dotProduct_mem (fun i ↦ hO _ (hw i)) fun i ↦ Subring.mem_matrix.1 hJ i j
  rw [scaledEichlerMatrix_def]
  refine add_mem (one_mem _) (Subring.mem_matrix.2 fun i j ↦ ?_)
  rw [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, vecMulVec_apply, smul_eq_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine O.mul_mem hc (O.sub_mem ?_ ?_)
  · exact O.mul_mem (O.mul_mem (h hu he) (hu i)) (h_row hv j)
  · exact O.mul_mem (O.add_mem (hv i) (O.mul_mem (O.sub_mem (h hv he)
      (O.mul_mem hτ (O.sub_mem (h he he) (h hz hz)))) (hu i))) (h_row hu j)

end Matrix
