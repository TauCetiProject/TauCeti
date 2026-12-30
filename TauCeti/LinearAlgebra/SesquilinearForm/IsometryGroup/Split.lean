/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Algebra.Group.Units.Prod
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Splitting the multiplier of a similitude over the exchange algebra

For a sesquilinear form over `F × F` with the exchange involution, the scalar `(1, c)`
multiplies the form by `c`. These scalars commute with every linear map and split the
multiplier, giving a direct product of the isometry group with `Fˣ`. Choosing the scalar
on the second summand keeps the action on the first summand unchanged. This is useful
for describing the general unitary group in split coordinates.

The splitting works for degenerate forms as well, since a similitude records its multiplier.
-/

public section

namespace LinearMap

variable {F V N : Type*} [CommSemiring F] [AddCommMonoid V] [Module (F × F) V]
  [AddCommMonoid N] [Module (F × F) N] [Module F N] [IsScalarTower F (F × F) N]
  (B : V →ₛₗ[((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F)] V →ₗ[F × F] N)

/-- The scalar `(1, c)` has multiplier `c` for the exchange involution. -/
theorem apply_split_smul_eq (c : F) (x y : V) :
    B (((1 : F), c) • x) (((1 : F), c) • y) = c • B x y := by
  rw [B.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_smul,
    ← IsScalarTower.algebraMap_smul (A := F × F) c]
  simp [Prod.mk_mul_mk]

/-- Over the split algebra a similitude is an isometry and an independent multiplier.
The isometry is obtained by removing the scalar `(1, c)` for the recorded multiplier `c`. -/
def splitSimilitudeEquiv : B.similitudeGroup F ≃* B.isometryGroup × Fˣ where
  toFun p := (⟨LinearEquiv.smulOfUnit (MulEquiv.prodUnits.symm (1, p.val.2⁻¹)) * p.val.1,
    mem_isometryGroup_iff.mpr fun x y ↦ by
      simp only [mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply,
        MulEquiv.val_prodUnits_symm_apply, Units.val_one, apply_split_smul_eq,
        similitudeGroup_map_app, ← Units.smul_def, inv_smul_smul]⟩, p.val.2)
  invFun p := ⟨(LinearEquiv.smulOfUnit (MulEquiv.prodUnits.symm (1, p.2)) * p.1.val, p.2),
    mem_similitudeGroup_iff.mpr fun x y ↦ by
      simp only [mul_apply_eq_comp, LinearEquiv.smulOfUnit_apply,
        MulEquiv.val_prodUnits_symm_apply, Units.val_one, apply_split_smul_eq,
        isometryGroup_map_app, Units.smul_def]⟩
  left_inv p := by
    refine Subtype.ext (Prod.ext (LinearEquiv.ext fun x ↦ ?_) rfl)
    simp [smul_smul, Prod.mk_mul_mk, Prod.mk_one_one]
  right_inv p := by
    refine Prod.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_)) rfl
    simp [smul_smul, Prod.mk_mul_mk, Prod.mk_one_one]
  map_mul' p q := by
    refine Prod.ext (Subtype.ext (LinearEquiv.ext fun x ↦ ?_)) rfl
    simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, mul_apply_eq_comp,
      LinearEquiv.smulOfUnit_apply, MulEquiv.val_prodUnits_symm_apply, map_smul, smul_smul,
      Prod.mk_mul_mk, Units.val_one, one_mul, mul_inv_rev, Units.val_mul]

/-- The normalized isometry acts by removing the multiplier on the second summand. -/
@[simp]
theorem coe_splitSimilitudeEquiv_fst_apply (p : B.similitudeGroup F) (v : V) :
    (B.splitSimilitudeEquiv p).1.val v = ((1 : F), (↑p.val.2⁻¹ : F)) • p.val.1 v := by
  simp [splitSimilitudeEquiv]

/-- The second factor is the recorded multiplier. -/
@[simp]
theorem splitSimilitudeEquiv_snd (p : B.similitudeGroup F) :
    (B.splitSimilitudeEquiv p).2 = p.val.2 := (rfl)

/-- Recover the similitude by scaling the second summand of the isometry. -/
@[simp]
theorem coe_splitSimilitudeEquiv_symm_fst_apply (p : B.isometryGroup × Fˣ) (v : V) :
    (B.splitSimilitudeEquiv.symm p).val.1 v = ((1 : F), (p.2 : F)) • p.1.val v := by
  simp [splitSimilitudeEquiv]

/-- The inverse splitting realizes any prescribed multiplier. -/
@[simp]
theorem coe_splitSimilitudeEquiv_symm_snd (p : B.isometryGroup × Fˣ) :
    (B.splitSimilitudeEquiv.symm p).val.2 = p.2 := (rfl)

/-- Isometries are the first factor of the split similitude group. -/
@[simp]
theorem splitSimilitudeEquiv_isometryToSimilitude (g : B.isometryGroup) :
    B.splitSimilitudeEquiv (B.isometryToSimilitude F g) = (g, 1) := by
  refine Prod.ext (Subtype.ext (LinearEquiv.ext fun v ↦ ?_)) ?_
  · rw [coe_splitSimilitudeEquiv_fst_apply, coe_isometryToSimilitude]
    simp [Prod.mk_one_one]
  · rw [splitSimilitudeEquiv_snd, coe_isometryToSimilitude]

end LinearMap
