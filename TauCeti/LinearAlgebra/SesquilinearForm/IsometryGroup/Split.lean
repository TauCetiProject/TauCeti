/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
public import TauCeti.Algebra.Group.Subgroup.Prod
public import TauCeti.Algebra.Group.Subgroup.SplitKernel
import TauCeti.Algebra.Group.Prod
import TauCeti.Algebra.Group.Units.Prod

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
  [AddCommMonoid N] [Module (F × F) N]
  (B : V →ₛₗ[((RingEquiv.prodComm : F × F ≃+* F × F) : F × F →+* F × F)] V →ₗ[F × F] N)

variable [SMul F N] [IsScalarTower F (F × F) N] in
/-- The scalar `(1, c)` has multiplier `c` for the exchange involution. -/
theorem apply_split_smul_eq (c : F) (x y : V) :
    B (((1 : F), c) • x) (((1 : F), c) • y) = c • B x y := by
  rw [B.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_smul,
    ← IsScalarTower.algebraMap_smul (A := F × F) c]
  simp [Prod.mk_mul_mk]

variable [DistribMulAction F N] [IsScalarTower F (F × F) N]

/-- Over the split algebra a similitude is an isometry and an independent multiplier.
The isometry is obtained by removing the scalar `(1, c)` for the recorded multiplier `c`. -/
def splitSimilitudeEquiv : B.similitudeGroup F ≃* B.isometryGroup × Fˣ :=
  let u : Fˣ →* (F × F)ˣ := MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr _ _)
  let scale := (DistribMulAction.toModuleAut (F × F) V).comp u
  let s : Fˣ →* B.similitudeGroup F :=
    (scale.prod (MonoidHom.id Fˣ)).codRestrict _ fun c ↦
      mem_similitudeGroup_iff.mpr fun x y ↦ B.apply_split_smul_eq c x y
  have hc (g : (B.similitudeMultiplier F).ker) (c : Fˣ) : Commute (s c) g.val := by
    refine Subtype.ext (Prod.ext (LinearEquiv.ext fun x ↦ ?_) (mul_comm _ _))
    exact (map_smul g.val.val.1 ((1 : F), (c : F)) x).symm
  let e : (B.similitudeMultiplier F).ker ≃* B.isometryGroup :=
    Subgroup.kerSndEquiv (B.similitudeMultiplier_apply F) fun g ↦ by
      simp [mem_similitudeGroup_iff, mem_isometryGroup_iff]
  ((B.similitudeMultiplier F).mulEquivKerProdOfRightInverse s
    (fun c ↦ B.similitudeMultiplier_apply F (s c)) hc).trans
    (e.prodCongr (.refl _))

/-- The normalized isometry acts by removing the multiplier on the second summand. -/
@[simp]
theorem coe_splitSimilitudeEquiv_fst_apply (p : B.similitudeGroup F) (v : V) :
    (B.splitSimilitudeEquiv p).1.val v = ((1 : F), (↑p.val.2⁻¹ : F)) • p.val.1 v := by
  simp [splitSimilitudeEquiv, Units.smul_def,
    ← map_inv MulEquiv.prodUnits.symm ((1 : Fˣ), p.val.2)]

/-- The second factor is the recorded multiplier. -/
@[simp]
theorem splitSimilitudeEquiv_snd (p : B.similitudeGroup F) :
    (B.splitSimilitudeEquiv p).2 = p.val.2 := by
  simp [splitSimilitudeEquiv]

/-- Recover the similitude by scaling the second summand of the isometry. -/
@[simp]
theorem coe_splitSimilitudeEquiv_symm_fst_apply (p : B.isometryGroup × Fˣ) (v : V) :
    (B.splitSimilitudeEquiv.symm p).val.1 v = ((1 : F), (p.2 : F)) • p.1.val v := by
  simp [splitSimilitudeEquiv, Units.smul_def]

/-- The inverse splitting realizes any prescribed multiplier. -/
@[simp]
theorem coe_splitSimilitudeEquiv_symm_snd (p : B.isometryGroup × Fˣ) :
    (B.splitSimilitudeEquiv.symm p).val.2 = p.2 := by
  simp [splitSimilitudeEquiv]

/-- Isometries are the first factor of the split similitude group. -/
@[simp]
theorem splitSimilitudeEquiv_isometryToSimilitude (g : B.isometryGroup) :
    B.splitSimilitudeEquiv (B.isometryToSimilitude F g) = (g, 1) := by
  refine Prod.ext (Subtype.ext (LinearEquiv.ext fun v ↦ ?_)) ?_
  · rw [coe_splitSimilitudeEquiv_fst_apply, coe_isometryToSimilitude]
    simp [Prod.mk_one_one]
  · rw [splitSimilitudeEquiv_snd, coe_isometryToSimilitude]

end LinearMap
