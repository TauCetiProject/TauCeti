/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
-- Identify the sheafification unit through the named symmetric-power and adjunction comparisons.
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import all TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Sectionwise symmetric tensors in symmetric powers of sheaves

The sheafification unit sends a sectionwise symmetric tensor to a section of the symmetric
power sheaf. These maps are natural and preserve homogeneous multiplication. This provides
the multiplicative comparison needed to compute symmetric algebras on affine opens.
-/

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace SheafOfModules

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {R : Sheaf J CommRingCat.{u}}

/-- The canonical map from sectionwise symmetric tensors to the underlying presheaf of the
symmetric power sheaf: the sheafification unit followed by `symmetricPowerIso.inv`. -/
def symmetricPowerUnit (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    (PresheafOfModulesOfCommRing.symmetricPower n).obj M.val ⟶
      ((symmetricPower R n).obj M).val :=
  (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app _ ≫
    (SheafOfModules.forget (ringCatSheaf R)).map (symmetricPowerIso n M).inv

/-- The defining equation of `symmetricPowerUnit`. -/
lemma symmetricPowerUnit_def (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) :
    symmetricPowerUnit n M =
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction R).unit.app _ ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (symmetricPowerIso n M).inv :=
  (rfl)

/-- On sections, `symmetricPowerUnit` is the defining sheafification map. -/
@[simp]
lemma symmetricPowerUnit_app (n : ℕ) (M : SheafOfModules.{u} (ringCatSheaf R)) (U : Cᵒᵖ)
    (x : (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val U).symmetricPower n) :
    PresheafOfModules.Hom.app' (R := R.obj) (symmetricPowerUnit n M) U x =
      (symmetricPowerIso n M).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit.app
          ((PresheafOfModulesOfCommRing.symmetricPower n).obj M.val)).app U x) :=
  (rfl)

/-- The canonical map from sectionwise symmetric tensors is natural in the sheaf. -/
@[reassoc]
lemma symmetricPowerUnit_naturality (n : ℕ) {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) :
    (PresheafOfModulesOfCommRing.symmetricPower n).map φ.val ≫ symmetricPowerUnit n N =
      symmetricPowerUnit n M ≫ ((symmetricPower R n).map φ).val := by
  ext U x
  exact (symmetricPower_map_val_app_unit n φ U x).symm

/-- The sheafification maps on symmetric powers preserve homogeneous multiplication, through
the tensor comparison of the forgetful functor from sheaves to presheaves. -/
@[reassoc]
lemma symmetricPowerUnit_mul (M : SheafOfModules.{u} (ringCatSheaf R)) (i j : ℕ) :
    (symmetricPowerUnit i M ⊗ₘ symmetricPowerUnit j M) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) _ _ ≫
          (symmetricPowerMul M i j).val =
      PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j ≫
        symmetricPowerUnit (i + j) M := by
  rw [symmetricPowerUnit_def, symmetricPowerUnit_def, symmetricPowerMul_def, symmetricPowerUnit_def]
  exact TauCeti.SheafOfModules.sheafificationUnit_tensor_comp (R := R)
    (symmetricPowerIso i M) (symmetricPowerIso j M) (symmetricPowerIso (i + j) M)
    (PresheafOfModulesOfCommRing.symmetricPowerMul M.val i j)

end

end SheafOfModules
