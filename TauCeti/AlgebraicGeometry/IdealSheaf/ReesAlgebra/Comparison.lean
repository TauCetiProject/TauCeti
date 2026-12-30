/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.ReesAlgebra.Spectrum

/-!
# Comparison of Rees schemes for nested ideals

An inclusion of ideal sheaves induces a degree-preserving map of Rees algebras and a
contravariant affine morphism of their relative spectra.
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)

@[reassoc]
private theorem pow_sheafHomOfLE_sheafιUnit (n : ℕ) :
    (I ^ n).sheafHomOfLE (pow_le_pow_left₀ bot_le h n) ≫
      (J ^ n).sheafιUnit = (I ^ n).sheafιUnit := by
  simpa only [sheafιUnit_def] using
    (I ^ n).sheafHomOfLE_sheafι (pow_le_pow_left₀ bot_le h n)

private theorem reesOne_sheafHomOfLE :
    I.reesOne ≫ (I ^ 0).sheafHomOfLE (pow_le_pow_left₀ bot_le h 0) = J.reesOne := by
  rw [← cancel_mono (J ^ 0).sheafιUnit, Category.assoc, pow_sheafHomOfLE_sheafιUnit h,
    reesOne_sheafιUnit, reesOne_sheafιUnit]

private theorem reesMul_sheafHomOfLE (i j : ℕ) :
    ((I ^ i).sheafHomOfLE (pow_le_pow_left₀ bot_le h i) ⊗ₘ
      (I ^ j).sheafHomOfLE (pow_le_pow_left₀ bot_le h j)) ≫ J.reesMul i j =
      I.reesMul i j ≫ (I ^ (i + j)).sheafHomOfLE (pow_le_pow_left₀ bot_le h (i + j)) := by
  simp only [← cancel_mono (J ^ (i + j)).sheafιUnit, Category.assoc,
    pow_sheafHomOfLE_sheafιUnit h, reesMul_sheafιUnit, tensorHom_comp_tensorHom_assoc]

/-- Inclusion of ideal sheaves induces a map on Rees algebras by inclusion in every degree. -/
def reesAlgebraHomOfLE : I.reesAlgebra ⟶ J.reesAlgebra :=
  GradedQuasicoherentAlgebra.homMkOfEq I.reesAlgebra_obj_X J.reesAlgebra_obj_X
    I.one_reesAlgebra J.one_reesAlgebra I.mul_reesAlgebra J.mul_reesAlgebra
    (fun n ↦ (I ^ n).sheafHomOfLE (pow_le_pow_left₀ bot_le h n))
    (reesOne_sheafHomOfLE h) (reesMul_sheafHomOfLE h)

/-- The degree-`n` component of the Rees comparison is the inclusion `Iⁿ ⊆ Jⁿ`. -/
@[simp]
theorem reesAlgebraHomOfLE_hom_hom_hom (n : ℕ) :
    (reesAlgebraHomOfLE h).hom.hom.hom n =
      eqToHom (congrFun I.reesAlgebra_obj_X n) ≫
        (I ^ n).sheafHomOfLE (pow_le_pow_left₀ bot_le h n) ≫
        eqToHom (congrFun J.reesAlgebra_obj_X n).symm :=
  GradedQuasicoherentAlgebra.homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n

local notation "total" => GradedQuasicoherentAlgebra.toQuasicoherentAlgebra

/-- In affine polynomial coordinates the comparison keeps the underlying polynomial. -/
@[simp]
theorem coe_reesAlgebraTotalSectionsEquiv_homOfLE {U : X.Opens} (hU : IsAffineOpen U)
    (x : Γ(((total).obj I.reesAlgebra).obj.X, U)) :
    (J.reesAlgebraTotalSectionsEquiv hU
      (((total).map (reesAlgebraHomOfLE h)).hom.hom.hom.app U x) :
        Polynomial Γ(X, U)) =
      (I.reesAlgebraTotalSectionsEquiv hU x : Polynomial Γ(X, U)) := by
  erw [← CommMon.sectionsAlgHom_apply]
  let e := GradedQuasicoherentAlgebra.gradedSectionsEquiv I.reesAlgebra U hU
  obtain ⟨y, rfl⟩ := e.surjective x
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, ZeroMemClass.coe_zero]
  | of n s =>
    simp only [e, GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply,
      GradedQuasicoherentAlgebra.gradedSectionsHom_of, CommMon.sectionsAlgHom_apply]
    have hmap := congr($(GradedQuasicoherentAlgebra.ιTotal_toQuasicoherentAlgebra_map
      (reesAlgebraHomOfLE h) n).app U s)
    erw [hmap, coe_reesAlgebraTotalSectionsEquiv_ιTotal_app,
      coe_reesAlgebraTotalSectionsEquiv_ιTotal_app]
    congr 1
    have hc : (reesAlgebraHomOfLE h).hom.hom.hom n ≫
        eqToHom (congrFun J.reesAlgebra_obj_X n) ≫ (J ^ n).sheafιUnit =
          eqToHom (congrFun I.reesAlgebra_obj_X n) ≫ (I ^ n).sheafιUnit := by
      erw [reesAlgebraHomOfLE_hom_hom_hom, Category.assoc, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, pow_sheafHomOfLE_sheafιUnit h]
      rfl
    have happ := congrArg (fun a ↦ a.app U s) hc
    erw [sheafιUnit_def, sheafιUnit_def, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply] at happ
    exact happ
  | add y z hy hz => simp only [map_add, Subalgebra.coe_add, hy, hz]

/-- The map from the affine Rees scheme of the larger ideal to that of the smaller ideal. -/
def reesSpecMapOfLE : J.reesSpec ⟶ I.reesSpec :=
  eqToHom J.reesSpec_def ≫ CommMon.relativeSpecMap
    (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (reesAlgebraHomOfLE h)).hom ≫
      eqToHom I.reesSpec_def.symm

/-- The comparison of affine Rees schemes is induced by the map of their total Rees algebras. -/
theorem reesSpecMapOfLE_def :
    reesSpecMapOfLE h = eqToHom J.reesSpec_def ≫
      CommMon.relativeSpecMap
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map (reesAlgebraHomOfLE h)).hom ≫
        eqToHom I.reesSpec_def.symm :=
  (rfl)

/-- The comparison of affine Rees schemes lies over the base scheme. -/
@[reassoc (attr := simp)]
theorem reesSpecMapOfLE_toBase :
    reesSpecMapOfLE h ≫ I.reesSpecToBase = J.reesSpecToBase := by
  rw [reesSpecMapOfLE_def, I.reesSpecToBase_def, J.reesSpecToBase_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    CommMon.relativeSpecMap_relativeSpecToBase]

/-- The comparison of affine Rees schemes for nested ideals is affine. -/
instance isAffineHom_reesSpecMapOfLE : IsAffineHom (reesSpecMapOfLE h) := by
  have : IsAffineHom (reesSpecMapOfLE h ≫ I.reesSpecToBase) := by
    rw [reesSpecMapOfLE_toBase]
    infer_instance
  exact IsAffineHom.of_comp _ I.reesSpecToBase

end

end AlgebraicGeometry.Scheme.IdealSheafData
