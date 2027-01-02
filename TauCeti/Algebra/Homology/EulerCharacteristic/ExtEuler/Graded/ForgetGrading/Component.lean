/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Graded.ForgetGrading.Comparison

/-!
# Forgetting a single internal degree of graded Ext

If the sum over internal degrees compares bijectively to ordinary Ext and all but one
component vanish, the surviving component itself maps bijectively. This holds for
arbitrary graded source and target modules, in any homological and internal degrees.

Adapted from the unpublished KoszulForgetDiagonal by The Tau Ceti contributors.
-/

public noncomputable section

namespace TauCeti.GradedModuleCat

open CategoryTheory CategoryTheory.Abelian

universe w w' u v

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A)
    [HasExt.{w} (GradedModuleCat.{u} 𝒜)] [HasExt.{w'} (ModuleCat.{u} A)]
    (X Y : GradedModuleCat.{u} 𝒜) (n : ℕ) (q : ℤ)
    (hdiag : ∀ j : ℤ, q ≠ j → Subsingleton (Ext.{w} X (Y.shiftObj j) n))
    (hforget : Function.Bijective (gradedExtForget.{w, w'} 𝒜 X Y n))

include hdiag hforget

/-- If `gradedExtForget` is bijective in homological degree `n` and `Extⁿ(X, Y{j})` vanishes
for every `j ≠ q`, the comparison in internal degree `q` is bijective. -/
theorem gradedExtForgetComponent_bijective_of_subsingleton_ne :
    Function.Bijective (gradedExtForgetComponent.{w, w'} 𝒜 X Y n q) := by
  classical
  let F := GradedExt.{w} (shift 𝒜) X Y n
  have hcomponent (j : ℤ) (hj : j ≠ q) : Subsingleton (F j) :=
    subsingleton_gradedExt_iff_subsingleton_ext_shiftObj.mpr (hdiag j hj.symm)
  let e := (TauCeti.DirectSum.componentLinearEquiv (R := k) F q hcomponent).symm.trans
    (LinearEquiv.ofBijective (gradedExtForget 𝒜 X Y n) hforget)
  convert e.bijective using 1
  ext x
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    TauCeti.DirectSum.componentLinearEquiv_symm_apply]
  rw [gradedExtForgetComponent_apply]
  exact (gradedExtForget_of 𝒜 X Y n q x).symm

/-- If `gradedExtForget` is bijective in homological degree `n` and `Extⁿ(X, Y{j})` vanishes
for every `j ≠ q`, forgetting the grading gives a bijection from `Extⁿ(X, Y{q})` to
ordinary `Extⁿ(X, Y)`. -/
theorem mapExt_toModuleCat_shiftObj_bijective_of_subsingleton_ne :
    Function.Bijective (fun x : Ext.{w} X (Y.shiftObj q) n =>
      (x.mapExactFunctor toModuleCat : Ext.{w'} (toModuleCat.obj X) (toModuleCat.obj Y) n)) := by
  let e : GradedExt.{w} (shift 𝒜) X Y n q ≃ₗ[k] Ext.{w} X (Y.shiftObj q) n :=
    extLinearEquivOfIso k (Iso.refl X) ((shiftPowIso 𝒜 q).app Y) n
  apply (Function.Bijective.of_comp_iff _ e.bijective).1
  have heq : (fun x : Ext.{w} X (Y.shiftObj q) n =>
      (x.mapExactFunctor toModuleCat :
        Ext.{w'} (toModuleCat.obj X) (toModuleCat.obj Y) n)) ∘ e =
      gradedExtForgetComponent 𝒜 X Y n q := by
    funext x
    simp only [Function.comp_apply, e, extLinearEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp,
      Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      gradedExtForgetComponent_apply]
    congr 2
    apply ModuleCat.hom_ext
    exact (shiftPowCompToModuleCatIso_hom_app_hom 𝒜 q Y).symm
  rw [heq]
  exact gradedExtForgetComponent_bijective_of_subsingleton_ne 𝒜 X Y n q hdiag hforget

end TauCeti.GradedModuleCat
