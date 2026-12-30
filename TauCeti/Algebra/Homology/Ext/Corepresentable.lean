/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import TauCeti.Algebra.Homology.Ext.AcyclicResolution

/-!
# `Ext` and the right derived functors of a corepresentable functor

Let `G : C ⥤ Ab` be an additive functor on an abelian category with enough injectives, corepresented
by an object `P`: there are bijections `Hom(P, F) ≃ G(F)`, natural in `F`. Then `Extⁿ(P, F)` is the
value at `F` of the `n`-th right derived functor of `G`,

`Extⁿ(P, F) ≃+ (RⁿG)(F)`,

naturally in `F` and in the corepresented functor. For the functor of global sections of a site this
compares the two definitions of sheaf cohomology.

## Main declarations

* `CategoryTheory.Functor.extAddEquivRightDerived`: the isomorphism `Extⁿ(P, F) ≃+ (RⁿG)(F)`;
* `CategoryTheory.Functor.extAddEquivRightDerived_mk₀`: in degree zero it is the bijection
  `Hom(P, F) ≃ G(F)` followed by the canonical map `G(F) ⟶ (R⁰G)(F)`;
* `CategoryTheory.Functor.extAddEquivRightDerived_comp_mk₀`: naturality in `F`;
* `CategoryTheory.Functor.extAddEquivRightDerived_mk₀_comp`: naturality in `G`.
-/

public section

open CategoryTheory Limits Abelian

universe w t v u

namespace CategoryTheory.Functor

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  (G : C ⥤ AddCommGrpCat.{t}) [G.Additive] {P : C}
  (R : (G ⋙ forget AddCommGrpCat).CorepresentableBy P)

omit [EnoughInjectives C] in
/-- The terms of an injective resolution are acyclic for every object. -/
private lemma subsingleton_ext_cocomplex_X {F : C} (I : InjectiveResolution F) (P : C) (j k : ℕ) :
    Subsingleton (Ext.{w} P (I.cocomplex.X j) (k + 1)) :=
  subsingleton_of_forall_eq 0 Ext.eq_zero_of_injective

/-- `Extⁿ(P, F)` computed by `G(I)`, for an injective resolution `I` of `F`. -/
private def extAddEquivHomology {F : C} (I : InjectiveResolution F) (n : ℕ) :
    Ext.{w} P F n ≃+ ((G.mapHomologicalComplex _).obj I.cocomplex).homology n :=
  CochainComplex.extAddEquivHomologyOfResolution (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
    I.cocomplex_exactAt_succ (subsingleton_ext_cocomplex_X I P) G R n

/-- **`Ext` is the right derived functor of a corepresentable functor**: if the additive functor
`G : C ⥤ Ab` is corepresented by `P`, then `Extⁿ(P, F) ≃+ (RⁿG)(F)`. -/
def extAddEquivRightDerived (F : C) (n : ℕ) : Ext.{w} P F n ≃+ (G.rightDerived n).obj F :=
  (extAddEquivHomology G R (injectiveResolution F) n).trans
    ((injectiveResolution F).isoRightDerivedObj G n).symm.addCommGroupIsoToAddEquiv

private lemma extAddEquivRightDerived_apply {F : C} {n : ℕ} (x : Ext.{w} P F n) :
    G.extAddEquivRightDerived R F n x = ((injectiveResolution F).isoRightDerivedObj G n).inv
      (extAddEquivHomology G R (injectiveResolution F) n x) :=
  (rfl)

/-- In degree zero, `extAddEquivRightDerived` sends the class of a morphism `f : P ⟶ F` to the image
of the corresponding element of `G(F)` under the canonical map `G(F) ⟶ (R⁰G)(F)`. -/
theorem extAddEquivRightDerived_mk₀ {F : C} (f : P ⟶ F) :
    G.extAddEquivRightDerived R F 0 (Ext.mk₀.{w} f) =
      G.toRightDerivedZero.app F (R.homEquiv f) := by
  let I := injectiveResolution F
  have hc : ((G.mapHomologicalComplex _).obj I.cocomplex).iCycles 0
      (I.toRightDerivedZero' G (R.homEquiv f)) = R.homEquiv (f ≫ I.ι.f 0) :=
    (ConcreteCategory.congr_hom (I.toRightDerivedZero'_comp_iCycles G) (R.homEquiv f)).trans
      (R.homEquiv_comp (I.ι.f 0) f).symm
  have hd : (f ≫ I.ι.f 0) ≫ I.cocomplex.d 0 (0 + 1) = 0 := by
    rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
  rw [extAddEquivRightDerived_apply, extAddEquivHomology,
    ← CochainComplex.extMk_comp_ι (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
      I.cocomplex_exactAt_succ f hd,
    CochainComplex.extAddEquivHomologyOfResolution_extMk _ _ _ _ _ G R _ hd _ hc,
    I.toRightDerivedZero_eq G]
  simp [I]

/-- `extAddEquivRightDerived` is natural in the second argument of `Ext`. -/
theorem extAddEquivRightDerived_comp_mk₀ {F F' : C} (φ : F ⟶ F') {n : ℕ} (x : Ext.{w} P F n) :
    G.extAddEquivRightDerived R F' n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (G.rightDerived n).map φ (G.extAddEquivRightDerived R F n x) := by
  let ψ := InjectiveResolution.desc φ (injectiveResolution F') (injectiveResolution F)
  have hψ := InjectiveResolution.desc_commutes_zero φ (injectiveResolution F')
    (injectiveResolution F)
  rw [extAddEquivRightDerived_apply, extAddEquivRightDerived_apply, extAddEquivHomology,
    CochainComplex.extAddEquivHomologyOfResolution_comp_mk₀ _ _ _ _ _ _ _ _ hψ
      (subsingleton_ext_cocomplex_X _ P)]
  exact ConcreteCategory.congr_hom
    (InjectiveResolution.isoRightDerivedObj_inv_naturality φ _ _ ψ hψ G n).symm _

/-- `extAddEquivRightDerived` is natural in the corepresented functor: if `τ : G ⟶ G'` corresponds
to precomposition with `a : P' ⟶ P`, then precomposition with `a` on `Extⁿ` corresponds to `Rⁿτ`. -/
theorem extAddEquivRightDerived_mk₀_comp {P' : C} (a : P' ⟶ P) {G' : C ⥤ AddCommGrpCat.{t}}
    [G'.Additive] (R' : (G' ⋙ forget AddCommGrpCat).CorepresentableBy P') (τ : G ⟶ G')
    (hτ : ∀ {X : C} (f : P ⟶ X), R'.homEquiv (a ≫ f) = τ.app X (R.homEquiv f)) {F : C} {n : ℕ}
    (x : Ext.{w} P F n) :
    G'.extAddEquivRightDerived R' F n ((Ext.mk₀ a).comp x (zero_add n)) =
      (τ.rightDerived n).app F (G.extAddEquivRightDerived R F n x) := by
  rw [extAddEquivRightDerived_apply, extAddEquivRightDerived_apply, extAddEquivHomology,
    CochainComplex.extAddEquivHomologyOfResolution_naturality _ _ _ _
      (subsingleton_ext_cocomplex_X _ P) G R (subsingleton_ext_cocomplex_X _ P') a R' τ hτ,
    (injectiveResolution F).rightDerived_app_eq]
  simp [extAddEquivHomology]

end

end CategoryTheory.Functor
