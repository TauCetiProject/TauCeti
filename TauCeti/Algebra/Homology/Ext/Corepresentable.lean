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
* `CategoryTheory.Functor.extAddEquivRightDerived_extMk`: for an injective resolution `I` of `F`,
  the class of a cocycle `f : P ⟶ Iⁿ` corresponds to the class of the cycle of `G(I)` given by `f`;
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

/-- `Extⁿ(P, F)` computed by `G(I)`, for an injective resolution `I` of `F`. -/
private def extAddEquivHomology {F : C} (I : InjectiveResolution F) (n : ℕ) :
    Ext.{w} P F n ≃+ ((G.mapHomologicalComplex _).obj I.cocomplex).homology n :=
  CochainComplex.extAddEquivHomologyOfResolution (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
    I.cocomplex_exactAt_succ (fun j k ↦ Ext.subsingleton_of_injective P (I.cocomplex.X j) k) G R n

/-- **`Ext` is the right derived functor of a corepresentable functor**: if the additive functor
`G : C ⥤ Ab` is corepresented by `P`, then `Extⁿ(P, F) ≃+ (RⁿG)(F)`. -/
def extAddEquivRightDerived (F : C) (n : ℕ) : Ext.{w} P F n ≃+ (G.rightDerived n).obj F :=
  (extAddEquivHomology G R (injectiveResolution F) n).trans
    ((injectiveResolution F).isoRightDerivedObj G n).symm.addCommGroupIsoToAddEquiv

/-- `extAddEquivRightDerived` may be computed with any injective resolution. -/
private lemma extAddEquivRightDerived_apply {F : C} (I : InjectiveResolution F) {n : ℕ}
    (x : Ext.{w} P F n) :
    G.extAddEquivRightDerived R F n x =
      (I.isoRightDerivedObj G n).inv (extAddEquivHomology G R I n x) := by
  let J := injectiveResolution F
  let ψ := InjectiveResolution.desc (𝟙 F) J I
  have hψ : I.ι.f 0 ≫ ψ.f 0 = 𝟙 F ≫ J.ι.f 0 := InjectiveResolution.desc_commutes_zero (𝟙 F) J I
  have h : extAddEquivHomology G R J n x = HomologicalComplex.homologyMap
      ((G.mapHomologicalComplex _).map ψ) n (extAddEquivHomology G R I n x) := by
    conv_lhs => rw [← Ext.comp_mk₀_id x]
    exact CochainComplex.extAddEquivHomologyOfResolution_comp_mk₀ _ _ _ _ _ _ _ _ hψ
      (fun _ k ↦ Ext.subsingleton_of_injective P _ k) G R
      (fun _ k ↦ Ext.subsingleton_of_injective P _ k) n x
  have hJ := InjectiveResolution.isoRightDerivedObj_inv_naturality (𝟙 F) I J ψ hψ G n
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hJ
  -- by definition, `extAddEquivRightDerived` is this composite for the chosen resolution `J`
  change (J.isoRightDerivedObj G n).inv (extAddEquivHomology G R J n x) = _
  rw [h, hJ]
  -- the first factor in `hJ` is `HomologicalComplex.homologyMap` of `G(ψ)`, by definition
  exact (ConcreteCategory.comp_apply _ _ _).symm

/-- **`extAddEquivRightDerived` on the class of a cocycle.** Let `I` be an injective resolution of
`F`, let `f : P ⟶ Iⁿ` be a cocycle of `Hom(P, I)`, and let `c` be the corresponding cycle of `G(I)`.
Then the class `CochainComplex.extMk` of `f` in `Extⁿ(P, F)` is sent to the class of `c` in
`Hⁿ(G(I)) ≅ (RⁿG)(F)`. For the class of `f` in Mathlib's normalization
`CategoryTheory.InjectiveResolution.extMk`, which differs by the sign `(-1)^(n(n + 1)/2)`, see
`CategoryTheory.InjectiveResolution.cocomplex_extMk_eq_negOnePow_smul`. -/
theorem extAddEquivRightDerived_extMk {F : C} (I : InjectiveResolution F) {n : ℕ}
    (f : P ⟶ I.cocomplex.X n) (hf : f ≫ I.cocomplex.d n (n + 1) = 0)
    (c : ((G.mapHomologicalComplex _).obj I.cocomplex).cycles n)
    (hc : ((G.mapHomologicalComplex _).obj I.cocomplex).iCycles n c = R.homEquiv f) :
    G.extAddEquivRightDerived R F n (I.cocomplex.extMk (I.ι.f 0) I.ι_f_zero_comp_complex_d
        I.exact₀ I.cocomplex_exactAt_succ f hf) =
      (I.isoRightDerivedObj G n).inv
        (((G.mapHomologicalComplex _).obj I.cocomplex).homologyπ n c) := by
  rw [extAddEquivRightDerived_apply G R I, extAddEquivHomology,
    CochainComplex.extAddEquivHomologyOfResolution_extMk _ _ _ _ _ G R f hf c hc]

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
  rw [← CochainComplex.extMk_comp_ι (I.ι.f 0) I.ι_f_zero_comp_complex_d I.exact₀
      I.cocomplex_exactAt_succ f hd,
    extAddEquivRightDerived_extMk G R I _ hd _ hc, I.toRightDerivedZero_eq G]
  simp [I]

/-- `extAddEquivRightDerived` is natural in the second argument of `Ext`. -/
theorem extAddEquivRightDerived_comp_mk₀ {F F' : C} (φ : F ⟶ F') {n : ℕ} (x : Ext.{w} P F n) :
    G.extAddEquivRightDerived R F' n (x.comp (Ext.mk₀ φ) (add_zero n)) =
      (G.rightDerived n).map φ (G.extAddEquivRightDerived R F n x) := by
  let ψ := InjectiveResolution.desc φ (injectiveResolution F') (injectiveResolution F)
  have hψ := InjectiveResolution.desc_commutes_zero φ (injectiveResolution F')
    (injectiveResolution F)
  rw [extAddEquivRightDerived_apply G R (injectiveResolution F'),
    extAddEquivRightDerived_apply G R (injectiveResolution F), extAddEquivHomology,
    CochainComplex.extAddEquivHomologyOfResolution_comp_mk₀ _ _ _ _ _ _ _ _ hψ
      (fun _ k ↦ Ext.subsingleton_of_injective P _ k)]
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
  rw [extAddEquivRightDerived_apply G' R' (injectiveResolution F),
    extAddEquivRightDerived_apply G R (injectiveResolution F), extAddEquivHomology,
    CochainComplex.extAddEquivHomologyOfResolution_naturality _ _ _ _
      (fun _ k ↦ Ext.subsingleton_of_injective P _ k) G R
      (fun _ k ↦ Ext.subsingleton_of_injective P' _ k) a R' τ hτ,
    (injectiveResolution F).rightDerived_app_eq]
  simp [extAddEquivHomology]

end

end CategoryTheory.Functor
