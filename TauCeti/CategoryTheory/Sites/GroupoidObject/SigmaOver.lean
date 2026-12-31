/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.CategoryTheory.Sites.GroupoidObject
public import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Over.Sigma.Representable

/-!
# Extending a groupoid object from a slice to the whole category

Let `G = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on the slice category
`Over S` of a category `C`. This file constructs the groupoid object `G.sigmaOver` on `C` whose
presheaf of objects is `T ↦ Σ (h : T ⟶ S), X (T, h)` and whose presheaf of arrows is
`T ↦ Σ (h : T ⟶ S), R (T, h)`: an object over `T` is a morphism `h : T ⟶ S` with an object of `G`
over `(T, h)`, and there are arrows only between objects with the same `h`, those of `G` over
`(T, h)`. This is the effect on groupoid objects of the construction
`CategoryTheory.Pseudofunctor.sigmaOver` for pseudofunctors.

If `G` is a groupoid scheme over `S`, given by its functor of points on schemes over `S`, then
`G.sigmaOver` is the same groupoid scheme without its structure morphism, given by its functor of
points on all schemes.

## Main declarations

* `TauCeti.CategoryTheory.GroupoidObject.sigmaOver`: the extension of a groupoid object from
  `Over S` to `C`.
* `TauCeti.CategoryTheory.GroupoidObject.isSheaf_sigmaOver_X`,
  `TauCeti.CategoryTheory.GroupoidObject.isSheaf_sigmaOver_R`: its presheaves of objects and arrows
  are sheaves for `J` if those of the given groupoid object are sheaves for `J.over S` and `S`
  represents a sheaf.
* `TauCeti.CategoryTheory.GroupoidObject.presheaf_sigmaOver_actionGroupoid_s`: for the action
  groupoid of a sheaf of groups represented by `Y` over `S`, the source map of the extension has the
  properties of `Y ⟶ S`.

## References

* [Stacks Project, Definition 39.13.1](https://stacks.math.columbia.edu/tag/0231)
-/

public section

universe w v u

open CategoryTheory Limits Opposite Over

namespace TauCeti.CategoryTheory.GroupoidObject

variable {C : Type u} [Category.{v} C] {S : C} (G : GroupoidObject.{w} (Over S))

namespace sigmaOver

variable {G} {T : Cᵒᵖ}

/-- The images of an explicit pair under two morphisms. -/
private lemma app_app_mk {P Q W : (Over S)ᵒᵖ ⥤ Type w} (φ : P ⟶ Q) (ψ : Q ⟶ W) (a : T.unop ⟶ S)
    (x : P.obj (op (Over.mk a))) :
    (sigmaPresheafMap ψ).app T ((sigmaPresheafMap φ).app T ⟨a, x⟩) =
      ⟨a, ψ.app _ (φ.app _ x)⟩ :=
  (congrArg _ (sigmaPresheafMap_app_apply φ T ⟨a, x⟩)).trans (sigmaPresheafMap_app_apply ψ T _)

/-- The composite of two composable arrows `f` and `g` of the extension: they lie over the same
morphism to `S`, and are composed there in `G`. -/
def comp (f g : (sigmaPresheaf G.R).obj T)
    (h : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g) :
    (sigmaPresheaf G.R).obj T :=
  -- The arrow `g` is transported to the morphism `f.1`, over which `f` lies.
  ⟨f.1, G.c f.2 (fst_eq_of_sigmaPresheafMap_app_eq h ▸ g.2) (by
    obtain ⟨a, f⟩ := f
    obtain ⟨b, g⟩ := g
    obtain rfl : a = b := fst_eq_of_sigmaPresheafMap_app_eq h
    exact sigmaPresheafMap_app_mk_eq_iff.1 h)⟩

/-- Arrows over the same morphism to `S` are composed in `G`. -/
lemma comp_eq_mk {f g : (sigmaPresheaf G.R).obj T}
    (h : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g) {a : T.unop ⟶ S}
    {f' g' : G.R.obj (op (Over.mk a))} (hf : f = ⟨a, f'⟩) (hg : g = ⟨a, g'⟩)
    (h' : G.t.app _ f' = G.s.app _ g') : comp f g h = ⟨a, G.c f' g' h'⟩ := by
  subst hf hg
  rfl

/-- Composition in the extension is compatible with restriction. -/
private lemma map_comp {T' : Cᵒᵖ} (φ : T ⟶ T') {f g : (sigmaPresheaf G.R).obj T}
    (h : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g)
    (h' : (sigmaPresheafMap G.t).app T' ((sigmaPresheaf G.R).map φ f) =
      (sigmaPresheafMap G.s).app T' ((sigmaPresheaf G.R).map φ g)) :
    (sigmaPresheaf G.R).map φ (comp f g h) =
      comp ((sigmaPresheaf G.R).map φ f) ((sigmaPresheaf G.R).map φ g) h' := by
  obtain ⟨a, f⟩ := f
  obtain ⟨b, g⟩ := g
  obtain rfl : a = b := fst_eq_of_sigmaPresheafMap_app_eq h
  have hfg := sigmaPresheafMap_app_mk_eq_iff.1 h
  refine (congrArg _ (comp_eq_mk h rfl rfl hfg)).trans ?_
  refine Eq.trans ?_ (comp_eq_mk _ (sigmaPresheaf_map φ a f) (sigmaPresheaf_map φ a g)
    (by simp only [NatTrans.naturality_apply, hfg])).symm
  exact (sigmaPresheaf_map φ a _).trans (sigmaPresheaf_mk_inj.2 (G.map_c _ f g hfg))

/-- The source of a composite in the extension. -/
private lemma s_comp {f g : (sigmaPresheaf G.R).obj T}
    (h : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g) :
    (sigmaPresheafMap G.s).app T (comp f g h) = (sigmaPresheafMap G.s).app T f := by
  obtain ⟨a, f⟩ := f
  obtain ⟨b, g⟩ := g
  obtain rfl : a = b := fst_eq_of_sigmaPresheafMap_app_eq h
  exact (congrArg _ (comp_eq_mk h rfl rfl (sigmaPresheafMap_app_mk_eq_iff.1 h))).trans
    (sigmaPresheafMap_app_mk_eq_iff.2 (G.s_c f g _))

/-- The target of a composite in the extension. -/
private lemma t_comp {f g : (sigmaPresheaf G.R).obj T}
    (h : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g) :
    (sigmaPresheafMap G.t).app T (comp f g h) = (sigmaPresheafMap G.t).app T g := by
  obtain ⟨a, f⟩ := f
  obtain ⟨b, g⟩ := g
  obtain rfl : a = b := fst_eq_of_sigmaPresheafMap_app_eq h
  exact (congrArg _ (comp_eq_mk h rfl rfl (sigmaPresheafMap_app_mk_eq_iff.1 h))).trans
    (sigmaPresheafMap_app_mk_eq_iff.2 (G.t_c f g _))

/-- Composition in the extension is associative. -/
private lemma comp_assoc {f g k : (sigmaPresheaf G.R).obj T}
    (h₁ : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T g)
    (h₂ : (sigmaPresheafMap G.t).app T g = (sigmaPresheafMap G.s).app T k)
    (h₃ : (sigmaPresheafMap G.t).app T (comp f g h₁) = (sigmaPresheafMap G.s).app T k)
    (h₄ : (sigmaPresheafMap G.t).app T f = (sigmaPresheafMap G.s).app T (comp g k h₂)) :
    comp (comp f g h₁) k h₃ = comp f (comp g k h₂) h₄ := by
  obtain ⟨a, f⟩ := f
  obtain ⟨b, g⟩ := g
  obtain ⟨d, k⟩ := k
  obtain rfl : a = b := fst_eq_of_sigmaPresheafMap_app_eq h₁
  obtain rfl : a = d := fst_eq_of_sigmaPresheafMap_app_eq h₂
  have h₁' := sigmaPresheafMap_app_mk_eq_iff.1 h₁
  have h₂' := sigmaPresheafMap_app_mk_eq_iff.1 h₂
  refine (comp_eq_mk _ (comp_eq_mk h₁ rfl rfl h₁') rfl (by simp [h₂'])).trans ?_
  refine Eq.trans ?_ (comp_eq_mk _ rfl (comp_eq_mk h₂ rfl rfl h₂') (by simp [h₁'])).symm
  exact sigmaPresheaf_mk_inj.2 (G.c_assoc f g k h₁' h₂')

end sigmaOver

open sigmaOver

/-- The extension to `C` of a groupoid object `G = (X, R, s, t, e, c, i)` in presheaves on `Over S`.
Its objects over `T` are the pairs of a morphism `h : T ⟶ S` and an object of `G` over `(T, h)`, and
its arrows over `T` are the pairs of a morphism `h : T ⟶ S` and an arrow of `G` over `(T, h)`. -/
@[expose, simps X R s t e i]
def sigmaOver : GroupoidObject.{max v w} C where
  X := sigmaPresheaf G.X
  R := sigmaPresheaf G.R
  s := sigmaPresheafMap G.s
  t := sigmaPresheafMap G.t
  e := sigmaPresheafMap G.e
  i := sigmaPresheafMap G.i
  c _ f g h := sigmaOver.comp f g h
  map_c _ _ φ _ _ h := by exact map_comp φ h _
  s_e T := by
    rintro ⟨a, x⟩
    exact (app_app_mk _ _ a x).trans (sigmaPresheaf_mk_inj.2 (G.s_e x))
  t_e T := by
    rintro ⟨a, x⟩
    exact (app_app_mk _ _ a x).trans (sigmaPresheaf_mk_inj.2 (G.t_e x))
  s_c _ _ _ h := by exact s_comp h
  t_c _ _ _ h := by exact t_comp h
  e_c T := by
    rintro ⟨a, f⟩
    exact (comp_eq_mk _ (app_app_mk _ _ a f) rfl (G.t_e _)).trans
      (sigmaPresheaf_mk_inj.2 (G.e_c f))
  c_e T := by
    rintro ⟨a, f⟩
    exact (comp_eq_mk _ rfl (app_app_mk _ _ a f) (G.s_e _).symm).trans
      (sigmaPresheaf_mk_inj.2 (G.c_e f))
  c_assoc _ _ _ _ h₁ h₂ := by exact comp_assoc h₁ h₂ _ _
  s_i T := by
    rintro ⟨a, f⟩
    exact (app_app_mk _ _ a f).trans ((sigmaPresheaf_mk_inj.2 (G.s_i f)).trans
      (sigmaPresheafMap_app_apply G.t T ⟨a, f⟩).symm)
  t_i T := by
    rintro ⟨a, f⟩
    exact (app_app_mk _ _ a f).trans ((sigmaPresheaf_mk_inj.2 (G.t_i f)).trans
      (sigmaPresheafMap_app_apply G.s T ⟨a, f⟩).symm)
  c_i T := by
    rintro ⟨a, f⟩
    exact (comp_eq_mk _ rfl (sigmaPresheafMap_app_apply G.i T ⟨a, f⟩) (G.s_i f).symm).trans
      ((sigmaPresheaf_mk_inj.2 (G.c_i f)).trans (app_app_mk _ _ a f).symm)
  i_c T := by
    rintro ⟨a, f⟩
    exact (comp_eq_mk _ (sigmaPresheafMap_app_apply G.i T ⟨a, f⟩) rfl (G.t_i f)).trans
      ((sigmaPresheaf_mk_inj.2 (G.i_c f)).trans (app_app_mk _ _ a f).symm)

/-- Arrows of `G.sigmaOver` over the same morphism `h : T ⟶ S` are composed in `G`. -/
@[simp]
lemma sigmaOver_c_mk {T : Cᵒᵖ} (h : T.unop ⟶ S) (f g : G.R.obj (op (Over.mk h)))
    (hfg : G.t.app _ f = G.s.app _ g) :
    G.sigmaOver.c (U := T) ⟨h, f⟩ ⟨h, g⟩
      (sigmaPresheafMap_app_mk_eq_iff.2 hfg) = ⟨h, G.c f g hfg⟩ :=
  (rfl)

variable {G} {J : GrothendieckTopology C}

/-- If the presheaf of objects of `G` is a sheaf on `Over S` and `S` represents a sheaf, then the
presheaf of objects of `G.sigmaOver` is a sheaf. -/
lemma isSheaf_sigmaOver_X (hS : Presieve.IsSheaf J (yoneda.obj S))
    (hG : Presieve.IsSheaf (J.over S) G.X) : Presieve.IsSheaf J G.sigmaOver.X :=
  (isSheaf_over_iff_isSheaf_sigmaPresheaf J hS).1 hG

/-- If the presheaf of arrows of `G` is a sheaf on `Over S` and `S` represents a sheaf, then the
presheaf of arrows of `G.sigmaOver` is a sheaf. -/
lemma isSheaf_sigmaOver_R (hS : Presieve.IsSheaf J (yoneda.obj S))
    (hG : Presieve.IsSheaf (J.over S) G.R) : Presieve.IsSheaf J G.sigmaOver.R :=
  (isSheaf_over_iff_isSheaf_sigmaPresheaf J hS).1 hG

/-- Let a sheaf of groups `𝒢` on `Over S`, whose underlying presheaf is represented by `Y`, act on a
sheaf `𝒳`. If the structure morphism of `Y` has a property `Q` which is stable under base change,
then the source map `(g, x) ↦ x` of the extension to `C` of the action groupoid is representable by
morphisms with `Q`. -/
theorem presheaf_sigmaOver_actionGroupoid_s [HasPullbacks C] {Q : MorphismProperty C}
    [Q.IsStableUnderBaseChange] {𝒢 : Sheaf (J.over S) GrpCat.{v}} (𝒳 : Sheaf.MulActionSheaf 𝒢)
    {Y : Over S} (e : (𝒢.obj ⋙ forget GrpCat).RepresentableBy Y) (hY : Q Y.hom) :
    Q.presheaf 𝒳.actionGroupoid.sigmaOver.s :=
  -- By definition, `𝒳.actionGroupoid.R` is the product of the presheaves of sets underlying `𝒢` and
  -- `𝒳`, and `𝒳.actionGroupoid.s` is its second projection `FunctorToTypes.prod.snd`.
  e.presheaf_sigmaPresheafMap_prod_snd hY 𝒳.sheaf.obj

end TauCeti.CategoryTheory.GroupoidObject
