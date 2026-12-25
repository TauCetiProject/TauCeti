/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
public import TauCeti.CategoryTheory.Action.FunctorLift
import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Exact

/-!
# Coherent actions of the representations of powers from one functor

Let `G` be an affine group over `R` with coordinate Hopf algebra `H`, let `Γ` be a monoid, and let
`E` be an `R`-linear monoidal category. A coherent action `TauCeti.PowerRepAction R H Γ E` has one
functor for each finite type `I`. This file shows that all of them come from the functor `F` on the
representations of `G` itself. The value for `I` at a representation `V` of `G^I` is the value of
`F` at the restriction of `V` to the diagonal `G → G^I`, and only the action of `I → Γ` on it is
additional data.

The data are natural actions of `I → Γ` on `F (V restricted to the diagonal)` that are compatible
with tensor products and with maps of finite types. The two constructions between these data and the
coherent actions are inverse to each other up to monoidal isomorphisms that respect the actions and
the comparisons.

## Main definitions

* `TauCeti.PowerRep.diagonal`: the restriction of representations of `G^I` to the diagonal, with
  the comparisons `TauCeti.PowerRep.diagonalUnit` and `TauCeti.PowerRep.diagonalComp`.
* `TauCeti.DiagonalRepAction`: an `R`-linear monoidal functor on the representations of `G`, with
  actions of the powers of `Γ` on its values at restrictions to the diagonal.
* `TauCeti.DiagonalRepAction.toPowerRepAction`: the coherent action of the powers.
* `TauCeti.PowerRepAction.toDiagonalRepAction`: the functor for one point, with the actions that
  the comparisons for `I → Unit` transport to it.
* `TauCeti.PowerRepAction.toDiagonalRepActionIso` and
  `TauCeti.DiagonalRepAction.toPowerRepActionIso`: the two composites are the identity up to
  isomorphism.

## Main results

* `TauCeti.DiagonalRepAction.ρ_tensorUnit`: the actions on the value at the trivial representation
  are trivial. This follows from the compatibility with the map from the empty type.
* `TauCeti.PowerRepAction.pullbackIso_comp_toDiagonalRepActionIso`: the first isomorphism respects
  the comparisons for the maps of finite types.
* `TauCeti.DiagonalRepAction.ρ_comp_toPowerRepActionIso`: the second isomorphism respects the
  actions.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Functor.LaxMonoidal

universe u v w x

namespace CommHopfAlgCat

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) {ι κ : Type*} [Finite ι] [Finite κ]

/-- The pullback along a map of finite types is additive. -/
instance repPullback_additive (f : ι → κ) : (repPullback R H f).Additive :=
  inferInstanceAs (TauCeti.FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Additive

/-- The pullback along a map of finite types is `R`-linear. -/
instance repPullback_linear (f : ι → κ) : (repPullback R H f).Linear R :=
  inferInstanceAs ((TauCeti.FGComoduleCat.corestrict.{u, u, u, u}
    (iteratedTensorProductReindex R (fun _ : κ ↦ H) f).hom.toCoalgHom).Linear R)

/-- The pullback of representations on finite projective modules is additive. -/
instance repPullbackProjective_additive (f : ι → κ) : (repPullbackProjective R H f).Additive where
  map_add := ObjectProperty.hom_ext _ (repPullback R H f).map_add

/-- The pullback of representations on finite projective modules is `R`-linear. -/
instance repPullbackProjective_linear (f : ι → κ) :
    (repPullbackProjective R H f).Linear R where
  map_smul a r := ObjectProperty.hom_ext _ ((repPullback R H f).map_smul r a.hom)

end CommHopfAlgCat

namespace TauCeti

namespace PowerRep

variable (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R)

/-- The restriction of the representations of `G^I` to the diagonal `G → G^I`. The group `G` is
written as its power `G^Unit`. -/
-- An abbreviation, so that the monoidal, additive and linear structures of `repPullbackProjective`
-- apply.
noncomputable abbrev diagonal (I : Type*) [Finite I] : PowerRep R H I ⥤ PowerRep R H Unit :=
  repPullbackProjective R H fun _ ↦ ()

/-- For one point, the restriction to the diagonal is the identity. -/
noncomputable def diagonalUnit : diagonal R H Unit ≅ 𝟭 (PowerRep R H Unit) :=
  repPullbackProjectiveId R H Unit

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- The restriction to the diagonal after the pullback along `f : I → J` is the restriction to the
diagonal. -/
noncomputable def diagonalComp (f : I → J) :
    repPullbackProjective R H f ⋙ diagonal R H J ≅ diagonal R H I :=
  repPullbackProjectiveComp R H f fun _ ↦ ()

/-- The comparison `diagonalUnit` is monoidal. -/
instance isMonoidal_diagonalUnit_hom : NatTrans.IsMonoidal (diagonalUnit R H).hom :=
  isMonoidal_repPullbackProjectiveId_hom R H Unit

/-- The comparison `diagonalComp` is monoidal. -/
instance isMonoidal_diagonalComp_hom (f : I → J) :
    NatTrans.IsMonoidal (diagonalComp R H f).hom :=
  isMonoidal_repPullbackProjectiveComp_hom R H f fun _ ↦ ()

/-- The comparison `diagonalComp` for the identity of `I` is the restriction to the diagonal of
`repPullbackProjectiveId`. -/
theorem diagonalComp_id_hom_app (V : PowerRep R H I) :
    (diagonalComp R H (id : I → I)).hom.app V =
      (diagonal R H I).map ((repPullbackProjectiveId R H I).hom.app V) :=
  (congrArg (fun α ↦ α.app V) (repPullbackProjectiveComp_id_left R H fun _ : I ↦ ())).trans
    (Category.comp_id _)

/-- The comparison `diagonalComp` for a composite is the composite of the two comparisons. -/
theorem diagonalComp_comp_hom_app (f : I → J) (g : J → K) (V : PowerRep R H I) :
    (diagonal R H K).map ((repPullbackProjectiveComp R H f g).hom.app V) ≫
        (diagonalComp R H (g ∘ f)).hom.app V =
      (diagonalComp R H g).hom.app ((repPullbackProjective R H f).obj V) ≫
        (diagonalComp R H f).hom.app V :=
  ((congrArg (fun α ↦ α.app V) (repPullbackProjectiveComp_assoc R H f g fun _ ↦ ())).trans
    (Category.id_comp _)).symm

/-- The comparison `diagonalComp` for the map to one point is `diagonalUnit`. -/
theorem diagonalComp_unit_hom_app (V : PowerRep R H I) :
    (diagonalComp R H fun _ : I ↦ ()).hom.app V =
      (diagonalUnit R H).hom.app ((diagonal R H I).obj V) :=
  (congrArg (fun α ↦ α.app V) (repPullbackProjectiveComp_id_right R H fun _ : I ↦ ())).trans
    (Category.comp_id _)

end PowerRep

/-- An `R`-linear monoidal functor `F` on the representations of the affine group `G`, with an
action of `I → Γ` on `F (V restricted to the diagonal)` for each finite type `I` and each
representation `V` of `G^I`. The actions are natural and compatible with tensor products and with
maps of finite types.

By `DiagonalRepAction.toPowerRepAction` and `PowerRepAction.toDiagonalRepAction`, this is the same
as a coherent action `PowerRepAction R H Γ E`. -/
structure DiagonalRepAction (R : Type u) [CommRing R] (H : CommHopfAlgCat.{u} R) (Γ : Type v)
    [Monoid Γ] (E : Type w) [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E] where
  /-- The functor on the representations of `G`. -/
  functor : PowerRep R H Unit ⥤ E
  /-- The functor is monoidal. -/
  [monoidal : functor.Monoidal]
  /-- The functor is additive. -/
  [additive : functor.Additive]
  /-- The functor is `R`-linear. -/
  [linear : functor.Linear R]
  /-- The action of `I → Γ` on the value at the restriction of `V` to the diagonal. -/
  ρ (I : Type) [Finite I] (V : PowerRep R H I) :
    (I → Γ) →* End (functor.obj ((PowerRep.diagonal R H I).obj V))
  /-- The action is natural in the representation. -/
  ρ_naturality (I : Type) [Finite I] (γ : I → Γ) {V W : PowerRep R H I} (a : V ⟶ W) :
    (ρ I V γ).asHom ≫ functor.map ((PowerRep.diagonal R H I).map a) =
      functor.map ((PowerRep.diagonal R H I).map a) ≫ (ρ I W γ).asHom
  /-- The action on the value at a tensor product is the tensor product of the actions. -/
  ρ_tensor (I : Type) [Finite I] (γ : I → Γ) (V W : PowerRep R H I) :
    ((ρ I V γ).asHom ⊗ₘ (ρ I W γ).asHom) ≫ μ (PowerRep.diagonal R H I ⋙ functor) V W =
      μ (PowerRep.diagonal R H I ⋙ functor) V W ≫ (ρ I (V ⊗ W) γ).asHom
  /-- On a pullback along `f : I → J`, the element `γ : J → Γ` acts through `γ ∘ f`. -/
  ρ_pullback {I J : Type} [Finite I] [Finite J] (f : I → J) (γ : J → Γ) (V : PowerRep R H I) :
    (ρ J ((repPullbackProjective R H f).obj V) γ).asHom ≫
        functor.map ((PowerRep.diagonalComp R H f).hom.app V) =
      functor.map ((PowerRep.diagonalComp R H f).hom.app V) ≫ (ρ I V (γ ∘ f)).asHom

section Auxiliary

variable {B : Type*} [Category B] [MonoidalCategory B] {C : Type*} [Category C]
  [MonoidalCategory C] {C' : Type*} [Category C'] [MonoidalCategory C'] {E : Type*} [Category E]
  [MonoidalCategory E] {M N : Type*} [Monoid M] [Monoid N]

/-- The unit map of a functor into actions, after forgetting the action. -/
private theorem comp_forget_ε (A : C ⥤ Action E M) [A.LaxMonoidal] :
    ε (A ⋙ Action.forget E M) = (ε A).hom :=
  (Functor.LaxMonoidal.comp_ε A (Action.forget E M)).trans (Category.id_comp _)

/-- The tensor maps of a functor into actions, after forgetting the action. -/
private theorem comp_forget_μ (A : C ⥤ Action E M) [A.LaxMonoidal] (X Y : C) :
    μ (A ⋙ Action.forget E M) X Y = (μ A X Y).hom :=
  (Functor.LaxMonoidal.comp_μ A (Action.forget E M) X Y).trans (Category.id_comp _)

/-- The unit map of a composite functor into actions, after forgetting the action. -/
private theorem comp_comp_forget_ε (K : B ⥤ C) [K.LaxMonoidal] (A : C ⥤ Action E M)
    [A.LaxMonoidal] : ε (K ⋙ A ⋙ Action.forget E M) = (ε (K ⋙ A)).hom := by
  have h := congrArg Action.Hom.hom (Functor.LaxMonoidal.comp_ε K A)
  exact (Functor.LaxMonoidal.comp_ε K (A ⋙ Action.forget E M)).trans
    ((congrArg (· ≫ (A.map (ε K)).hom) (comp_forget_ε A)).trans h.symm)

/-- The tensor maps of a composite functor into actions, after forgetting the action. -/
private theorem comp_comp_forget_μ (K : B ⥤ C) [K.LaxMonoidal] (A : C ⥤ Action E M)
    [A.LaxMonoidal] (X Y : B) : μ (K ⋙ A ⋙ Action.forget E M) X Y = (μ (K ⋙ A) X Y).hom := by
  have h := congrArg Action.Hom.hom (Functor.LaxMonoidal.comp_μ K A X Y)
  exact (Functor.LaxMonoidal.comp_μ K (A ⋙ Action.forget E M) X Y).trans
    ((congrArg (· ≫ (A.map (μ K X Y)).hom) (comp_forget_μ A (K.obj X) (K.obj Y))).trans h.symm)

/-- Restricting the action does not change the unit map of a functor into actions. -/
private theorem comp_res_ε_hom (A : C ⥤ Action E N) [A.LaxMonoidal] (φ : M →* N) :
    (ε (A ⋙ Action.res E φ)).hom = (ε A).hom := by
  have h := congrArg Action.Hom.hom (Functor.LaxMonoidal.comp_ε A (Action.res E φ))
  exact h.trans ((congrArg (· ≫ (ε A).hom) (Action.res_ε_hom E φ)).trans (Category.id_comp _))

/-- Restricting the action does not change the tensor maps of a functor into actions. -/
private theorem comp_res_μ_hom (A : C ⥤ Action E N) [A.LaxMonoidal] (φ : M →* N) (X Y : C) :
    (μ (A ⋙ Action.res E φ) X Y).hom = (μ A X Y).hom := by
  have h := congrArg Action.Hom.hom (Functor.LaxMonoidal.comp_μ A (Action.res E φ) X Y)
  exact h.trans ((congrArg (· ≫ (μ A X Y).hom) (Action.res_μ_hom E φ (A.obj X) (A.obj Y))).trans
    (Category.id_comp _))

/-- The unit map of a composite of three functors does not depend on the bracketing. -/
private theorem comp_comp_ε (K : B ⥤ C) [K.LaxMonoidal] (L : C ⥤ C') [L.LaxMonoidal]
    (F : C' ⥤ E) [F.LaxMonoidal] : ε (K ⋙ L ⋙ F) = ε ((K ⋙ L) ⋙ F) :=
  (NatTrans.IsMonoidal.unit (τ := (Functor.associator K L F).hom)).symm.trans (Category.comp_id _)

/-- The tensor maps of a composite of three functors do not depend on the bracketing. -/
private theorem comp_comp_μ (K : B ⥤ C) [K.LaxMonoidal] (L : C ⥤ C') [L.LaxMonoidal]
    (F : C' ⥤ E) [F.LaxMonoidal] (X Y : B) : μ (K ⋙ L ⋙ F) X Y = μ ((K ⋙ L) ⋙ F) X Y := by
  have h := NatTrans.IsMonoidal.tensor (τ := (Functor.associator K L F).hom) X Y
  simp only [Functor.associator_hom_app, id_tensorHom_id] at h
  exact (Category.id_comp _).symm.trans (h.symm.trans (Category.comp_id _))

/-- The unit map of a functor after the identity functor. -/
private theorem id_comp_ε (F : C ⥤ E) [F.LaxMonoidal] : ε (𝟭 C ⋙ F) = ε F :=
  (Functor.LaxMonoidal.comp_ε (𝟭 C) F).trans
    ((congrArg (ε F ≫ ·) (F.map_id (𝟙_ C))).trans (Category.comp_id _))

/-- The tensor maps of a functor after the identity functor. -/
private theorem id_comp_μ (F : C ⥤ E) [F.LaxMonoidal] (X Y : C) :
    μ (𝟭 C ⋙ F) X Y = μ F X Y :=
  (Functor.LaxMonoidal.comp_μ (𝟭 C) F X Y).trans
    ((congrArg (μ F X Y ≫ ·) (F.map_id (X ⊗ Y))).trans (Category.comp_id _))

omit [MonoidalCategory E] in
/-- Endomorphisms `r`, `r'` that correspond to `s`, `s'` under a map `c` and an isomorphism `c'`
commute with a map `t` when `s`, `s'` commute with the corresponding map `p`. -/
private theorem comp_eq_comp_of_conj {X X' Y Y' : E} {r : X ⟶ X} {r' : X' ⟶ X'} {s : Y ⟶ Y}
    {s' : Y' ⟶ Y'} {t : X ⟶ X'} {p : Y ⟶ Y'} {c : X ⟶ Y} (c' : X' ≅ Y')
    (hr : r ≫ c = c ≫ s) (hr' : r' ≫ c'.hom = c'.hom ≫ s') (ht : t ≫ c'.hom = c ≫ p)
    (hs : s ≫ p = p ≫ s') : r ≫ t = t ≫ r' := by
  rw [← cancel_mono c'.hom]
  simp only [Category.assoc, ht, hr', hs, reassoc_of% hr, reassoc_of% ht]

end Auxiliary

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  {E : Type w} [Category.{x} E] [MonoidalCategory E] [Preadditive E] [Linear R E]

namespace DiagonalRepAction

attribute [instance] monoidal additive linear

variable (D : DiagonalRepAction R H Γ E) (I : Type) [Finite I] {J : Type} [Finite J]

/-- The monoid `I → Γ` acts trivially on the value at the trivial representation. -/
@[simp]
theorem ρ_tensorUnit (γ : I → Γ) : (D.ρ I (𝟙_ _) γ).asHom = 𝟙 _ := by
  -- The trivial representation is the pullback along the map from the empty type, and there only
  -- the neutral element acts.
  obtain ⟨f⟩ : Nonempty (Empty → I) := ⟨Empty.elim⟩
  have h₁ : (D.ρ I ((repPullbackProjective R H f).obj (𝟙_ (PowerRep R H Empty))) γ).asHom =
      𝟙 _ := by
    have h := D.ρ_pullback f γ (𝟙_ (PowerRep R H Empty))
    rw [Subsingleton.elim (γ ∘ f) 1, map_one, End.one_asHom] at h
    exact (cancel_mono (D.functor.map ((PowerRep.diagonalComp R H f).hom.app
      (𝟙_ (PowerRep R H Empty))))).1
      (h.trans ((Category.comp_id _).trans (Category.id_comp _).symm))
  have h₂ := D.ρ_naturality I γ (ε (repPullbackProjective R H f))
  exact (cancel_mono (D.functor.map ((PowerRep.diagonal R H I).map
    (ε (repPullbackProjective R H f))))).1
      (h₂.trans ((congrArg (D.functor.map ((PowerRep.diagonal R H I).map
        (ε (repPullbackProjective R H f))) ≫ ·) h₁).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The functor from the representations of `G^I` to the actions of `I → Γ`: the restriction to the
diagonal, followed by the functor of `D`, with the actions of `D`. -/
-- Exposed: the statements below need its values to unfold to values of `D.functor`.
@[expose] noncomputable def powerFunctor : PowerRep R H I ⥤ Action E (I → Γ) :=
  (PowerRep.diagonal R H I ⋙ D.functor).toAction (D.ρ I) fun γ _ _ a ↦ D.ρ_naturality I γ a

/-- The unit map of the composite functor is invariant. -/
private theorem ε_comp_ρ (γ : I → Γ) :
    ε (PowerRep.diagonal R H I ⋙ D.functor) ≫ (D.ρ I (𝟙_ _) γ).asHom =
      ε (PowerRep.diagonal R H I ⋙ D.functor) :=
  (congrArg (ε (PowerRep.diagonal R H I ⋙ D.functor) ≫ ·) (D.ρ_tensorUnit I γ)).trans
    (Category.comp_id _)

/-- The functor `powerFunctor` is monoidal, with the structure maps of the composite functor. -/
noncomputable instance powerFunctorMonoidal : (D.powerFunctor I).Monoidal :=
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (by exact D.ε_comp_ρ I) (D.ρ_tensor I)

/-- The functor `powerFunctor` is additive. -/
instance powerFunctor_additive : (D.powerFunctor I).Additive :=
  (PowerRep.diagonal R H I ⋙ D.functor).toAction_additive (D.ρ I)
    fun γ _ _ a ↦ D.ρ_naturality I γ a

/-- The functor `powerFunctor` is `R`-linear. -/
instance powerFunctor_linear : (D.powerFunctor I).Linear R :=
  (PowerRep.diagonal R H I ⋙ D.functor).toAction_linear (D.ρ I)
    fun γ _ _ a ↦ D.ρ_naturality I γ a

/-- The underlying object of a value of `powerFunctor`. -/
@[simp]
theorem powerFunctor_obj_V (V : PowerRep R H I) :
    ((D.powerFunctor I).obj V).V = D.functor.obj ((PowerRep.diagonal R H I).obj V) :=
  (rfl)

/-- The action on a value of `powerFunctor`. -/
@[simp]
theorem powerFunctor_obj_ρ (V : PowerRep R H I) : ((D.powerFunctor I).obj V).ρ = D.ρ I V :=
  (rfl)

/-- The underlying morphism of a value of `powerFunctor`. -/
@[simp]
theorem powerFunctor_map_hom {V W : PowerRep R H I} (a : V ⟶ W) :
    ((D.powerFunctor I).map a).hom = D.functor.map ((PowerRep.diagonal R H I).map a) :=
  (rfl)

/-- The unit map of `powerFunctor` is the unit map of the composite functor. -/
@[simp]
theorem powerFunctor_ε_hom :
    (ε (D.powerFunctor I)).hom = ε (PowerRep.diagonal R H I ⋙ D.functor) :=
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_ε_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I)

/-- The tensor maps of `powerFunctor` are the tensor maps of the composite functor. -/
@[simp]
theorem powerFunctor_μ_hom (V W : PowerRep R H I) :
    (μ (D.powerFunctor I) V W).hom = μ (PowerRep.diagonal R H I ⋙ D.functor) V W :=
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_μ_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I) V W

variable {I}

/-- The comparison of the functors `powerFunctor` for a map `f : I → J`: the value of the functor of
`D` at `PowerRep.diagonalComp`. -/
@[expose] noncomputable def powerFunctorPullbackIso (f : I → J) :
    repPullbackProjective R H f ⋙ D.powerFunctor J ≅
      D.powerFunctor I ⋙ Action.res E (funLeftMonoidHom Γ f) :=
  NatIso.ofComponents
    (fun V ↦ Action.mkIso (D.functor.mapIso ((PowerRep.diagonalComp R H f).app V)) fun γ ↦ by
      have h := D.ρ_pullback f γ V
      rw [← funLeftMonoidHom_apply Γ f γ] at h
      exact h)
    fun a ↦ Action.Hom.ext
      ((Functor.whiskerRight (PowerRep.diagonalComp R H f).hom D.functor).naturality a)

/-- The underlying morphism of `powerFunctorPullbackIso`. -/
@[simp]
theorem powerFunctorPullbackIso_hom_app_hom (f : I → J) (V : PowerRep R H I) :
    ((D.powerFunctorPullbackIso f).hom.app V).hom =
      D.functor.map ((PowerRep.diagonalComp R H f).hom.app V) :=
  (rfl)

/-- The underlying morphism of the inverse of `powerFunctorPullbackIso`. -/
@[simp]
theorem powerFunctorPullbackIso_inv_app_hom (f : I → J) (V : PowerRep R H I) :
    ((D.powerFunctorPullbackIso f).inv.app V).hom =
      D.functor.map ((PowerRep.diagonalComp R H f).inv.app V) :=
  (rfl)

/-- The comparison `powerFunctorPullbackIso` is monoidal. -/
instance isMonoidal_powerFunctorPullbackIso_hom (f : I → J) :
    NatTrans.IsMonoidal (D.powerFunctorPullbackIso f).hom where
  unit := by
    have h₀ := congrArg Action.Hom.hom
      (Functor.LaxMonoidal.comp_ε (repPullbackProjective R H f) (D.powerFunctor J))
    have h : (ε (repPullbackProjective R H f ⋙ D.powerFunctor J)).hom =
        ε ((repPullbackProjective R H f ⋙ PowerRep.diagonal R H J) ⋙ D.functor) :=
      h₀.trans ((congrArg (· ≫ D.functor.map ((PowerRep.diagonal R H J).map
        (ε (repPullbackProjective R H f)))) (D.powerFunctor_ε_hom J)).trans
          ((Functor.LaxMonoidal.comp_ε (repPullbackProjective R H f)
            (PowerRep.diagonal R H J ⋙ D.functor)).symm.trans (comp_comp_ε _ _ _)))
    have h₁ := NatTrans.IsMonoidal.unit
      (τ := Functor.whiskerRight (PowerRep.diagonalComp R H f).hom D.functor)
    have h₂ := (comp_res_ε_hom (D.powerFunctor I) (funLeftMonoidHom Γ f)).trans
      (D.powerFunctor_ε_hom I)
    exact Action.Hom.ext ((congrArg (· ≫ D.functor.map
      ((PowerRep.diagonalComp R H f).hom.app (𝟙_ (PowerRep R H I)))) h).trans (h₁.trans h₂.symm))
  tensor V W := by
    have h₀ := congrArg Action.Hom.hom
      (Functor.LaxMonoidal.comp_μ (repPullbackProjective R H f) (D.powerFunctor J) V W)
    have h : (μ (repPullbackProjective R H f ⋙ D.powerFunctor J) V W).hom =
        μ ((repPullbackProjective R H f ⋙ PowerRep.diagonal R H J) ⋙ D.functor) V W :=
      h₀.trans ((congrArg (· ≫ D.functor.map ((PowerRep.diagonal R H J).map
        (μ (repPullbackProjective R H f) V W))) (D.powerFunctor_μ_hom J _ _)).trans
          ((Functor.LaxMonoidal.comp_μ (repPullbackProjective R H f)
            (PowerRep.diagonal R H J ⋙ D.functor) V W).symm.trans (comp_comp_μ _ _ _ V W)))
    have h₁ := NatTrans.IsMonoidal.tensor
      (τ := Functor.whiskerRight (PowerRep.diagonalComp R H f).hom D.functor) V W
    have h₂ := (comp_res_μ_hom (D.powerFunctor I) (funLeftMonoidHom Γ f) V W).trans
      (D.powerFunctor_μ_hom I V W)
    exact Action.Hom.ext ((congrArg (· ≫ D.functor.map
      ((PowerRep.diagonalComp R H f).hom.app (V ⊗ W))) h).trans (h₁.trans
        (congrArg ((D.functor.map ((PowerRep.diagonalComp R H f).hom.app V) ⊗ₘ
          D.functor.map ((PowerRep.diagonalComp R H f).hom.app W)) ≫ ·) h₂.symm)))

/-- The coherent action of the representations of the powers `G^I` that `D` defines. The functor for
`I` is the restriction to the diagonal, followed by the functor of `D`. -/
-- Exposed: the isomorphisms below need its functors to unfold to `powerFunctor`.
@[expose] noncomputable def toPowerRepAction : PowerRepAction R H Γ E where
  functor I _ := D.powerFunctor I
  monoidal I _ := D.powerFunctorMonoidal I
  additive I _ := D.powerFunctor_additive I
  linear I _ := D.powerFunctor_linear I
  pullbackIso f := D.powerFunctorPullbackIso f
  isMonoidal_pullbackIso f := D.isMonoidal_powerFunctorPullbackIso_hom f
  pullbackIso_id _ _ V := congrArg D.functor.map (PowerRep.diagonalComp_id_hom_app R H V)
  pullbackIso_comp f g V :=
    (D.functor.map_comp _ _).symm.trans
      ((congrArg D.functor.map (PowerRep.diagonalComp_comp_hom_app R H f g V)).trans
        (D.functor.map_comp _ _))

/-- The functors of `toPowerRepAction`. -/
@[simp]
theorem toPowerRepAction_functor : D.toPowerRepAction.functor I = D.powerFunctor I :=
  (rfl)

/-- The comparisons of `toPowerRepAction`. -/
@[simp]
theorem toPowerRepAction_pullbackIso (f : I → J) :
    D.toPowerRepAction.pullbackIso f = D.powerFunctorPullbackIso f :=
  (rfl)

end DiagonalRepAction

namespace PowerRepAction

variable (T : PowerRepAction R H Γ E) {I J : Type} [Finite I] [Finite J]

/-- The value of the functor for one point at the restriction of `V` to the diagonal is the value of
the functor for `I` at `V`, as an isomorphism in `E`. -/
noncomputable def diagonalIso (V : PowerRep R H I) :
    ((T.functor Unit).obj ((PowerRep.diagonal R H I).obj V)).V ≅ ((T.functor I).obj V).V :=
  (Action.forget E (Unit → Γ)).mapIso ((T.pullbackIso fun _ : I ↦ ()).app V)

/-- `diagonalIso` is the underlying morphism of the comparison for the map to one point. -/
theorem diagonalIso_hom (V : PowerRep R H I) :
    (T.diagonalIso V).hom = ((T.pullbackIso fun _ : I ↦ ()).hom.app V).hom :=
  (rfl)

/-- The inverse of `diagonalIso` is the underlying morphism of the inverse comparison for the map to
one point. -/
theorem diagonalIso_inv (V : PowerRep R H I) :
    (T.diagonalIso V).inv = ((T.pullbackIso fun _ : I ↦ ()).inv.app V).hom :=
  (rfl)

/-- `diagonalIso` is natural in the representation. -/
@[reassoc]
theorem diagonalIso_hom_naturality {V W : PowerRep R H I} (a : V ⟶ W) :
    ((T.functor Unit).map ((PowerRep.diagonal R H I).map a)).hom ≫ (T.diagonalIso W).hom =
      (T.diagonalIso V).hom ≫ ((T.functor I).map a).hom :=
  T.pullbackIso_hom_naturality (fun _ : I ↦ ()) a

/-- `diagonalIso` is compatible with the comparison for a map of finite types. -/
@[reassoc]
theorem map_diagonalComp_comp_diagonalIso_hom (f : I → J) (V : PowerRep R H I) :
    ((T.functor Unit).map ((PowerRep.diagonalComp R H f).hom.app V)).hom ≫
        (T.diagonalIso V).hom =
      (T.diagonalIso ((repPullbackProjective R H f).obj V)).hom ≫
        ((T.pullbackIso f).hom.app V).hom :=
  T.pullbackIso_comp f (fun _ : J ↦ ()) V

/-- `diagonalIso` is compatible with the unit maps. -/
theorem ε_comp_diagonalIso_hom :
    (ε (PowerRep.diagonal R H I ⋙ T.functor Unit)).hom ≫ (T.diagonalIso (𝟙_ _)).hom =
      (ε (T.functor I)).hom := by
  have h := congrArg Action.Hom.hom
    (NatTrans.IsMonoidal.unit (τ := (T.pullbackIso fun _ : I ↦ ()).hom))
  exact h.trans (comp_res_ε_hom (T.functor I) (funLeftMonoidHom Γ fun _ : I ↦ ()))

/-- `diagonalIso` is compatible with the tensor maps. -/
theorem μ_comp_diagonalIso_hom (V W : PowerRep R H I) :
    (μ (PowerRep.diagonal R H I ⋙ T.functor Unit) V W).hom ≫ (T.diagonalIso (V ⊗ W)).hom =
      ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) ≫ (μ (T.functor I) V W).hom := by
  have h := congrArg Action.Hom.hom
    (NatTrans.IsMonoidal.tensor (τ := (T.pullbackIso fun _ : I ↦ ()).hom) V W)
  exact h.trans (congrArg (((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) ≫ ·)
    (comp_res_μ_hom (T.functor I) (funLeftMonoidHom Γ fun _ : I ↦ ()) V W))

/-- The action of `I → Γ` on the value of the functor for one point at the restriction of `V` to the
diagonal: the action on the value of the functor for `I` at `V`, transported along `diagonalIso`. -/
noncomputable def diagonalρ (V : PowerRep R H I) :
    (I → Γ) →* End ((T.functor Unit).obj ((PowerRep.diagonal R H I).obj V)).V :=
  (T.diagonalIso V).symm.conj.toMonoidHom.comp ((T.functor I).obj V).ρ

/-- The transported action is the conjugate of the action on the value of the functor for `I`. -/
theorem diagonalρ_apply_asHom (V : PowerRep R H I) (γ : I → Γ) :
    (T.diagonalρ V γ).asHom =
      (T.diagonalIso V).hom ≫ (((T.functor I).obj V).ρ γ).asHom ≫ (T.diagonalIso V).inv :=
  Iso.conj_apply_asHom (T.diagonalIso V).symm (((T.functor I).obj V).ρ γ)

/-- `diagonalIso` takes the transported action to the action on the value of the functor for
`I`. -/
@[reassoc]
theorem diagonalρ_comp_diagonalIso_hom (V : PowerRep R H I) (γ : I → Γ) :
    (T.diagonalρ V γ).asHom ≫ (T.diagonalIso V).hom =
      (T.diagonalIso V).hom ≫ (((T.functor I).obj V).ρ γ).asHom := by
  rw [diagonalρ_apply_asHom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The functor of a coherent action for one point, with the actions of the powers of `Γ` that the
comparisons for the maps `I → Unit` transport to it. -/
-- Exposed: the isomorphisms below need its functor to unfold.
@[expose] noncomputable def toDiagonalRepAction : DiagonalRepAction R H Γ E where
  functor := T.functor Unit ⋙ Action.forget E (Unit → Γ)
  ρ _ _ V := T.diagonalρ V
  ρ_naturality I _ γ V W a := by
    exact comp_eq_comp_of_conj (T.diagonalIso W) (T.diagonalρ_comp_diagonalIso_hom V γ)
      (T.diagonalρ_comp_diagonalIso_hom W γ) (T.diagonalIso_hom_naturality a)
      (((T.functor I).map a).comm γ)
  ρ_tensor I _ γ V W := by
    have hr : ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫
          ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) =
        ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) ≫
          ((((T.functor I).obj V).ρ γ).asHom ⊗ₘ (((T.functor I).obj W).ρ γ).asHom) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, diagonalρ_comp_diagonalIso_hom,
        diagonalρ_comp_diagonalIso_hom]
    have ht := (congrArg (· ≫ (T.diagonalIso (V ⊗ W)).hom)
      (comp_comp_forget_μ (PowerRep.diagonal R H I) (T.functor Unit) V W)).trans
        (T.μ_comp_diagonalIso_hom V W)
    exact comp_eq_comp_of_conj (T.diagonalIso (V ⊗ W)) hr
      (T.diagonalρ_comp_diagonalIso_hom (V ⊗ W) γ) ht ((μ (T.functor I) V W).comm γ)
  ρ_pullback f γ V := by
    exact comp_eq_comp_of_conj (T.diagonalIso V) (T.diagonalρ_comp_diagonalIso_hom _ γ)
      (T.diagonalρ_comp_diagonalIso_hom V (γ ∘ f)) (T.map_diagonalComp_comp_diagonalIso_hom f V)
      (T.ρ_comp_pullbackIso_hom f V γ)

/-- The functor of `toDiagonalRepAction`. -/
@[simp]
theorem toDiagonalRepAction_functor :
    T.toDiagonalRepAction.functor = T.functor Unit ⋙ Action.forget E (Unit → Γ) :=
  (rfl)

/-- The actions of `toDiagonalRepAction`. -/
@[simp]
theorem toDiagonalRepAction_ρ (V : PowerRep R H I) :
    T.toDiagonalRepAction.ρ I V = T.diagonalρ V :=
  (rfl)

variable (I) in
/-- A coherent action is determined by its functor for one point and the transported actions: the
functor for `I` that `toDiagonalRepAction` defines is the functor for `I` of `T`. -/
noncomputable def toDiagonalRepActionIso :
    T.toDiagonalRepAction.toPowerRepAction.functor I ≅ T.functor I :=
  NatIso.ofComponents
    (fun V ↦ Action.mkIso (T.diagonalIso V) (T.diagonalρ_comp_diagonalIso_hom V))
    fun a ↦ Action.Hom.ext (T.diagonalIso_hom_naturality a)

/-- The underlying morphism of `toDiagonalRepActionIso` is `diagonalIso`. -/
@[simp]
theorem toDiagonalRepActionIso_hom_app_hom (V : PowerRep R H I) :
    ((T.toDiagonalRepActionIso I).hom.app V).hom = (T.diagonalIso V).hom :=
  (rfl)

/-- The underlying morphism of the inverse of `toDiagonalRepActionIso` is the inverse of
`diagonalIso`. -/
@[simp]
theorem toDiagonalRepActionIso_inv_app_hom (V : PowerRep R H I) :
    ((T.toDiagonalRepActionIso I).inv.app V).hom = (T.diagonalIso V).inv :=
  (rfl)

/-- The isomorphism `toDiagonalRepActionIso` is monoidal. -/
instance isMonoidal_toDiagonalRepActionIso_hom :
    NatTrans.IsMonoidal (T.toDiagonalRepActionIso I).hom where
  unit := Action.Hom.ext <|
    (congrArg (· ≫ (T.diagonalIso (𝟙_ (PowerRep R H I))).hom)
      ((T.toDiagonalRepAction.powerFunctor_ε_hom I).trans (comp_comp_forget_ε
        (PowerRep.diagonal R H I) (T.functor Unit)))).trans
        T.ε_comp_diagonalIso_hom
  tensor V W := Action.Hom.ext <|
    (congrArg (· ≫ (T.diagonalIso (V ⊗ W)).hom)
      ((T.toDiagonalRepAction.powerFunctor_μ_hom I V W).trans (comp_comp_forget_μ
        (PowerRep.diagonal R H I) (T.functor Unit) V W))).trans
        (T.μ_comp_diagonalIso_hom V W)

/-- The isomorphisms `toDiagonalRepActionIso` respect the comparisons for the maps of finite types,
as an equation between underlying morphisms in `E`. -/
theorem pullbackIso_comp_toDiagonalRepActionIso (f : I → J) (V : PowerRep R H I) :
    ((T.toDiagonalRepAction.toPowerRepAction.pullbackIso f).hom.app V).hom ≫
        ((T.toDiagonalRepActionIso I).hom.app V).hom =
      ((T.toDiagonalRepActionIso J).hom.app ((repPullbackProjective R H f).obj V)).hom ≫
        ((T.pullbackIso f).hom.app V).hom :=
  T.map_diagonalComp_comp_diagonalIso_hom f V

end PowerRepAction

namespace DiagonalRepAction

variable (D : DiagonalRepAction R H Γ E) {I : Type} [Finite I]

/-- The functor for one point of the coherent action that `D` defines is the functor of `D`. -/
noncomputable def toPowerRepActionIso :
    D.toPowerRepAction.toDiagonalRepAction.functor ≅ D.functor :=
  NatIso.ofComponents (fun V ↦ D.functor.mapIso ((PowerRep.diagonalUnit R H).app V))
    fun a ↦ (Functor.whiskerRight (PowerRep.diagonalUnit R H).hom D.functor).naturality a

/-- The components of `toPowerRepActionIso` are the values of the functor of `D` at
`PowerRep.diagonalUnit`. -/
@[simp]
theorem toPowerRepActionIso_hom_app (V : PowerRep R H Unit) :
    D.toPowerRepActionIso.hom.app V = D.functor.map ((PowerRep.diagonalUnit R H).hom.app V) :=
  (rfl)

/-- The components of the inverse of `toPowerRepActionIso` are the values of the functor of `D` at
the inverse of `PowerRep.diagonalUnit`. -/
@[simp]
theorem toPowerRepActionIso_inv_app (V : PowerRep R H Unit) :
    D.toPowerRepActionIso.inv.app V = D.functor.map ((PowerRep.diagonalUnit R H).inv.app V) :=
  (rfl)

/-- The isomorphism `toPowerRepActionIso` is monoidal. -/
instance isMonoidal_toPowerRepActionIso_hom :
    NatTrans.IsMonoidal D.toPowerRepActionIso.hom where
  unit := by
    have h := NatTrans.IsMonoidal.unit
      (τ := Functor.whiskerRight (PowerRep.diagonalUnit R H).hom D.functor)
    exact (congrArg
      (· ≫ D.functor.map ((PowerRep.diagonalUnit R H).hom.app (𝟙_ (PowerRep R H Unit))))
      ((comp_forget_ε (D.powerFunctor Unit)).trans (D.powerFunctor_ε_hom Unit))).trans
        (h.trans (id_comp_ε D.functor))
  tensor V W := by
    have h := NatTrans.IsMonoidal.tensor
      (τ := Functor.whiskerRight (PowerRep.diagonalUnit R H).hom D.functor) V W
    exact (congrArg (· ≫ D.functor.map ((PowerRep.diagonalUnit R H).hom.app (V ⊗ W)))
      ((comp_forget_μ (D.powerFunctor Unit) V W).trans (D.powerFunctor_μ_hom Unit V W))).trans
        (h.trans (congrArg ((D.functor.map ((PowerRep.diagonalUnit R H).hom.app V) ⊗ₘ
          D.functor.map ((PowerRep.diagonalUnit R H).hom.app W)) ≫ ·) (id_comp_μ D.functor V W)))

/-- The isomorphism `toPowerRepActionIso` respects the actions of the powers of `Γ`. -/
theorem ρ_comp_toPowerRepActionIso (V : PowerRep R H I) (γ : I → Γ) :
    (D.toPowerRepAction.toDiagonalRepAction.ρ I V γ).asHom ≫
        D.toPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) =
      D.toPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) ≫ (D.ρ I V γ).asHom := by
  have h : (D.toPowerRepAction.diagonalIso V).hom =
      D.toPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) :=
    congrArg D.functor.map (PowerRep.diagonalComp_unit_hom_app R H V)
  exact (congrArg ((D.toPowerRepAction.diagonalρ V γ).asHom ≫ ·) h).symm.trans
    ((D.toPowerRepAction.diagonalρ_comp_diagonalIso_hom V γ).trans
      (congrArg (· ≫ (D.ρ I V γ).asHom) h))

end DiagonalRepAction

end TauCeti
