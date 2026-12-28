/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
public import TauCeti.CategoryTheory.Action.FunctorLift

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
* `TauCeti.PowerRep.diagonalExternalTensorIso`: the restriction of an external tensor product to the
  diagonal is the tensor product of the restrictions.
* `TauCeti.PowerRep.toDiagonalExternalTensor` and `TauCeti.PowerRep.ofDiagonalExternalTensor`: maps
  `1 ⟶ V ⊗ W` and `V ⊗ W ⟶ 1` of representations of `G^I`, as maps to and from the restriction of
  the external tensor product `V ⊠ W` to the diagonal.
* `TauCeti.DiagonalRepAction`: an `R`-linear monoidal functor on the representations of `G`, with
  actions of the powers of `Γ` on its values at restrictions to the diagonal.
* `TauCeti.DiagonalRepAction.toPowerRepAction`: the coherent action of the powers.
* `TauCeti.PowerRepAction.toDiagonalRepAction`: the functor for one point, with the actions that
  the comparisons for `I → Unit` transport to it.
* `TauCeti.PowerRepAction.powerFunctorToDiagonalRepActionIso` and
  `TauCeti.DiagonalRepAction.functorToPowerRepActionIso`: the two composites are the identity up to
  isomorphism.

## Main results

* `TauCeti.PowerRepAction.map_diagonalExternalTensorIso_hom_comp_δ`: for a coherent action, the
  comparison `TauCeti.PowerRep.diagonalExternalTensorIso` is compatible with
  `TauCeti.PowerRepAction.externalTensorIso`.
* `TauCeti.PowerRepAction.map_toDiagonalExternalTensor_comp_diagonalIso_hom` and
  `TauCeti.PowerRepAction.diagonalIso_inv_comp_map_ofDiagonalExternalTensor`: the values of the
  functor for one point at `toDiagonalExternalTensor a` and `ofDiagonalExternalTensor b` are the
  images of `a` and `b` under the functor for `I`.
* `TauCeti.DiagonalRepAction.ρ_tensorUnit`: the actions on the value at the trivial representation
  are trivial. This follows from the compatibility with the map from the empty type.
* `TauCeti.PowerRepAction.pullbackIso_hom_comp_powerFunctorToDiagonalRepActionIso_hom`: the first
  isomorphism respects the comparisons for the maps of finite types.
* `TauCeti.DiagonalRepAction.ρ_comp_functorToPowerRepActionIso_hom`: the second isomorphism
  respects the actions.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w x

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

/-- The comparison `diagonalUnit` is the comparison `repPullbackProjectiveId` for one point. -/
theorem diagonalUnit_def : diagonalUnit R H = repPullbackProjectiveId R H Unit :=
  (rfl)

variable {I J K : Type*} [Finite I] [Finite J] [Finite K]

/-- The restriction to the diagonal after the pullback along `f : I → J` is the restriction to the
diagonal. -/
noncomputable def diagonalComp (f : I → J) :
    repPullbackProjective R H f ⋙ diagonal R H J ≅ diagonal R H I :=
  repPullbackProjectiveComp R H f fun _ ↦ ()

/-- The comparison `diagonalComp` is the comparison `repPullbackProjectiveComp` for `f` and the map
to one point. -/
theorem diagonalComp_def (f : I → J) :
    diagonalComp R H f = repPullbackProjectiveComp R H f fun _ ↦ () :=
  (rfl)

/-- The comparison `diagonalComp` acts by the identity on the underlying modules. -/
@[simp]
theorem diagonalComp_hom_app_toLinearMap (f : I → J) (V : PowerRep R H I) :
    ((diagonalComp R H f).hom.app V).hom.hom.toLinearMap = LinearMap.id := by
  rw [diagonalComp_def]
  exact (congrArg (·.hom.toLinearMap)
    (repPullbackProjectiveComp_hom_app_hom R H f (fun _ ↦ ()) V)).trans
      (repPullbackComp_hom_app_toLinearMap R H f _ V.obj)

/-- The inverse of `diagonalComp` acts by the identity on the underlying modules. -/
@[simp]
theorem diagonalComp_inv_app_toLinearMap (f : I → J) (V : PowerRep R H I) :
    ((diagonalComp R H f).inv.app V).hom.hom.toLinearMap = LinearMap.id := by
  rw [diagonalComp_def]
  exact (congrArg (·.hom.toLinearMap)
    (repPullbackProjectiveComp_inv_app_hom R H f (fun _ ↦ ()) V)).trans
      (repPullbackComp_inv_app_toLinearMap R H f _ V.obj)

/-- The comparison `diagonalUnit` is monoidal. -/
instance isMonoidal_diagonalUnit_hom : NatTrans.IsMonoidal (diagonalUnit R H).hom := by
  rw [diagonalUnit_def]
  exact isMonoidal_repPullbackProjectiveId_hom R H Unit

/-- The comparison `diagonalComp` is monoidal. -/
instance isMonoidal_diagonalComp_hom (f : I → J) :
    NatTrans.IsMonoidal (diagonalComp R H f).hom := by
  rw [diagonalComp_def]
  exact isMonoidal_repPullbackProjectiveComp_hom R H f fun _ ↦ ()

/-- The comparison `diagonalComp` for the identity of `I` is the restriction to the diagonal of
`repPullbackProjectiveId`. -/
theorem diagonalComp_id_hom_app (V : PowerRep R H I) :
    (diagonalComp R H (id : I → I)).hom.app V =
      (diagonal R H I).map ((repPullbackProjectiveId R H I).hom.app V) := by
  have h := NatTrans.congr_app (repPullbackProjectiveComp_id_left R H fun _ : I ↦ ()) V
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app] at h
  rw [diagonalComp_def]
  -- `Functor.comp_obj` and `Functor.id_obj` identify the object of the identity in `h`.
  exact h.trans (Category.comp_id _)

/-- The comparison `diagonalComp` for a composite is the composite of the two comparisons. -/
theorem diagonalComp_comp_hom_app (f : I → J) (g : J → K) (V : PowerRep R H I) :
    (diagonal R H K).map ((repPullbackProjectiveComp R H f g).hom.app V) ≫
        (diagonalComp R H (g ∘ f)).hom.app V =
      (diagonalComp R H g).hom.app ((repPullbackProjective R H f).obj V) ≫
        (diagonalComp R H f).hom.app V := by
  have h := NatTrans.congr_app (repPullbackProjectiveComp_assoc R H f g fun _ ↦ ()) V
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app] at h
  simp only [diagonalComp_def]
  -- `Functor.comp_obj` identifies the object of the identity in `h`.
  exact (h.trans (Category.id_comp _)).symm

/-- The comparison `diagonalComp` for the map to one point is `diagonalUnit`. -/
theorem diagonalComp_unit_hom_app (V : PowerRep R H I) :
    (diagonalComp R H fun _ : I ↦ ()).hom.app V =
      (diagonalUnit R H).hom.app ((diagonal R H I).obj V) := by
  have h := NatTrans.congr_app (repPullbackProjectiveComp_id_right R H fun _ : I ↦ ()) V
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
  rw [diagonalComp_def, diagonalUnit_def]
  -- `Functor.comp_obj` and `Functor.id_obj` identify the object of the identity in `h`.
  exact h.trans (Category.comp_id _)

variable {R H}

/-- The restriction of an external tensor product to the diagonal is the tensor product of the
restrictions of the two factors. -/
noncomputable def diagonalExternalTensorIso (V : PowerRep R H I) (W : PowerRep R H J) :
    (diagonal R H (I ⊕ J)).obj (externalTensor V W) ≅
      (diagonal R H I).obj V ⊗ (diagonal R H J).obj W :=
  -- The composite of an inclusion with the map `I ⊕ J → Unit` is the map to `Unit`, by definition.
  (Functor.Monoidal.μIso (diagonal R H (I ⊕ J)) _ _).symm ≪≫
    ((diagonalComp R H Sum.inl).app V ⊗ᵢ (diagonalComp R H Sum.inr).app W)

/-- The comparison `diagonalExternalTensorIso` is the inverse tensor map of the restriction to the
diagonal, followed by the comparisons for the two inclusions. -/
theorem diagonalExternalTensorIso_hom (V : PowerRep R H I) (W : PowerRep R H J) :
    (diagonalExternalTensorIso V W).hom = δ (diagonal R H (I ⊕ J)) _ _ ≫
      ((diagonalComp R H Sum.inl).hom.app V ⊗ₘ (diagonalComp R H Sum.inr).hom.app W) :=
  (rfl)

/-- The inverse of `diagonalExternalTensorIso` is the tensor product of the inverse comparisons for
the two inclusions, followed by the tensor map of the restriction to the diagonal. -/
theorem diagonalExternalTensorIso_inv (V : PowerRep R H I) (W : PowerRep R H J) :
    (diagonalExternalTensorIso V W).inv =
      ((diagonalComp R H Sum.inl).inv.app V ⊗ₘ (diagonalComp R H Sum.inr).inv.app W) ≫
        μ (diagonal R H (I ⊕ J)) _ _ :=
  (rfl)

/-- The comparison `diagonalExternalTensorIso` is natural in the two representations. -/
@[reassoc]
theorem diagonalExternalTensorIso_hom_naturality {V V' : PowerRep R H I} {W W' : PowerRep R H J}
    (f : V ⟶ V') (g : W ⟶ W') :
    (diagonal R H (I ⊕ J)).map (externalTensorMap f g) ≫ (diagonalExternalTensorIso V' W').hom =
      (diagonalExternalTensorIso V W).hom ≫
        ((diagonal R H I).map f ⊗ₘ (diagonal R H J).map g) := by
  have h1 := (diagonalComp R H (Sum.inl : I → I ⊕ J)).hom.naturality f
  have h2 := (diagonalComp R H (Sum.inr : J → I ⊕ J)).hom.naturality g
  rw [Functor.comp_map] at h1 h2
  rw [externalTensorMap_def, diagonalExternalTensorIso_hom, diagonalExternalTensorIso_hom,
    ← δ_natural_assoc, tensorHom_comp_tensorHom, h1, h2, Category.assoc, tensorHom_comp_tensorHom]

/-- The inverse of `diagonalExternalTensorIso` is natural in the two representations. -/
@[reassoc]
theorem diagonalExternalTensorIso_inv_naturality {V V' : PowerRep R H I} {W W' : PowerRep R H J}
    (f : V ⟶ V') (g : W ⟶ W') :
    ((diagonal R H I).map f ⊗ₘ (diagonal R H J).map g) ≫ (diagonalExternalTensorIso V' W').inv =
      (diagonalExternalTensorIso V W).inv ≫ (diagonal R H (I ⊕ J)).map (externalTensorMap f g) := by
  rw [Iso.eq_inv_comp, ← diagonalExternalTensorIso_hom_naturality_assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- The comparison `diagonalExternalTensorIso` is the identity on the tensor product of the
modules. -/
@[simp]
theorem diagonalExternalTensorIso_hom_toLinearMap (V : PowerRep R H I) (W : PowerRep R H J) :
    (diagonalExternalTensorIso V W).hom.hom.hom.toLinearMap = LinearMap.id := by
  rw [diagonalExternalTensorIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    FGComoduleCat.toLinearMap_comp]
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, repPullbackProjective_δ_hom, repPullback_δ_toLinearMap,
    ObjectProperty.tensorHom_def, ObjectProperty.homMk_hom, FGComoduleCat.tensorHom_toLinearMap,
    diagonalComp_hom_app_toLinearMap, diagonalComp_hom_app_toLinearMap]
  -- The restrictions keep the modules, by definition, so all identities are those of `V` and `W`.
  exact LinearMap.congr_fun (TensorProduct.map_id (R := R) (M := V.obj) (N := W.obj)) x

/-- The inverse of `diagonalExternalTensorIso` is the identity on the tensor product of the
modules. -/
@[simp]
theorem diagonalExternalTensorIso_inv_toLinearMap (V : PowerRep R H I) (W : PowerRep R H J) :
    (diagonalExternalTensorIso V W).inv.hom.hom.toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hx := (diagonalExternalTensorIso V W).inv_hom_id_apply x
  -- A morphism of comodules is applied to an element through its linear map, by definition. So the
  -- left side of `hx` is the value of the linear map of `hom` at the left side of the goal.
  exact (LinearMap.congr_fun (diagonalExternalTensorIso_hom_toLinearMap V W) _).symm.trans hx

/-! ### Maps between the unit and an external tensor product on the diagonal -/

variable {V W : PowerRep R H I}

/-- A map `a : 1 ⟶ V ⊗ W` of representations of `G^I`, as a map from the unit to the restriction of
`V ⊠ W` to the diagonal `G` of `G^(I ⊕ I)`. -/
noncomputable def toDiagonalExternalTensor (a : 𝟙_ _ ⟶ V ⊗ W) :
    𝟙_ _ ⟶ (diagonal R H (I ⊕ I)).obj (externalTensor V W) :=
  ε (diagonal R H I) ≫ (diagonal R H I).map a ≫ δ (diagonal R H I) V W ≫
    (diagonalExternalTensorIso V W).inv

/-- The defining formula of `toDiagonalExternalTensor`. -/
theorem toDiagonalExternalTensor_def (a : 𝟙_ _ ⟶ V ⊗ W) :
    toDiagonalExternalTensor a = ε (diagonal R H I) ≫ (diagonal R H I).map a ≫
      δ (diagonal R H I) V W ≫ (diagonalExternalTensorIso V W).inv :=
  (rfl)

/-- A map `b : V ⊗ W ⟶ 1` of representations of `G^I`, as a map to the unit from the restriction of
`V ⊠ W` to the diagonal `G` of `G^(I ⊕ I)`. -/
noncomputable def ofDiagonalExternalTensor (b : V ⊗ W ⟶ 𝟙_ _) :
    (diagonal R H (I ⊕ I)).obj (externalTensor V W) ⟶ 𝟙_ _ :=
  (diagonalExternalTensorIso V W).hom ≫ μ (diagonal R H I) V W ≫ (diagonal R H I).map b ≫
    η (diagonal R H I)

/-- The defining formula of `ofDiagonalExternalTensor`. -/
theorem ofDiagonalExternalTensor_def (b : V ⊗ W ⟶ 𝟙_ _) :
    ofDiagonalExternalTensor b = (diagonalExternalTensorIso V W).hom ≫ μ (diagonal R H I) V W ≫
      (diagonal R H I).map b ≫ η (diagonal R H I) :=
  (rfl)

/-- The map `toDiagonalExternalTensor a` has the same linear map as `a`. -/
@[simp]
theorem toDiagonalExternalTensor_toLinearMap (a : 𝟙_ _ ⟶ V ⊗ W) :
    (toDiagonalExternalTensor a).hom.hom.toLinearMap = a.hom.hom.toLinearMap := by
  refine LinearMap.ext fun r ↦ ?_
  simp only [toDiagonalExternalTensor_def, ObjectProperty.FullSubcategory.comp_hom,
    ComoduleCat.toLinearMap_comp, LinearMap.comp_apply]
  simp only [diagonalExternalTensorIso_inv_toLinearMap, repPullbackProjective_δ_hom,
    repPullback_δ_toLinearMap, repPullbackProjective_map_hom, repPullback_map_toLinearMap,
    repPullbackProjective_ε_hom, repPullback_ε_toLinearMap]
  -- `LinearMap.id_apply`: the restriction keeps the modules, by definition, so the other maps are
  -- identities.
  rfl

/-- The map `ofDiagonalExternalTensor b` has the same linear map as `b`. -/
@[simp]
theorem ofDiagonalExternalTensor_toLinearMap (b : V ⊗ W ⟶ 𝟙_ _) :
    (ofDiagonalExternalTensor b).hom.hom.toLinearMap = b.hom.hom.toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [ofDiagonalExternalTensor_def, ObjectProperty.FullSubcategory.comp_hom,
    ComoduleCat.toLinearMap_comp, LinearMap.comp_apply]
  simp only [diagonalExternalTensorIso_hom_toLinearMap, repPullbackProjective_μ_hom,
    repPullback_μ_toLinearMap, repPullbackProjective_map_hom, repPullback_map_toLinearMap,
    repPullbackProjective_η_hom, repPullback_η_toLinearMap]
  -- `LinearMap.id_apply`: the restriction keeps the modules, by definition, so the other maps are
  -- identities.
  rfl

/-- The map `toDiagonalExternalTensor a` is natural: maps `f` and `g` of representations of `G^I`
can be composed with `a` first. -/
@[reassoc]
theorem toDiagonalExternalTensor_comp_map {V V' W W' : PowerRep R H I} (a : 𝟙_ _ ⟶ V ⊗ W)
    (f : V ⟶ V') (g : W ⟶ W') :
    toDiagonalExternalTensor a ≫ (diagonal R H (I ⊕ I)).map (externalTensorMap f g) =
      toDiagonalExternalTensor (a ≫ (f ⊗ₘ g)) := by
  simp only [toDiagonalExternalTensor_def, Category.assoc, Functor.map_comp,
    ← diagonalExternalTensorIso_inv_naturality, δ_natural_assoc]

/-- The map `ofDiagonalExternalTensor b` is natural: maps `f` and `g` of representations of `G^I`
can be composed with `b` first. -/
@[reassoc]
theorem map_comp_ofDiagonalExternalTensor {V V' W W' : PowerRep R H I} (f : V ⟶ V') (g : W ⟶ W')
    (b : V' ⊗ W' ⟶ 𝟙_ _) :
    (diagonal R H (I ⊕ I)).map (externalTensorMap f g) ≫ ofDiagonalExternalTensor b =
      ofDiagonalExternalTensor ((f ⊗ₘ g) ≫ b) := by
  simp only [ofDiagonalExternalTensor_def, diagonalExternalTensorIso_hom_naturality_assoc,
    μ_natural_assoc, Functor.map_comp, Category.assoc]

/-- The composite of the two maps on the diagonal is the restriction of `a ≫ b`. -/
@[reassoc]
theorem toDiagonalExternalTensor_comp_ofDiagonalExternalTensor (a : 𝟙_ _ ⟶ V ⊗ W)
    (b : V ⊗ W ⟶ 𝟙_ _) :
    toDiagonalExternalTensor a ≫ ofDiagonalExternalTensor b =
      ε (diagonal R H I) ≫ (diagonal R H I).map (a ≫ b) ≫ η (diagonal R H I) := by
  simp [toDiagonalExternalTensor_def, ofDiagonalExternalTensor_def]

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
    rw [Subsingleton.elim (γ ∘ f) 1, map_one, End.one_asHom, Category.comp_id] at h
    rw [← cancel_mono (D.functor.map ((PowerRep.diagonalComp R H f).hom.app
      (𝟙_ (PowerRep R H Empty)))), Category.id_comp]
    exact h
  have h₂ := D.ρ_naturality I γ (ε (repPullbackProjective R H f))
  rw [h₁, Category.comp_id] at h₂
  rw [← cancel_mono (D.functor.map ((PowerRep.diagonal R H I).map
    (ε (repPullbackProjective R H f)))), Category.id_comp]
  exact h₂

/-- The functor from the representations of `G^I` to the actions of `I → Γ`: the restriction to the
diagonal, followed by the functor of `D`, with the actions of `D`. -/
-- Exposed: the statements below need its values to unfold to values of `D.functor`.
@[expose] noncomputable def powerFunctor : PowerRep R H I ⥤ Action E (I → Γ) :=
  (PowerRep.diagonal R H I ⋙ D.functor).toAction (D.ρ I) fun γ _ _ a ↦ D.ρ_naturality I γ a

/-- The unit map of the composite functor is invariant. -/
private theorem ε_comp_ρ (γ : I → Γ) :
    ε (PowerRep.diagonal R H I ⋙ D.functor) ≫ (D.ρ I (𝟙_ _) γ).asHom =
      ε (PowerRep.diagonal R H I ⋙ D.functor) := by
  rw [D.ρ_tensorUnit I γ]
  -- `Functor.comp_obj` identifies the object of the identity.
  exact Category.comp_id _

/-- The functor `powerFunctor` is monoidal, with the structure maps of the composite functor. -/
-- `by exact`: the private lemma `ε_comp_ρ` may not occur in the type-checked body of an instance.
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
  -- `powerFunctor` unfolds to `Functor.toAction`, with the structure of `toActionMonoidal`.
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_ε_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I)

/-- The tensor maps of `powerFunctor` are the tensor maps of the composite functor. -/
@[simp]
theorem powerFunctor_μ_hom (V W : PowerRep R H I) :
    (μ (D.powerFunctor I) V W).hom = μ (PowerRep.diagonal R H I ⋙ D.functor) V W :=
  -- `powerFunctor` unfolds to `Functor.toAction`, with the structure of `toActionMonoidal`.
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_μ_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I) V W

/-- The inverse unit map of `powerFunctor` is the inverse unit map of the composite functor. -/
@[simp]
theorem powerFunctor_η_hom :
    (η (D.powerFunctor I)).hom = η (PowerRep.diagonal R H I ⋙ D.functor) :=
  -- `powerFunctor` unfolds to `Functor.toAction`, with the structure of `toActionMonoidal`.
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_η_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I)

/-- The inverse tensor maps of `powerFunctor` are the inverse tensor maps of the composite
functor. -/
@[simp]
theorem powerFunctor_δ_hom (V W : PowerRep R H I) :
    (δ (D.powerFunctor I) V W).hom = δ (PowerRep.diagonal R H I ⋙ D.functor) V W :=
  -- `powerFunctor` unfolds to `Functor.toAction`, with the structure of `toActionMonoidal`.
  (PowerRep.diagonal R H I ⋙ D.functor).toActionMonoidal_δ_hom (D.ρ I)
    (fun γ _ _ a ↦ D.ρ_naturality I γ a) (D.ε_comp_ρ I) (D.ρ_tensor I) V W

variable {I}

/-- The comparison of the functors `powerFunctor` for a map `f : I → J`: the value of the functor of
`D` at `PowerRep.diagonalComp`. -/
noncomputable def powerFunctorPullbackIso (f : I → J) :
    repPullbackProjective R H f ⋙ D.powerFunctor J ≅
      D.powerFunctor I ⋙ Action.res E (funLeftMonoidHom Γ f) :=
  -- By `Functor.comp_toAction` and the definition of `Action.res`, both composites are lifts of
  -- functors into `E`.
  Functor.toActionIso (F := (repPullbackProjective R H f ⋙ PowerRep.diagonal R H J) ⋙ D.functor)
    (ρ := fun V ↦ D.ρ J ((repPullbackProjective R H f).obj V))
    (naturality := fun γ _ _ a ↦ D.ρ_naturality J γ ((repPullbackProjective R H f).map a))
    (PowerRep.diagonal R H I ⋙ D.functor) (fun V ↦ (D.ρ I V).comp (funLeftMonoidHom Γ f))
    (fun γ _ _ a ↦ D.ρ_naturality I (funLeftMonoidHom Γ f γ) a)
    (Functor.isoWhiskerRight (PowerRep.diagonalComp R H f) D.functor) fun γ V ↦ by
      have h := D.ρ_pullback f γ V
      rw [← funLeftMonoidHom_apply Γ f γ] at h
      -- `Functor.whiskerRight_app` and `MonoidHom.comp_apply` identify `h` with the goal.
      exact h

/-- The underlying morphism of `powerFunctorPullbackIso`. -/
@[simp]
theorem powerFunctorPullbackIso_hom_app_hom (f : I → J) (V : PowerRep R H I) :
    ((D.powerFunctorPullbackIso f).hom.app V).hom =
      D.functor.map ((PowerRep.diagonalComp R H f).hom.app V) :=
  -- `Functor.whiskerRight_app` gives the component of the whiskered isomorphism.
  Functor.toActionIso_hom_app_hom _ _ _ _ _ V

/-- The underlying morphism of the inverse of `powerFunctorPullbackIso`. -/
@[simp]
theorem powerFunctorPullbackIso_inv_app_hom (f : I → J) (V : PowerRep R H I) :
    ((D.powerFunctorPullbackIso f).inv.app V).hom =
      D.functor.map ((PowerRep.diagonalComp R H f).inv.app V) :=
  -- `Functor.whiskerRight_app` gives the component of the whiskered isomorphism.
  Functor.toActionIso_inv_app_hom _ _ _ _ _ V

/-- The comparison `powerFunctorPullbackIso` is monoidal. -/
instance isMonoidal_powerFunctorPullbackIso_hom (f : I → J) :
    NatTrans.IsMonoidal (D.powerFunctorPullbackIso f).hom where
  unit := by
    have h₁ : (ε (repPullbackProjective R H f ⋙ D.powerFunctor J)).hom =
        ε (PowerRep.diagonal R H J ⋙ D.functor) ≫
          D.functor.map ((PowerRep.diagonal R H J).map (ε (repPullbackProjective R H f))) := by
      rw [Functor.LaxMonoidal.comp_ε, Action.comp_hom, powerFunctor_ε_hom, powerFunctor_map_hom]
      -- The sides differ only in the middle object, which `powerFunctor_obj_V` identifies.
      rfl
    have h₂ := (Action.comp_res_ε_hom (funLeftMonoidHom Γ f) (D.powerFunctor I)).trans
      (D.powerFunctor_ε_hom I)
    have h : (ε (PowerRep.diagonal R H J ⋙ D.functor) ≫
          D.functor.map ((PowerRep.diagonal R H J).map (ε (repPullbackProjective R H f)))) ≫
            D.functor.map ((PowerRep.diagonalComp R H f).hom.app (𝟙_ _)) =
        ε (PowerRep.diagonal R H I ⋙ D.functor) := by
      simpa only [Functor.LaxMonoidal.comp_ε, Functor.whiskerRight_app, Functor.map_comp,
        Functor.comp_map, Functor.comp_obj, Category.assoc] using NatTrans.IsMonoidal.unit
          (τ := Functor.whiskerRight (PowerRep.diagonalComp R H f).hom D.functor)
    ext
    rw [Action.comp_hom, powerFunctorPullbackIso_hom_app_hom, h₁, h₂]
    -- `powerFunctor_obj_V` identifies the middle object of the composite.
    exact h
  tensor V W := by
    have h₁ : (μ (repPullbackProjective R H f ⋙ D.powerFunctor J) V W).hom =
        μ (PowerRep.diagonal R H J ⋙ D.functor) _ _ ≫
          D.functor.map ((PowerRep.diagonal R H J).map (μ (repPullbackProjective R H f) V W)) := by
      rw [Functor.LaxMonoidal.comp_μ, Action.comp_hom, powerFunctor_μ_hom, powerFunctor_map_hom]
      -- The sides differ only in the middle object, which `powerFunctor_obj_V` identifies.
      rfl
    have h₂ := (Action.comp_res_μ_hom (funLeftMonoidHom Γ f) (D.powerFunctor I) V W).trans
      (D.powerFunctor_μ_hom I V W)
    have h : (μ (PowerRep.diagonal R H J ⋙ D.functor) ((repPullbackProjective R H f).obj V)
            ((repPullbackProjective R H f).obj W) ≫
          D.functor.map ((PowerRep.diagonal R H J).map (μ (repPullbackProjective R H f) V W))) ≫
            D.functor.map ((PowerRep.diagonalComp R H f).hom.app (V ⊗ W)) =
        (D.functor.map ((PowerRep.diagonalComp R H f).hom.app V) ⊗ₘ
            D.functor.map ((PowerRep.diagonalComp R H f).hom.app W)) ≫
          μ (PowerRep.diagonal R H I ⋙ D.functor) V W := by
      simpa only [Functor.LaxMonoidal.comp_μ, Functor.whiskerRight_app, Functor.map_comp,
        Functor.comp_map, Functor.comp_obj, Category.assoc] using NatTrans.IsMonoidal.tensor
          (τ := Functor.whiskerRight (PowerRep.diagonalComp R H f).hom D.functor) V W
    ext
    rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom, powerFunctorPullbackIso_hom_app_hom,
      powerFunctorPullbackIso_hom_app_hom, powerFunctorPullbackIso_hom_app_hom, h₁, h₂]
    -- `powerFunctor_obj_V` identifies the middle objects of the composites.
    exact h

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
  pullbackIso_id _ _ V := by
    simp only [powerFunctorPullbackIso_hom_app_hom, powerFunctor_map_hom]
    -- `powerFunctor_obj_V` identifies the source and the target.
    exact congrArg D.functor.map (PowerRep.diagonalComp_id_hom_app R H V)
  pullbackIso_comp f g V := by
    have h := congrArg D.functor.map (PowerRep.diagonalComp_comp_hom_app R H f g V)
    simp only [Functor.map_comp] at h
    simp only [powerFunctorPullbackIso_hom_app_hom, powerFunctor_map_hom]
    -- `powerFunctor_obj_V` identifies the middle objects of the composites.
    exact h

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
      (T.diagonalIso V).hom ≫ ((T.functor I).map a).hom := by
  simp only [diagonalIso_hom]
  exact T.pullbackIso_hom_naturality (fun _ : I ↦ ()) a

/-- `diagonalIso` is compatible with the comparison for a map of finite types. -/
@[reassoc]
theorem map_diagonalComp_comp_diagonalIso_hom (f : I → J) (V : PowerRep R H I) :
    ((T.functor Unit).map ((PowerRep.diagonalComp R H f).hom.app V)).hom ≫
        (T.diagonalIso V).hom =
      (T.diagonalIso ((repPullbackProjective R H f).obj V)).hom ≫
        ((T.pullbackIso f).hom.app V).hom := by
  simp only [diagonalIso_hom, PowerRep.diagonalComp_def]
  exact T.pullbackIso_comp f (fun _ : J ↦ ()) V

/-- `diagonalIso` is compatible with the unit maps. -/
theorem ε_comp_diagonalIso_hom :
    (ε (PowerRep.diagonal R H I ⋙ T.functor Unit)).hom ≫ (T.diagonalIso (𝟙_ _)).hom =
      (ε (T.functor I)).hom := by
  have h := congrArg Action.Hom.hom
    (NatTrans.IsMonoidal.unit (τ := (T.pullbackIso fun _ : I ↦ ()).hom))
  rw [Action.comp_hom, Action.comp_res_ε_hom] at h
  rw [diagonalIso_hom]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h` with those of the goal.
  exact h

/-- `diagonalIso` is compatible with the tensor maps. -/
theorem μ_comp_diagonalIso_hom (V W : PowerRep R H I) :
    (μ (PowerRep.diagonal R H I ⋙ T.functor Unit) V W).hom ≫ (T.diagonalIso (V ⊗ W)).hom =
      ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) ≫ (μ (T.functor I) V W).hom := by
  have h := congrArg Action.Hom.hom
    (NatTrans.IsMonoidal.tensor (τ := (T.pullbackIso fun _ : I ↦ ()).hom) V W)
  rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom, Action.comp_res_μ_hom] at h
  simp only [diagonalIso_hom]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h` with those of the goal.
  exact h

/-- `diagonalIso` is compatible with the inverse unit maps. -/
theorem diagonalIso_hom_comp_η :
    (T.diagonalIso (𝟙_ (PowerRep R H I))).hom ≫ (η (T.functor I)).hom =
      (η (PowerRep.diagonal R H I ⋙ T.functor Unit)).hom := by
  have h := congrArg Action.Hom.hom
    (NatTrans.IsMonoidal.app_comp_η (T.pullbackIso fun _ : I ↦ ()).hom)
  rw [Action.comp_hom, Action.comp_res_η_hom] at h
  rw [diagonalIso_hom]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h` with those of the goal.
  exact h

/-- `diagonalIso` is compatible with the inverse tensor maps. -/
@[reassoc]
theorem diagonalIso_hom_comp_δ (V W : PowerRep R H I) :
    (T.diagonalIso (V ⊗ W)).hom ≫ (δ (T.functor I) V W).hom =
      (δ (PowerRep.diagonal R H I ⋙ T.functor Unit) V W).hom ≫
        ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) := by
  have h := congrArg Action.Hom.hom (NatTrans.IsMonoidal.δ_comp_tensorHom_app
    (T.pullbackIso fun _ : I ↦ ()).hom V W)
  rw [Action.comp_hom, Action.comp_hom, Action.comp_res_δ_hom, Action.tensorHom_hom] at h
  simp only [diagonalIso_hom]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h` with those of the goal.
  exact h.symm

/-- The value of the functor for one point at `PowerRep.diagonalExternalTensorIso` is compatible
with `externalTensorIso`: the restriction to the diagonal of the external tensor product has the
tensor product of the values at `V` and `W` as its value. -/
@[reassoc]
theorem map_diagonalExternalTensorIso_hom_comp_δ (V : PowerRep R H I) (W : PowerRep R H J) :
    ((T.functor Unit).map (PowerRep.diagonalExternalTensorIso V W).hom).hom ≫
        (δ (T.functor Unit) _ _).hom ≫ ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) =
      (T.diagonalIso (PowerRep.externalTensor V W)).hom ≫ (T.externalTensorIso V W).hom.hom := by
  have h1 := congrArg Action.Hom.hom (δ_natural (T.functor Unit)
    ((PowerRep.diagonalComp R H (Sum.inl : I → I ⊕ J)).hom.app V)
    ((PowerRep.diagonalComp R H (Sum.inr : J → I ⊕ J)).hom.app W))
  have h2 := T.diagonalIso_hom_comp_δ ((repPullbackProjective R H (Sum.inl : I → I ⊕ J)).obj V)
    ((repPullbackProjective R H (Sum.inr : J → I ⊕ J)).obj W)
  have h3 :
      (((T.functor Unit).map ((PowerRep.diagonalComp R H (Sum.inl : I → I ⊕ J)).hom.app V)).hom ⊗ₘ
        ((T.functor Unit).map ((PowerRep.diagonalComp R H (Sum.inr : J → I ⊕ J)).hom.app W)).hom) ≫
          ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) =
        ((T.diagonalIso ((repPullbackProjective R H Sum.inl).obj V)).hom ⊗ₘ
          (T.diagonalIso ((repPullbackProjective R H Sum.inr).obj W)).hom) ≫
            (((T.pullbackIso Sum.inl).hom.app V).hom ⊗ₘ
              ((T.pullbackIso Sum.inr).hom.app W).hom) := by
    rw [tensorHom_comp_tensorHom, T.map_diagonalComp_comp_diagonalIso_hom,
      T.map_diagonalComp_comp_diagonalIso_hom]
    -- `rw` does not apply: the targets of the comparisons are written with `Action.res`, and
    -- `Action.res_obj_V` identifies them with the objects of `h3`.
    exact (tensorHom_comp_tensorHom _ _ _ _).symm
  rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom] at h1
  rw [Functor.OplaxMonoidal.comp_δ, Action.comp_hom, Category.assoc] at h2
  rw [externalTensorIso_hom_hom, PowerRep.diagonalExternalTensorIso_hom, Functor.map_comp,
    Action.comp_hom, Category.assoc]
  -- Write all objects as values of the functors, without `Action.externalProduct`.
  dsimp only [Functor.comp_obj, Action.tensorObj_V, Action.externalProduct, Action.res_obj_V]
    at h1 h2 h3 ⊢
  rw [← reassoc_of% h1, h3, reassoc_of% h2]
  -- The two sides differ only in the target, which `Action.res_obj_V` identifies.
  rfl

/-- The underlying isomorphism of `externalTensorIso`, with the tensor product of the two values as
target. By `Action.externalProduct_V` this is the object of the external product, but `rw` does not
see this inside the types. -/
private noncomputable def externalTensorUnderlyingIso (V : PowerRep R H I) (W : PowerRep R H J) :
    ((T.functor (I ⊕ J)).obj (PowerRep.externalTensor V W)).V ≅
      ((T.functor I).obj V).V ⊗ ((T.functor J).obj W).V :=
  (Action.forget E _).mapIso (T.externalTensorIso V W)

/-- `map_diagonalExternalTensorIso_hom_comp_δ` for `externalTensorUnderlyingIso`. -/
private theorem diagonalIso_hom_comp_externalTensorUnderlyingIso_hom (V : PowerRep R H I)
    (W : PowerRep R H J) :
    (T.diagonalIso (PowerRep.externalTensor V W)).hom ≫ (T.externalTensorUnderlyingIso V W).hom =
      ((T.functor Unit).map (PowerRep.diagonalExternalTensorIso V W).hom).hom ≫
        (δ (T.functor Unit) _ _).hom ≫ ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) :=
  -- `Action.externalProduct_V` identifies the targets of the two sides.
  (T.map_diagonalExternalTensorIso_hom_comp_δ V W).symm

/-- The value of the functor of one leg at `toDiagonalExternalTensor a` is the image of `a`
under the functor for `I`, up to the comparisons with the value at `V ⊠ W`. -/
@[reassoc]
theorem map_toDiagonalExternalTensor_comp_diagonalIso_hom {V W : PowerRep R H I}
    (a : 𝟙_ _ ⟶ V ⊗ W) :
    (ε (T.functor Unit) ≫ (T.functor Unit).map (PowerRep.toDiagonalExternalTensor a)).hom ≫
        (T.diagonalIso (PowerRep.externalTensor V W)).hom =
      (ε (T.functor I) ≫ (T.functor I).map a ≫ δ (T.functor I) V W).hom ≫
        (T.externalTensorIso V W).inv.hom := by
  have h1 := congrArg Action.Hom.hom
    (NatTrans.ε_map_comp_δ_comp_tensorHom_app (T.pullbackIso fun _ : I ↦ ()).hom a)
  simp only [Action.comp_hom, Action.comp_res_ε_hom, Action.comp_res_δ_hom,
    Action.tensorHom_hom] at h1
  simp only [Functor.LaxMonoidal.comp_ε, Functor.OplaxMonoidal.comp_δ, Functor.comp_map,
    Action.comp_hom, Action.res_map_hom, Category.assoc, ← diagonalIso_hom] at h1
  have h2 := Action.inv_hom_hom
    ((T.functor Unit).mapIso (PowerRep.diagonalExternalTensorIso V W))
  rw [Functor.mapIso_inv, Functor.mapIso_hom] at h2
  -- The last map is `(T.externalTensorUnderlyingIso V W).inv`, by definition.
  refine (T.externalTensorUnderlyingIso V W).eq_comp_inv.mpr ?_
  rw [Category.assoc, diagonalIso_hom_comp_externalTensorUnderlyingIso_hom,
    PowerRep.toDiagonalExternalTensor_def]
  simp only [Functor.map_comp, Action.comp_hom, Category.assoc, reassoc_of% h2]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h1` with those of the goal.
  exact h1

/-- The value of the functor of one leg at `ofDiagonalExternalTensor b` is the image of `b`
under the functor for `I`, up to the comparisons with the value at `V ⊠ W`. -/
theorem diagonalIso_inv_comp_map_ofDiagonalExternalTensor {V W : PowerRep R H I}
    (b : V ⊗ W ⟶ 𝟙_ _) :
    (T.diagonalIso (PowerRep.externalTensor V W)).inv ≫
      ((T.functor Unit).map (PowerRep.ofDiagonalExternalTensor b) ≫ η (T.functor Unit)).hom =
      (T.externalTensorIso V W).hom.hom ≫
        (μ (T.functor I) V W ≫ (T.functor I).map b ≫ η (T.functor I)).hom := by
  have h1 := congrArg Action.Hom.hom
    (NatTrans.tensorHom_app_comp_μ_map_comp_η (T.pullbackIso fun _ : I ↦ ()).hom b)
  simp only [Action.comp_hom, Action.comp_res_μ_hom, Action.comp_res_η_hom,
    Action.tensorHom_hom] at h1
  simp only [Functor.LaxMonoidal.comp_μ, Functor.OplaxMonoidal.comp_η, Functor.comp_map,
    Action.comp_hom, Action.res_map_hom, Category.assoc, ← diagonalIso_hom] at h1
  have h2 := Action.inv_hom_hom (Functor.Monoidal.μIso (T.functor Unit)
    ((PowerRep.diagonal R H I).obj V) ((PowerRep.diagonal R H I).obj W))
  rw [Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_hom] at h2
  rw [Iso.inv_comp_eq, PowerRep.ofDiagonalExternalTensor_def]
  -- The second map on the right is `(T.externalTensorUnderlyingIso V W).hom`, by definition.
  refine Eq.trans ?_ (Category.assoc _ (T.externalTensorUnderlyingIso V W).hom _)
  rw [diagonalIso_hom_comp_externalTensorUnderlyingIso_hom]
  simp only [Functor.map_comp, Action.comp_hom, Category.assoc]
  -- `Functor.comp_obj` and `Action.res_obj_V` identify the objects of `h1` with those of the goal.
  refine Eq.trans ?_ (congrArg (_ ≫ _ ≫ ·) h1.symm)
  rw [reassoc_of% h2]

/-- `diagonalIso` takes the action of `γ : Γ` on the one leg to the action of the constant tuple. -/
@[reassoc]
theorem ρ_const_comp_diagonalIso_hom (V : PowerRep R H I) (γ : Γ) :
    (((T.functor Unit).obj ((PowerRep.diagonal R H I).obj V)).ρ fun _ ↦ γ).asHom ≫
        (T.diagonalIso V).hom =
      (T.diagonalIso V).hom ≫ (((T.functor I).obj V).ρ fun _ ↦ γ).asHom := by
  rw [diagonalIso_hom]
  exact T.ρ_comp_pullbackIso_hom (fun _ : I ↦ ()) V fun _ ↦ γ

/-- The inverse of `diagonalIso` takes the action of a constant tuple to the action on the one
leg. -/
@[reassoc]
theorem ρ_const_comp_diagonalIso_inv (V : PowerRep R H I) (γ : Γ) :
    (((T.functor I).obj V).ρ fun _ ↦ γ).asHom ≫ (T.diagonalIso V).inv =
      (T.diagonalIso V).inv ≫
        (((T.functor Unit).obj ((PowerRep.diagonal R H I).obj V)).ρ fun _ ↦ γ).asHom := by
  rw [diagonalIso_inv]
  exact T.ρ_comp_pullbackIso_inv (fun _ : I ↦ ()) V fun _ ↦ γ

/-- The action of `I → Γ` on the value of the functor for one point at the restriction of `V` to the
diagonal: the action on the value of the functor for `I` at `V`, transported along `diagonalIso`. -/
noncomputable def diagonalρ (V : PowerRep R H I) :
    (I → Γ) →* End ((T.functor Unit).obj ((PowerRep.diagonal R H I).obj V)).V :=
  (T.diagonalIso V).symm.conj.toMonoidHom.comp ((T.functor I).obj V).ρ

/-- The transported action is the conjugate of the action on the value of the functor for `I`. -/
theorem diagonalρ_apply_asHom (V : PowerRep R H I) (γ : I → Γ) :
    (T.diagonalρ V γ).asHom =
      (T.diagonalIso V).hom ≫ (((T.functor I).obj V).ρ γ).asHom ≫ (T.diagonalIso V).inv :=
  -- `diagonalρ` unfolds; `MonoidHom.comp_apply` gives its value at `γ`.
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
-- The three laws are applications of `cube_lemma_of_mono`. The goals are stated for the composite
-- `T.functor Unit ⋙ Action.forget E _`; `Functor.comp_obj`, `Functor.comp_map`, `Action.forget_obj`
-- and `Action.forget_map` identify them with the statements about `T.functor Unit`.
@[expose] noncomputable def toDiagonalRepAction : DiagonalRepAction R H Γ E where
  functor := T.functor Unit ⋙ Action.forget E (Unit → Γ)
  ρ _ _ V := T.diagonalρ V
  ρ_naturality I _ γ V W a :=
    cube_lemma_of_mono (h0xx := T.diagonalρ_comp_diagonalIso_hom V γ)
      (h1xx := T.diagonalρ_comp_diagonalIso_hom W γ) (hx0x := T.diagonalIso_hom_naturality a)
      (hx1x := T.diagonalIso_hom_naturality a) (hxx1 := ((T.functor I).map a).comm γ)
  ρ_tensor I _ γ V W := by
    have hr : ((T.diagonalρ V γ).asHom ⊗ₘ (T.diagonalρ W γ).asHom) ≫
          ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) =
        ((T.diagonalIso V).hom ⊗ₘ (T.diagonalIso W).hom) ≫
          ((((T.functor I).obj V).ρ γ).asHom ⊗ₘ (((T.functor I).obj W).ρ γ).asHom) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, diagonalρ_comp_diagonalIso_hom,
        diagonalρ_comp_diagonalIso_hom]
    have ht := T.μ_comp_diagonalIso_hom V W
    rw [← Action.comp_comp_forget_μ] at ht
    exact cube_lemma_of_mono (h0xx := hr) (h1xx := T.diagonalρ_comp_diagonalIso_hom (V ⊗ W) γ)
      (hx0x := ht) (hx1x := ht) (hxx1 := (μ (T.functor I) V W).comm γ)
  ρ_pullback f γ V :=
    cube_lemma_of_mono (h0xx := T.diagonalρ_comp_diagonalIso_hom _ γ)
      (h1xx := T.diagonalρ_comp_diagonalIso_hom V (γ ∘ f))
      (hx0x := T.map_diagonalComp_comp_diagonalIso_hom f V)
      (hx1x := T.map_diagonalComp_comp_diagonalIso_hom f V)
      (hxx1 := T.ρ_comp_pullbackIso_hom f V γ)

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
noncomputable def powerFunctorToDiagonalRepActionIso :
    T.toDiagonalRepAction.toPowerRepAction.functor I ≅ T.functor I :=
  -- By `toPowerRepAction_functor` and `Functor.toAction_comp_forget_self`, both functors are lifts
  -- of functors into `E`.
  Functor.toActionIso (F := PowerRep.diagonal R H I ⋙ T.toDiagonalRepAction.functor)
    (ρ := T.toDiagonalRepAction.ρ I)
    (naturality := fun γ _ _ a ↦ T.toDiagonalRepAction.ρ_naturality I γ a)
    (T.functor I ⋙ Action.forget E (I → Γ)) (fun V ↦ ((T.functor I).obj V).ρ)
    (Functor.action_ρ_naturality (T.functor I))
    (Functor.isoWhiskerRight (T.pullbackIso fun _ : I ↦ ()) (Action.forget E (Unit → Γ)))
    -- `toDiagonalRepAction_ρ` and `diagonalIso_hom` identify the action and the component.
    fun γ V ↦ T.diagonalρ_comp_diagonalIso_hom V γ

/-- The underlying morphism of `powerFunctorToDiagonalRepActionIso` is `diagonalIso`. -/
@[simp]
theorem powerFunctorToDiagonalRepActionIso_hom_app_hom (V : PowerRep R H I) :
    ((T.powerFunctorToDiagonalRepActionIso I).hom.app V).hom = (T.diagonalIso V).hom :=
  -- `Functor.whiskerRight_app` and `diagonalIso_hom` identify the two components.
  Functor.toActionIso_hom_app_hom _ _ _ _ _ V

/-- The underlying morphism of the inverse of `powerFunctorToDiagonalRepActionIso` is the inverse of
`diagonalIso`. -/
@[simp]
theorem powerFunctorToDiagonalRepActionIso_inv_app_hom (V : PowerRep R H I) :
    ((T.powerFunctorToDiagonalRepActionIso I).inv.app V).hom = (T.diagonalIso V).inv :=
  -- `Functor.whiskerRight_app` and `diagonalIso_inv` identify the two components.
  Functor.toActionIso_inv_app_hom _ _ _ _ _ V

/-- The isomorphism `powerFunctorToDiagonalRepActionIso` is monoidal. -/
instance isMonoidal_powerFunctorToDiagonalRepActionIso_hom :
    NatTrans.IsMonoidal (T.powerFunctorToDiagonalRepActionIso I).hom where
  unit := by
    have h : (ε (T.toDiagonalRepAction.toPowerRepAction.functor I)).hom =
        (ε (PowerRep.diagonal R H I ⋙ T.functor Unit)).hom :=
      -- `toPowerRepAction_functor` identifies the left side with the unit map of `powerFunctor`,
      -- and `toDiagonalRepAction_functor` identifies the functor in its value. They cannot be
      -- rewritten, because these functors occur in the types of the monoidal instances.
      (T.toDiagonalRepAction.powerFunctor_ε_hom I).trans (Action.comp_comp_forget_ε _ _)
    ext
    rw [Action.comp_hom, powerFunctorToDiagonalRepActionIso_hom_app_hom, h]
    -- `toPowerRepAction_functor` and `powerFunctor_obj_V` identify the middle object.
    exact T.ε_comp_diagonalIso_hom
  tensor V W := by
    have h : (μ (T.toDiagonalRepAction.toPowerRepAction.functor I) V W).hom =
        (μ (PowerRep.diagonal R H I ⋙ T.functor Unit) V W).hom :=
      -- `toPowerRepAction_functor` identifies the left side with the tensor map of `powerFunctor`,
      -- and `toDiagonalRepAction_functor` identifies the functor in its value. They cannot be
      -- rewritten, because these functors occur in the types of the monoidal instances.
      (T.toDiagonalRepAction.powerFunctor_μ_hom I V W).trans (Action.comp_comp_forget_μ _ _ V W)
    ext
    rw [Action.comp_hom, Action.comp_hom, Action.tensorHom_hom, h]
    simp only [powerFunctorToDiagonalRepActionIso_hom_app_hom]
    -- `toPowerRepAction_functor` and `powerFunctor_obj_V` identify the middle objects.
    exact T.μ_comp_diagonalIso_hom V W

/-- The isomorphisms `powerFunctorToDiagonalRepActionIso` respect the comparisons for the maps of
finite types, as an equation between underlying morphisms in `E`. -/
theorem pullbackIso_hom_comp_powerFunctorToDiagonalRepActionIso_hom (f : I → J)
    (V : PowerRep R H I) :
    ((T.toDiagonalRepAction.toPowerRepAction.pullbackIso f).hom.app V).hom ≫
        ((T.powerFunctorToDiagonalRepActionIso I).hom.app V).hom =
      ((T.powerFunctorToDiagonalRepActionIso J).hom.app ((repPullbackProjective R H f).obj V)).hom ≫
        ((T.pullbackIso f).hom.app V).hom := by
  have h := T.toDiagonalRepAction.powerFunctorPullbackIso_hom_app_hom f V
  simp only [powerFunctorToDiagonalRepActionIso_hom_app_hom]
  -- By `toPowerRepAction_pullbackIso`, the first morphism is the left side of `h`. It is not
  -- rewritten, because its type contains the functors of `toPowerRepAction`.
  exact (congrArg (· ≫ (T.diagonalIso V).hom) h).trans
    (T.map_diagonalComp_comp_diagonalIso_hom f V)

end PowerRepAction

namespace DiagonalRepAction

variable (D : DiagonalRepAction R H Γ E) {I : Type} [Finite I]

/-- The functor for one point of the coherent action that `D` defines is the functor of `D`. -/
noncomputable def functorToPowerRepActionIso :
    D.toPowerRepAction.toDiagonalRepAction.functor ≅ D.functor :=
  -- By `toDiagonalRepAction_functor` and `Functor.toAction_comp_forget`, the first functor is
  -- `PowerRep.diagonal R H Unit ⋙ D.functor`.
  Functor.isoWhiskerRight (PowerRep.diagonalUnit R H) D.functor ≪≫ D.functor.leftUnitor

/-- The components of `functorToPowerRepActionIso` are the values of the functor of `D` at
`PowerRep.diagonalUnit`. -/
@[simp]
theorem functorToPowerRepActionIso_hom_app (V : PowerRep R H Unit) :
    D.functorToPowerRepActionIso.hom.app V =
      D.functor.map ((PowerRep.diagonalUnit R H).hom.app V) := by
  have h : (Functor.isoWhiskerRight (PowerRep.diagonalUnit R H) D.functor ≪≫
      D.functor.leftUnitor).hom.app V = D.functor.map ((PowerRep.diagonalUnit R H).hom.app V) := by
    simp
  -- The definition of `functorToPowerRepActionIso` unfolds. `simp` cannot do this step, because the
  -- type of the isomorphism contains `toDiagonalRepAction`.
  exact h

/-- The components of the inverse of `functorToPowerRepActionIso` are the values of the functor of
`D` at the inverse of `PowerRep.diagonalUnit`. -/
@[simp]
theorem functorToPowerRepActionIso_inv_app (V : PowerRep R H Unit) :
    D.functorToPowerRepActionIso.inv.app V =
      D.functor.map ((PowerRep.diagonalUnit R H).inv.app V) := by
  have h : (Functor.isoWhiskerRight (PowerRep.diagonalUnit R H) D.functor ≪≫
      D.functor.leftUnitor).inv.app V = D.functor.map ((PowerRep.diagonalUnit R H).inv.app V) := by
    simp
  -- The definition of `functorToPowerRepActionIso` unfolds. `simp` cannot do this step, because the
  -- type of the isomorphism contains `toDiagonalRepAction`.
  exact h

/-- The isomorphism `functorToPowerRepActionIso` is monoidal. -/
instance isMonoidal_functorToPowerRepActionIso_hom :
    NatTrans.IsMonoidal D.functorToPowerRepActionIso.hom where
  -- The final `exact` in both parts unfolds `functorToPowerRepActionIso` to the composite in `h`.
  unit := by
    have hε : ε D.toPowerRepAction.toDiagonalRepAction.functor =
        ε (PowerRep.diagonal R H Unit ⋙ D.functor) :=
      -- `toDiagonalRepAction_functor` and `toPowerRepAction_functor` identify the functor on the
      -- left side with `D.powerFunctor Unit ⋙ Action.forget E _`. They cannot be rewritten, because
      -- the functor occurs in the type of its monoidal instance.
      (Action.comp_forget_ε (D.powerFunctor Unit)).trans (D.powerFunctor_ε_hom Unit)
    have h := NatTrans.IsMonoidal.unit
      (τ := Functor.whiskerRight (PowerRep.diagonalUnit R H).hom D.functor ≫
        D.functor.leftUnitor.hom)
    rw [hε]
    exact h
  tensor V W := by
    have hμ : μ D.toPowerRepAction.toDiagonalRepAction.functor V W =
        μ (PowerRep.diagonal R H Unit ⋙ D.functor) V W :=
      -- `toDiagonalRepAction_functor` and `toPowerRepAction_functor` identify the functor on the
      -- left side with `D.powerFunctor Unit ⋙ Action.forget E _`. They cannot be rewritten, because
      -- the functor occurs in the type of its monoidal instance.
      (Action.comp_forget_μ (D.powerFunctor Unit) V W).trans (D.powerFunctor_μ_hom Unit V W)
    have h := NatTrans.IsMonoidal.tensor
      (τ := Functor.whiskerRight (PowerRep.diagonalUnit R H).hom D.functor ≫
        D.functor.leftUnitor.hom) V W
    rw [hμ]
    exact h

/-- The isomorphism `functorToPowerRepActionIso` respects the actions of the powers of `Γ`. -/
theorem ρ_comp_functorToPowerRepActionIso_hom (V : PowerRep R H I) (γ : I → Γ) :
    (D.toPowerRepAction.toDiagonalRepAction.ρ I V γ).asHom ≫
        D.functorToPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) =
      D.functorToPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) ≫
        (D.ρ I V γ).asHom := by
  have h := D.powerFunctorPullbackIso_hom_app_hom (fun _ : I ↦ ()) V
  rw [PowerRep.diagonalComp_unit_hom_app, ← functorToPowerRepActionIso_hom_app] at h
  -- By `toPowerRepAction_pullbackIso`, the left side of `h` is the underlying morphism of the
  -- comparison of `D.toPowerRepAction`. It is not rewritten, because its type contains the functors
  -- of `toPowerRepAction`.
  have h' : (D.toPowerRepAction.diagonalIso V).hom =
      D.functorToPowerRepActionIso.hom.app ((PowerRep.diagonal R H I).obj V) :=
    (D.toPowerRepAction.diagonalIso_hom V).trans h
  rw [PowerRepAction.toDiagonalRepAction_ρ, ← h']
  -- `toPowerRepAction_functor` and `powerFunctor_obj_ρ` identify the action on the right side.
  exact D.toPowerRepAction.diagonalρ_comp_diagonalIso_hom V γ

end DiagonalRepAction

end TauCeti
