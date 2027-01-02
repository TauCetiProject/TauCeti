/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Surjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
import TauCeti.AlgebraicGeometry.Stack.OfSheaf.SchemeMap

/-!
# Algebraic stacks

A stack in groupoids `X` over schemes is *algebraic* if its diagonal is representable by algebraic
spaces and it has a *smooth atlas*: a scheme `U` with a smooth surjective morphism `U ⟶ X`
(Stacks, Definition 94.12.1 (026O)).

Smooth and surjective are properties of morphisms representable by algebraic spaces
(`RepresentableProperty`). For a scheme `T` over `X`, the base change `T ×_X U ⟶ T` is a morphism
from an algebraic space `F` to `T`; it is smooth if it is smooth on étale charts
(`Spaces.EtaleLocal @Smooth`), and surjective if it is surjective on points
(`Spaces.SurjectiveOnPoints`). In terms of an étale atlas `W ⟶ F`, both together say that the
morphism of schemes `W ⟶ T` is smooth and surjective (`smoothAtlas_iff_forall_exists`,
`SmoothAtlas.smooth_and_surjective`).

Schemes and algebraic spaces are algebraic stacks. For a morphism from a scheme to an algebraic
space, being a smooth atlas means being smooth and surjective as a morphism of algebraic spaces, so
étale atlases of algebraic spaces are smooth atlases of their stacks.

No separation or quasi-compactness condition is imposed on the diagonal.

## Main declarations

* `TauCeti.AlgebraicGeometry.SmoothAtlas`: smooth surjective morphisms from a scheme to a
  pseudofunctor on schemes.
* `TauCeti.AlgebraicGeometry.smoothAtlas_iff_representableProperty`: smooth atlases as the morphisms
  with one representable property.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.comp_of_isEquivalence`: composites of smooth atlases with
  fibrewise equivalences.
* `TauCeti.AlgebraicGeometry.smoothAtlas_iff_forall_exists`: the description by smooth surjective
  morphisms of schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.smoothAtlas_ofSheafMap_iff`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.smoothAtlas_ofSheafMap_yoneda_map_iff`: the smooth
  atlases of an algebraic space and of a scheme;
  `TauCeti.AlgebraicGeometry.StackInGroupoids.smoothAtlas_id`: the identity of a scheme.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.smooth_of_comp_eq_comp_mono`: a morphism
  `j : W ⟶ T` of schemes is smooth if `j ≫ q = i ≫ α` for a monomorphism `q : T ⟶ F`, a smooth
  morphism of schemes `i` and a morphism `α` to `F` that is representable by algebraic spaces and
  smooth.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.exists_smoothAtlas`: a pseudofunctor
  representable by an algebraic space has a smooth atlas.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack`: algebraic stacks.
* the condition on the diagonal says that the morphisms from schemes are representable by
  algebraic spaces:
  `TauCeti.AlgebraicGeometry.isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas`.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.ofSpace`,
  `TauCeti.AlgebraicGeometry.IsAlgebraicStack.ofScheme`: algebraic spaces and schemes are algebraic
  stacks.

## References

* [Stacks Project, Definition 94.12.1](https://stacks.math.columbia.edu/tag/026O)
* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

/-- A morphism `a : h_U ⟶ X` from the stack of a scheme is a *smooth atlas* if it is representable
by algebraic spaces, smooth and surjective: for every scheme `T` over `X`, the base change
`T ×_X U ⟶ T` is a smooth surjective morphism from an algebraic space to `T`. -/
structure SmoothAtlas {X : SchPseudofunctor.{u}} {U : Scheme.{u}}
    (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X) : Prop where
  /-- The base changes of a smooth atlas to schemes are smooth morphisms of algebraic spaces. -/
  smooth : RepresentableProperty (Spaces.EtaleLocal @Smooth) a
  /-- The base changes of a smooth atlas to schemes are surjective. -/
  surjective : RepresentableProperty Spaces.SurjectiveOnPoints a

section SmoothAtlas

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}
  {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}

/-- Smooth atlases are the morphisms from schemes with the representable property of being smooth
and surjective. -/
theorem smoothAtlas_iff_representableProperty :
    SmoothAtlas a ↔
      RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) a := by
  rw [representableProperty_inf_iff, Spaces.smoothSpace_def]
  exact ⟨fun h ↦ ⟨h.smooth, h.surjective⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A smooth morphism representable by algebraic spaces is locally of finite type. -/
theorem RepresentableProperty.locallyOfFiniteTypeSpace_of_smoothSpace {f : X ⟶ Y}
    (hf : RepresentableProperty Spaces.SmoothSpace f) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace f :=
  hf.of_le fun _ _ _ h ↦ h.locallyOfFinitePresentationSpace.locallyOfFiniteTypeSpace

/-- A smooth atlas is a smooth morphism representable by algebraic spaces. -/
theorem SmoothAtlas.smoothSpace (ha : SmoothAtlas a) :
    RepresentableProperty Spaces.SmoothSpace a :=
  Spaces.smoothSpace_def ▸ ha.smooth

/-- A smooth atlas is flat. -/
theorem SmoothAtlas.flatSpace (ha : SmoothAtlas a) : RepresentableProperty Spaces.FlatSpace a :=
  ha.smoothSpace.of_le fun _ _ _ h ↦ h.flatSpace

/-- A smooth atlas is locally of finite type. -/
theorem SmoothAtlas.locallyOfFiniteTypeSpace (ha : SmoothAtlas a) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace a :=
  ha.smoothSpace.locallyOfFiniteTypeSpace_of_smoothSpace

/-- The composite of a smooth atlas with a fibrewise equivalence is a smooth atlas. -/
theorem SmoothAtlas.comp_of_isEquivalence (ha : SmoothAtlas a) (ψ : X ⟶ Y)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] : SmoothAtlas (a ≫ ψ) :=
  ⟨ha.smooth.comp_of_isEquivalence ψ, ha.surjective.comp_of_isEquivalence ψ⟩

/-- **Smooth atlases on étale charts.** Let `a : U ⟶ X` be a smooth atlas, `F` an algebraic space
presenting the base change `T ×_X U` to a scheme `T`, with projection `α : F ⟶ h_T`, and `W ⟶ F` an
étale atlas. Then the morphism of schemes `W ⟶ T` is smooth and surjective. -/
theorem SmoothAtlas.smooth_and_surjective (ha : SmoothAtlas a) {T : Scheme.{u}}
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X)
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y a)
    [∀ S, (φ.app S).toFunctor.IsEquivalence] {α : F ⟶ Scheme.fppfTopology.yoneda.obj T}
    (hα : φ ≫ twoFiberProduct.fst.{u + 1, u} y a = StackInGroupoids.ofSheafMap α)
    {W : Scheme.{u}} {w : yoneda.obj W ⟶ F.obj} (hw : Spaces.EtaleAtlas w) {h : W ⟶ T}
    (hh : w ≫ α.hom = yoneda.map h) : Smooth h ∧ Surjective h := by
  refine ⟨?_, (Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq hw.ofHom_surjective hh).1
    (ha.surjective.prop y φ α hα)⟩
  exact (ha.smooth.prop y φ α hα).prop hw.etale (Spaces.EtaleAtlas.of_isIso (𝟙 _)).etale
    (by rw [hh, Category.comp_id])

/-- A morphism `a : h_U ⟶ X` is a smooth atlas exactly when, for every scheme `T` over `X`, the base
change `T ×_X U` is presented by an algebraic space `F` with an étale atlas `W ⟶ F` such that the
morphism of schemes `W ⟶ T` is smooth and surjective. By `SmoothAtlas.smooth_and_surjective`, this
then holds for every presentation and every étale atlas. -/
theorem smoothAtlas_iff_forall_exists :
    SmoothAtlas a ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X),
        ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
          (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y a)
          (α : F ⟶ Scheme.fppfTopology.yoneda.obj T) (W : Scheme.{u}) (w : yoneda.obj W ⟶ F.obj)
          (h : W ⟶ T), Spaces.IsAlgebraicSpace F.obj ∧ (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ twoFiberProduct.fst.{u + 1, u} y a = StackInGroupoids.ofSheafMap α ∧
              Spaces.EtaleAtlas w ∧ w ≫ α.hom = yoneda.map h ∧ Smooth h ∧ Surjective h := by
  refine ⟨fun ha T y ↦ ?_, fun H ↦ ⟨(representableProperty_iff_forall_exists a).2 fun T y ↦ ?_,
    (representableProperty_iff_forall_exists a).2 fun T y ↦ ?_⟩⟩
  · obtain ⟨F, φ, α, hF, hφ, hα, -⟩ := (representableProperty_iff_forall_exists a).1 ha.smooth y
    obtain ⟨W, w, hw⟩ := hF.exists_etaleAtlas
    obtain ⟨h, hh⟩ := yoneda.map_surjective (w ≫ α.hom)
    exact ⟨F, φ, α, W, w, h, hF, hφ, hα, hw, hh.symm, ha.smooth_and_surjective y φ hα hw hh.symm⟩
  · obtain ⟨F, φ, α, W, w, h, hF, hφ, hα, hw, hh, hs, -⟩ := H y
    exact ⟨F, φ, α, hF, hφ, hα, Spaces.EtaleLocal.iff_exists_square.2 ⟨W, T, w, 𝟙 _, h, hw,
      (Spaces.EtaleAtlas.of_isIso _).etale, by rw [hh, Category.comp_id], hs⟩⟩
  · obtain ⟨F, φ, α, W, w, h, hF, hφ, hα, hw, hh, -, hs⟩ := H y
    exact ⟨F, φ, α, hF, hφ, hα,
      (Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq hw.ofHom_surjective hh).2 hs⟩

end SmoothAtlas

namespace StackInGroupoids

/-- **Smooth atlases of an algebraic space.** Let `F` be an fppf sheaf with an étale atlas, for
instance an algebraic space. A morphism from a scheme to `F` induces a smooth atlas of the stack of
`F` exactly when it is smooth and surjective as a morphism of algebraic spaces. -/
theorem smoothAtlas_ofSheafMap_iff {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hF : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ F.obj), Spaces.EtaleAtlas b) {U : Scheme.{u}}
    (a : Scheme.fppfTopology.yoneda.obj U ⟶ F) :
    SmoothAtlas (X := (ofSheaf F).toSchPseudofunctor) (U := U) (ofSheafMap a) ↔
      Spaces.EtaleLocal @Smooth a.hom ∧ Spaces.SurjectiveOnPoints a.hom := by
  -- The base change of `a` to a scheme is an algebraic space as soon as it has an étale atlas.
  have hrep {T : Scheme.{u}} (t : yoneda.obj T ⟶ F.obj)
      (h : Spaces.EtaleLocal @Smooth (pullback.snd a.hom t)) :
      Spaces.IsAlgebraicSpace (pullback a.hom t) := by
    obtain ⟨W, _, w, _, _, hw, -⟩ := Spaces.EtaleLocal.iff_exists_square.1 h
    refine ⟨ObjectProperty.prop_limit (Presheaf.IsSheaf Scheme.fppfTopology (A := Type u))
      (cospan a.hom t) ?_, .pullback (.yoneda_obj U) (.yoneda_obj T) _ _, W, w, hw⟩
    rintro (_ | _ | _)
    exacts [F.property, (Scheme.fppfTopology.yoneda.obj U).property,
      (Scheme.fppfTopology.yoneda.obj T).property]
  refine .trans ?_ (and_congr (Spaces.EtaleLocal.iff_forall_pullback_snd hF)
    Spaces.SurjectiveOnPoints.iff_forall_pullback_snd).symm
  exact ⟨fun ha ↦ ⟨fun _ t ↦ ((representableProperty_ofSheafMap_iff a).1 ha.smooth t).2,
      fun _ t ↦ ((representableProperty_ofSheafMap_iff a).1 ha.surjective t).2⟩,
    fun ha ↦ ⟨(representableProperty_ofSheafMap_iff a).2 fun _ t ↦ ⟨hrep t (ha.1 t), ha.1 t⟩,
      (representableProperty_ofSheafMap_iff a).2 fun _ t ↦ ⟨hrep t (ha.1 t), ha.2 t⟩⟩⟩

/-- **Smooth atlases of a scheme.** A morphism of schemes induces a smooth atlas of the stack of its
target exactly when it is smooth and surjective. -/
@[simp]
theorem smoothAtlas_ofSheafMap_yoneda_map_iff {U V : Scheme.{u}} (f : U ⟶ V) :
    SmoothAtlas (X := (ofScheme V).toSchPseudofunctor) (U := U)
      (ofSheafMap (Scheme.fppfTopology.yoneda.map f)) ↔ Smooth f ∧ Surjective f :=
  (smoothAtlas_ofSheafMap_iff ⟨V, 𝟙 _, .of_isIso _⟩ _).trans
    (and_congr Spaces.EtaleLocal.yoneda_map_iff Spaces.SurjectiveOnPoints.yoneda_map_iff)

/-- The identity of a scheme is a smooth atlas of its stack. -/
@[simp]
theorem smoothAtlas_id (U : Scheme.{u}) : SmoothAtlas (𝟙 (ofScheme U).toSchPseudofunctor) :=
  ofSchemeMap_id U ▸ (smoothAtlas_ofSheafMap_yoneda_map_iff (𝟙 U)).2 ⟨inferInstance, inferInstance⟩

end StackInGroupoids

/-- Let `α : U ⟶ F` be a morphism from a scheme to an fppf sheaf which is representable by algebraic
spaces and smooth, and `q : T ⟶ F` a monomorphism from a scheme. If the composite of `α` with a
smooth morphism of schemes `i : W ⟶ U` factors through `j : W ⟶ T`, then `j` is smooth: `W` is the
base change of `i` to `U ×_F T`. -/
theorem RepresentableProperty.smooth_of_comp_eq_comp_mono
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U T W : Scheme.{u}}
    {α : Scheme.fppfTopology.yoneda.obj U ⟶ F}
    (hα : RepresentableProperty (Spaces.EtaleLocal @Smooth) (StackInGroupoids.ofSheafMap α))
    (i : W ⟶ U) [Smooth i] (q : yoneda.obj T ⟶ F.obj) [Mono q] (j : W ⟶ T)
    (h : yoneda.map i ≫ α.hom = yoneda.map j ≫ q) : Smooth j := by
  obtain ⟨hP, hs⟩ := (StackInGroupoids.representableProperty_ofSheafMap_iff α).1 hα q
  -- `W` is the base change of `i` along the projection `U ×_F T ⟶ U`.
  have sq : IsPullback (𝟙 (yoneda.obj W)) (pullback.lift (yoneda.map i) (yoneda.map j) h)
      (yoneda.map i) (pullback.fst α.hom q) :=
    .of_horiz_isIso_mono ⟨by simp⟩
  refine Spaces.EtaleLocal.yoneda_map_iff.1 ?_
  rw [← pullback.lift_snd (yoneda.map i) (yoneda.map j) h]
  exact .comp (.of_isPullback sq hP.exists_etaleAtlas (.yoneda_map ‹_›)) hs

/-- An étale atlas of an fppf sheaf, in particular of an algebraic space, induces a smooth atlas of
its stack. -/
theorem Spaces.EtaleAtlas.smoothAtlas {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {U : Scheme.{u}}
    {a : Scheme.fppfTopology.yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas (U := U) a.hom) :
    SmoothAtlas (X := (StackInGroupoids.ofSheaf F).toSchPseudofunctor) (U := U)
      (StackInGroupoids.ofSheafMap a) :=
  have : MorphismProperty.ContainsIdentities @Smooth.{u} := ⟨fun _ ↦ inferInstance⟩
  (StackInGroupoids.smoothAtlas_ofSheafMap_iff ⟨U, a.hom, ha⟩ a).2
    ⟨.of_etale ha.etale, ha.surjectiveOnPoints⟩

/-- A pseudofunctor representable by an algebraic space has a smooth atlas, given by an étale atlas
of the algebraic space. -/
theorem IsRepresentableBySpace.exists_smoothAtlas {P : SchPseudofunctor.{u}}
    (hP : IsRepresentableBySpace P) :
    ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ P),
      SmoothAtlas a := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  exact ⟨U, _, (Spaces.EtaleAtlas.smoothAtlas (a := ⟨a⟩) ha).comp_of_isEquivalence φ⟩

/-- A stack in groupoids `X` over schemes is an *algebraic stack* if its diagonal is representable
by algebraic spaces and it admits a smooth atlas, that is, a smooth surjective morphism `U ⟶ X` from
a scheme (Stacks, Definition 94.12.1 (026O)). -/
@[stacks 026O]
structure IsAlgebraicStack (X : StackInGroupoids.{u}) : Prop where
  /-- The diagonal of an algebraic stack is representable by algebraic spaces. -/
  diagonal : IsRepresentableBySpaces (StackInGroupoids.diagonal X)
  /-- An algebraic stack admits a smooth surjective morphism from a scheme. -/
  atlas : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶
    X.toSchPseudofunctor), SmoothAtlas a

/-- A stack in groupoids is algebraic exactly when every morphism to it from a scheme is
representable by algebraic spaces and one of them is smooth and surjective. -/
theorem isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas
    {X : StackInGroupoids.{u}} :
    IsAlgebraicStack X ↔
      (∀ ⦃T : Scheme.{u}⦄ (x : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶
        X.toSchPseudofunctor), IsRepresentableBySpaces x) ∧
      ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶
        X.toSchPseudofunctor), SmoothAtlas a := by
  rw [← StackInGroupoids.isRepresentableBySpaces_diagonal_iff]
  exact ⟨fun h ↦ ⟨h.diagonal, h.atlas⟩, fun h ↦ ⟨h.1, h.2⟩⟩

namespace IsAlgebraicStack

/-- **Algebraic spaces are algebraic stacks**: an étale atlas of an algebraic space `F` is a smooth
atlas of the stack in setoids of `F` (`Spaces.EtaleAtlas.smoothAtlas`). -/
theorem ofSpace {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj) :
    IsAlgebraicStack (StackInGroupoids.ofSheaf F) := by
  refine isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas.2
    ⟨fun T x ↦ ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := StackInGroupoids.exists_ofSheafMap_eq x
    exact .ofSheafMap (.yoneda_obj T) hF t
  · obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    exact ⟨U, _, Spaces.EtaleAtlas.smoothAtlas (a := ⟨a⟩) ha⟩

/-- **Schemes are algebraic stacks.** -/
theorem ofScheme (X : Scheme.{u}) : IsAlgebraicStack (StackInGroupoids.ofScheme X) :=
  ofSpace (.yoneda_obj X)

end IsAlgebraicStack

end TauCeti.AlgebraicGeometry
