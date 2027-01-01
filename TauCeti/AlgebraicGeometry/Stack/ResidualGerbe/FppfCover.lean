/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
public import TauCeti.AlgebraicGeometry.Stack.Substack.Support
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Stack.Monomorphism.Rigidity

/-!
# Stacks covered by the spectrum of a field

A stack `Y` is *fppf covered by the spectrum of a field* if there are a field `K` and a morphism
`Spec K ⟶ Y` which is surjective, flat and locally of finite presentation. Such a stack has exactly
one point.

These stacks are rigid: a monomorphism to `Y` from a stack which has a point is an equivalence
(Stacks, Lemma 100.11.4). In particular a substack of `Y` which has a point and whose inclusion is a
monomorphism is all of `Y`. Hence a morphism `f : Y ⟶ X` factors through every such
substack `W` of `X` whose support meets the image of `f`. This is what makes the residual gerbe at a
point of a stack unique, and what makes residual gerbes functorial.

By Stacks, Lemma 100.11.3, an algebraic stack is fppf covered by the spectrum of a field exactly
when it is reduced and locally Noetherian and has exactly one point. This file does not prove that
equivalence.

## Main definitions

* `TauCeti.AlgebraicGeometry.SchPseudofunctor.IsFppfCoveredBySpecField`: some morphism from the
  spectrum of a field is surjective, flat and locally of finite presentation.

## Main results

All in the namespace `TauCeti.AlgebraicGeometry.SchPseudofunctor`:

* `IsFppfCoveredBySpecField.nonempty_unique_pointSet`: such a stack has exactly one point.
* `isFppfCoveredBySpecField_ofScheme_iff`: the case of schemes.
* `IsFppfCoveredBySpecField.isFiberwiseEquiv`: rigidity.
* `IsFppfCoveredBySpecField.eq_top_of_nonempty_support`: rigidity for substacks.
* `IsFppfCoveredBySpecField.comap_eq_top`: factorization of morphisms through substacks.

## References

* [Stacks Project, Section 100.11](https://stacks.math.columbia.edu/tag/06ML)
* [Stacks Project, Lemma 100.11.4](https://stacks.math.columbia.edu/tag/06MQ)
-/

public section

open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.SchPseudofunctor

open _root_.AlgebraicGeometry StackInGroupoids

universe u

/-- A stack `Y` is *fppf covered by the spectrum of a field* if some morphism `Spec K ⟶ Y`, with `K`
a field, is surjective, flat and locally of finite presentation. -/
def IsFppfCoveredBySpecField (Y : SchPseudofunctor.{u}) : Prop :=
  ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y),
    RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) p ∧
      Function.Surjective (pointSetMap p)

/-- Unfolds `IsFppfCoveredBySpecField`. -/
theorem isFppfCoveredBySpecField_iff {Y : SchPseudofunctor.{u}} :
    IsFppfCoveredBySpecField Y ↔
      ∃ (K : Type u) (_ : Field K) (p : (ofScheme (Spec (.of K))).toSchPseudofunctor ⟶ Y),
        RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation)) p ∧
          Function.Surjective (pointSetMap p) :=
  Iff.rfl

section

variable {Y Y' : SchPseudofunctor.{u}}

/-- A stack which is fppf covered by the spectrum of a field has exactly one point. -/
theorem IsFppfCoveredBySpecField.nonempty_unique_pointSet (hY : IsFppfCoveredBySpecField Y) :
    Nonempty (Unique Y.pointSet) := by
  obtain ⟨K, _, p, -, hp⟩ := hY
  have : Unique (ofScheme (Spec (.of K))).toSchPseudofunctor.pointSet :=
    (schemeEquivPointSet (Spec (.of K))).symm.unique
  exact ⟨hp.unique⟩

/-- Being fppf covered by the spectrum of a field is invariant under equivalence of stacks. -/
theorem isFppfCoveredBySpecField_iff_of_isEquivalence (f : Y ⟶ Y')
    [∀ S, (f.app S).toFunctor.IsEquivalence] :
    IsFppfCoveredBySpecField Y ↔ IsFppfCoveredBySpecField Y' := by
  have key {Z Z' : SchPseudofunctor.{u}} (g : Z ⟶ Z') [∀ S, (g.app S).toFunctor.IsEquivalence]
      (hZ : IsFppfCoveredBySpecField Z) : IsFppfCoveredBySpecField Z' := by
    obtain ⟨K, _, p, hp, hs⟩ := hZ
    refine ⟨K, _, p ≫ g, hp.comp_of_isEquivalence g, ?_⟩
    rw [pointSetMap_comp]
    exact (pointSetMap_bijective_of_isEquivalence g).surjective.comp hs
  have := f.equivalenceOfIsEquivalence.isEquivalence_inv_app
  exact ⟨key f, key f.equivalenceOfIsEquivalence.inv⟩

end

/-- **Agreement for schemes.** The stack of a scheme `S` is fppf covered by the spectrum of a field
exactly when some morphism of schemes `Spec K ⟶ S`, with `K` a field, is surjective, flat and
locally of finite presentation. -/
theorem isFppfCoveredBySpecField_ofScheme_iff {S : Scheme.{u}} :
    IsFppfCoveredBySpecField (ofScheme S).toSchPseudofunctor ↔
      ∃ (K : Type u) (_ : Field K) (p : Spec (.of K) ⟶ S),
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
  have key {K : Type u} [Field K] (p : Spec (.of K) ⟶ S) :
      (RepresentableProperty (Spaces.EtaleLocal (@Flat ⊓ @LocallyOfFinitePresentation))
          (ofSheafMap (Scheme.fppfTopology.yoneda.map p)) ∧
        Function.Surjective (pointSetMap (ofSheafMap (Scheme.fppfTopology.yoneda.map p)))) ↔
        Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtSource
        Scheme.etalePrecoverage := .inf _ _
    have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsLocalAtTarget
        Scheme.etalePrecoverage := .inf _ _
    have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).RespectsRight
        @IsOpenImmersion := .inf _ _ _
    rw [representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj _) (.yoneda_obj _),
      pointSetMap_ofSheafMap_surjective_iff, ← and_assoc]
    exact and_congr Spaces.EtaleLocal.yoneda_map_iff Spaces.SurjectiveOnPoints.yoneda_map_iff
  refine ⟨fun ⟨K, _, p, hp⟩ ↦ ?_, fun ⟨K, _, p, hp⟩ ↦ ⟨K, _, _, (key p).2 hp⟩⟩
  obtain ⟨p, rfl⟩ := exists_ofSheafMap_yoneda_map_eq p
  exact ⟨K, _, p, (key p).1 hp⟩

/-- The stack of the spectrum of a field is fppf covered by the spectrum of a field, through the
identity. -/
theorem isFppfCoveredBySpecField_ofScheme_Spec (K : Type u) [Field K] :
    IsFppfCoveredBySpecField (ofScheme (Spec (.of K))).toSchPseudofunctor :=
  isFppfCoveredBySpecField_ofScheme_iff.2 ⟨K, _, 𝟙 _, inferInstance, inferInstance, inferInstance⟩

namespace IsFppfCoveredBySpecField

variable {X Y : StackInGroupoids.{u}}

/-- **Rigidity** (Stacks, Lemma 100.11.4). Let `Y` be a stack which is fppf covered by the spectrum
of a field. A monomorphism `f : X ⟶ Y` from a stack `X` which has a point is an equivalence. -/
theorem isFiberwiseEquiv (hY : IsFppfCoveredBySpecField Y.toSchPseudofunctor) {f : X.Hom Y}
    (hf : f.IsMonomorphism) (h : Nonempty X.toSchPseudofunctor.pointSet) : f.IsFiberwiseEquiv := by
  obtain ⟨K, _, p, hp, hs⟩ := hY
  have := isLocallyEssSurj_of_flat_of_surjective p hp hs
  obtain ⟨x⟩ := h
  obtain ⟨x, -⟩ := FieldValuedObject.toPoint_surjective _ x
  exact hf.isFiberwiseEquiv_of_isLocallyEssSurj p x.obj

/-- **Rigidity for substacks.** Let `Y` be a stack which is fppf covered by the spectrum of a field.
A substack of `Y` which has a point, and whose inclusion is a monomorphism, is all of `Y`. -/
theorem eq_top_of_nonempty_support (hY : IsFppfCoveredBySpecField Y.toSchPseudofunctor)
    {W : Substack Y} (hW : W.ι.IsMonomorphism) (h : W.support.Nonempty) : W = ⊤ := by
  rw [Substack.support_def, Set.range_nonempty_iff_nonempty] at h
  exact Substack.isFiberwiseEquiv_ι_iff.1 (hY.isFiberwiseEquiv hW h)

/-- Let `Y` be a stack which is fppf covered by the spectrum of a field, and let `W` be a substack
of `X` whose inclusion is a monomorphism. If a morphism `f : Y ⟶ X` sends a point of `Y` into the
support of `W`, then all the values of `f` belong to `W`. So `f` factors through `W`
(`Substack.exists_comp_ι_iso_iff`). -/
theorem comap_eq_top (hY : IsFppfCoveredBySpecField Y.toSchPseudofunctor) (f : Y.Hom X)
    {W : Substack X} (hW : W.ι.IsMonomorphism) {y : Y.toSchPseudofunctor.pointSet}
    (hy : pointSetMap f y ∈ W.support) : W.comap f = ⊤ :=
  hY.eq_top_of_nonempty_support (Substack.isMonomorphism_comap_ι f hW)
    ⟨y, by rwa [Substack.support_comap]⟩

end IsFppfCoveredBySpecField

end TauCeti.AlgebraicGeometry.SchPseudofunctor
