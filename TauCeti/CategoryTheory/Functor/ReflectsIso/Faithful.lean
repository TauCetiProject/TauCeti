/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono

/-!
# Faithfulness of conservative functors

A functor that reflects isomorphisms is faithful if it preserves an equalizer for each pair of
morphisms it identifies. The dual criterion uses coequalizers.

For a family of functors the same criteria give joint faithfulness. Reflection of
isomorphisms is needed only on monomorphisms for the limit criterion and on
epimorphisms for the colimit criterion.

The equalizer criterion generalizes Mathlib's
`JointlyFaithful.of_jointly_reflects_isIso_of_mono` in
`Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly`. Only pairs identified by every
functor need an equalizer preserved by the family. The coequalizer criterion is its dual.

A jointly faithful family detects whether a morphism factors through a regular monomorphism.

## Main results

* `CategoryTheory.JointlyFaithful.of_hasCoequalizer_of_map_eq`: the joint coequalizer criterion.

* `CategoryTheory.JointlyFaithful.of_hasEqualizer_of_map_eq`: the joint equalizer criterion.

* `CategoryTheory.JointlyFaithful.exists_comp_eq_iff`: factorizations through a regular
  monomorphism can be tested after applying a jointly faithful family.

* `CategoryTheory.Functor.faithful_of_hasEqualizer_of_map_eq`: the equalizer criterion.
* `CategoryTheory.Functor.faithful_of_hasCoequalizer_of_map_eq`: the coequalizer criterion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Section VI.7.
-/

public section

namespace CategoryTheory.JointlyFaithful

open Limits

variable {C : Type*} [Category* C] {I : Type*} {D : I → Type*} [∀ i, Category* (D i)]
  (F : ∀ i, C ⥤ D i)

/-- An identified pair is equal if the family preserves its equalizer and jointly
reflects isomorphisms on monos. -/
theorem eq_of_hasEqualizer_of_map_eq
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    {X Y : C} {f g : X ⟶ Y} [HasEqualizer f g]
    (hp : ∀ i, PreservesLimit (parallelPair f g) (F i))
    (hfg : ∀ i, (F i).map f = (F i).map g) : f = g := by
  have := hF (equalizer.ι f g) fun i ↦ by
    have := hp i
    exact isIso_limit_cone_parallelPair_of_eq (hfg i)
      (isLimitOfHasEqualizerOfPreservesLimit (F i) f g)
  exact eq_of_epi_equalizer

/-- The family is jointly faithful if it reflects isomorphisms on monos and every
pair identified by all functors has an equalizer preserved by each functor. -/
theorem of_hasEqualizer_of_map_eq
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Mono f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ i, (F i).map f = (F i).map g) →
      HasEqualizer f g ∧ ∀ i, PreservesLimit (parallelPair f g) (F i)) :
    JointlyFaithful F := by
  constructor
  intro X Y f g hfg
  obtain ⟨_, hp⟩ := h f g hfg
  exact eq_of_hasEqualizer_of_map_eq F hF hp hfg

/-- An identified pair is equal if the family preserves its coequalizer and jointly
reflects isomorphisms on epis. -/
theorem eq_of_hasCoequalizer_of_map_eq
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Epi f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    {X Y : C} {f g : X ⟶ Y} [HasCoequalizer f g]
    (hp : ∀ i, PreservesColimit (parallelPair f g) (F i))
    (hfg : ∀ i, (F i).map f = (F i).map g) : f = g := by
  have := hF (coequalizer.π f g) fun i ↦ by
    have := hp i
    exact isIso_colimit_cocone_parallelPair_of_eq (hfg i)
      (isColimitOfHasCoequalizerOfPreservesColimit (F i) f g)
  exact eq_of_mono_coequalizer

/-- The family is jointly faithful if it reflects isomorphisms on epis and every
pair identified by all functors has a coequalizer preserved by each functor. -/
theorem of_hasCoequalizer_of_map_eq
    (hF : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) [Epi f], (∀ i, IsIso ((F i).map f)) → IsIso f)
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ i, (F i).map f = (F i).map g) →
      HasCoequalizer f g ∧ ∀ i, PreservesColimit (parallelPair f g) (F i)) :
    JointlyFaithful F := by
  constructor
  intro X Y f g hfg
  obtain ⟨_, hp⟩ := h f g hfg
  exact eq_of_hasCoequalizer_of_map_eq F hF hp hfg

/-- Let `u : N ⟶ P` be a regular monomorphism, for instance a monomorphism in an abelian category. A
morphism `b : A ⟶ P` factors through `u` if and only if its image under every functor `F i` of a
jointly faithful family factors through the image of `u`. The factorizations through the
`(F i).map u` need not be compatible with each other, and `(F i).map u` need not be a
monomorphism. -/
theorem exists_comp_eq_iff {F : ∀ i, C ⥤ D i} (hF : JointlyFaithful F) {A N P : C} (u : N ⟶ P)
    [IsRegularMono u] (b : A ⟶ P) :
    (∃ a, a ≫ u = b) ↔ ∀ i, ∃ a, a ≫ (F i).map u = (F i).map b := by
  refine ⟨fun ⟨a, h⟩ i ↦ ⟨(F i).map a, by rw [← Functor.map_comp, h]⟩, fun h ↦ ?_⟩
  -- It suffices that `b` equalizes the two morphisms whose equalizer is `u`.
  refine ⟨IsRegularMono.lift u b (hF.map_injective fun i ↦ ?_), IsRegularMono.fac u b _⟩
  obtain ⟨a, ha⟩ := h i
  rw [Functor.map_comp, Functor.map_comp, ← ha, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, IsRegularMono.w]

end CategoryTheory.JointlyFaithful

namespace CategoryTheory.Functor

open Limits

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

/-- If the constant family indexed by `Unit` is jointly faithful, its value is faithful. -/
theorem faithful_of_jointlyFaithful_unit
    (h : JointlyFaithful (fun _ : Unit ↦ F)) : F.Faithful :=
  ⟨fun hfg ↦ h.map_injective fun _ ↦ hfg⟩

variable [F.ReflectsIsomorphisms]

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has an equalizer and the functor preserves this equalizer. -/
theorem faithful_of_hasEqualizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasEqualizer f g ∧ PreservesLimit (parallelPair f g) F) : F.Faithful := by
  apply faithful_of_jointlyFaithful_unit F
  apply JointlyFaithful.of_hasEqualizer_of_map_eq (fun _ : Unit ↦ F)
  · intro X Y a _ ha
    have : IsIso (F.map a) := ha ()
    exact isIso_of_reflects_iso a F
  · intro X Y f g ha
    obtain ⟨e, p⟩ := h f g (ha ())
    exact ⟨e, fun _ ↦ p⟩

/-- A functor that reflects isomorphisms is faithful if each pair of morphisms that it identifies
has a coequalizer and the functor preserves this coequalizer. -/
theorem faithful_of_hasCoequalizer_of_map_eq
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g →
      HasCoequalizer f g ∧ PreservesColimit (parallelPair f g) F) : F.Faithful := by
  apply faithful_of_jointlyFaithful_unit F
  apply JointlyFaithful.of_hasCoequalizer_of_map_eq (fun _ : Unit ↦ F)
  · intro X Y a _ ha
    have : IsIso (F.map a) := ha ()
    exact isIso_of_reflects_iso a F
  · intro X Y f g ha
    obtain ⟨e, p⟩ := h f g (ha ())
    exact ⟨e, fun _ ↦ p⟩

end CategoryTheory.Functor
