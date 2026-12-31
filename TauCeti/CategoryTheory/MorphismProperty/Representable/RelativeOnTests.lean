/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors (with OpenAI Codex)
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom

/-!
# Relative representability on a class of test objects

Quasi-pro-étale morphisms of v-sheaves must have representable pro-étale pullbacks
over strictly totally disconnected spaces. Local separatedness is a separate condition.
For a functor `F : C ⥤ D`, the property `P.relativeOnTests F T` requires represented pullbacks
with projection satisfying `P` only over objects satisfying `T`. In general this does not
imply `F.relativelyRepresentable`.

* Morphisms passing the tests are stable under base change. They include identities if
  `P` does. The criterion is monotone in `P` and antitone in `T`.
* `relativeOnTests_comp` allows two test classes. If `P` is stable under composition and
  `T.InheritedFromTarget P` holds, the single-class case gives an instance.
* `relativeOnTests_hasOfPostcompProperty` transfers right cancellation of `P` against
  `Q` to the restricted tests. It assumes that `C` has pullbacks, `F` is fully faithful
  and preserves pullbacks, and `P` is stable under base change. It requires no closure
  condition on `T` or `Q`.
* For fully faithful `F` and `P` respecting isomorphisms, `relativeOnTests.property` applies
  to any represented pullback over a test object. Then `relativeOnTests_top` identifies
  testing all objects with `P.relative F`.
* Under the hypotheses of `relativeOnTests_map_iff`, testing `F.map f` detects `P f`
  when the target of `f` is a test object.

For pro-étale maps, strictly totally disconnected spaces do not satisfy the single-class
hypothesis. An infinite disjoint union of copies of `Spa(C, O_C)` for an algebraically
closed perfectoid field `C` is pro-étale over this point but is not quasicompact.
One can take `T'` to consist of spaces pro-étale over a test object. Extending the tests
from `T` to `T'` requires a separate gluing argument over open affinoids.

## References

* Peter Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, §10, for the use of
  strictly totally disconnected test spaces.
* Mathlib's `MorphismProperty.relative`, `relative.of_exists` and
  `Functor.relativelyRepresentable.isStableUnderBaseChange`.
-/

public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {C D : Type*} [Category* C] [Category* D]

/-- A map `f : X ⟶ Y` passes the tests if for every `a` satisfying `T` and every
`g : F.obj a ⟶ Y`, there is a pullback of `f` along `g` with vertex `F.obj b` and
projection `F.map u` for some `u : b ⟶ a` satisfying `P`. -/
def relativeOnTests (P : MorphismProperty C) (F : C ⥤ D) (T : ObjectProperty C) :
    MorphismProperty D :=
  fun X Y f ↦ ∀ ⦃a : C⦄, T a → ∀ g : F.obj a ⟶ Y,
    ∃ (b : C) (fst : F.obj b ⟶ X) (u : b ⟶ a), IsPullback fst (F.map u) f g ∧ P u

variable {P : MorphismProperty C} {F : C ⥤ D} {T : ObjectProperty C} {X Y Z : D}

/-- The represented pullback criterion for `relativeOnTests`. -/
lemma relativeOnTests_iff {f : X ⟶ Y} :
    P.relativeOnTests F T f ↔ ∀ ⦃a : C⦄, T a → ∀ g : F.obj a ⟶ Y,
      ∃ (b : C) (fst : F.obj b ⟶ X) (u : b ⟶ a), IsPullback fst (F.map u) f g ∧ P u :=
  Iff.rfl

/-- For fully faithful `F` and iso-invariant `P`, every represented pullback of a map
passing the tests over an object satisfying `T` has second projection satisfying `P`. -/
lemma relativeOnTests.property [F.Full] [F.Faithful] [P.RespectsIso] {f : X ⟶ Y}
    (hf : P.relativeOnTests F T f) {a b : C} (ha : T a) (g : F.obj a ⟶ Y)
    (fst : F.obj b ⟶ X) (snd : b ⟶ a) (h : IsPullback fst (F.map snd) f g) : P snd := by
  obtain ⟨c, fst', u, pb, hu⟩ := relativeOnTests_iff.mp hf ha g
  refine (P.arrow_mk_iso_iff ?_).2 hu
  exact Arrow.isoMk (F.preimageIso (h.isoIsPullback X (F.obj a) pb)) (Iso.refl _)
    (F.map_injective (by simp))

/-- Weakening the projection property and restricting the tests preserves membership. -/
lemma relativeOnTests_monotone {P' : MorphismProperty C} {T' : ObjectProperty C}
    (hP : P ≤ P') (hT : T' ≤ T) : P.relativeOnTests F T ≤ P'.relativeOnTests F T' := by
  intro X Y f hf
  refine relativeOnTests_iff.mpr fun a ha g ↦ ?_
  obtain ⟨b, fst, u, pb, hu⟩ := relativeOnTests_iff.mp hf (hT a ha) g
  exact ⟨b, fst, u, pb, hP u hu⟩

/-- Relative morphisms pass any restricted class of tests. -/
lemma relative_le_relativeOnTests (P : MorphismProperty C) (F : C ⥤ D) (T : ObjectProperty C) :
    P.relative F ≤ P.relativeOnTests F T := by
  intro X Y f hf
  refine relativeOnTests_iff.mpr fun _ _ g ↦ ?_
  exact ⟨hf.rep.pullback g, hf.rep.fst g, hf.rep.snd g, hf.rep.isPullback g, hf.property_snd g⟩

/-- Morphisms passing the tests are stable under arbitrary base change in `D`,
without any closure condition on `T` or `P`. -/
instance relativeOnTests_isStableUnderBaseChange :
    (P.relativeOnTests F T).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hf := by
    refine relativeOnTests_iff.mpr fun _ ha g ↦ ?_
    obtain ⟨b, fst, u, pb, hu⟩ := relativeOnTests_iff.mp hf ha (g ≫ f)
    exact ⟨b, _, u, pb.of_right' sq, hu⟩

/-- Identities pass the tests if `P` contains identities. -/
instance relativeOnTests_containsIdentities [P.ContainsIdentities] :
    (P.relativeOnTests F T).ContainsIdentities where
  id_mem X := relativeOnTests_iff.mpr fun a _ g ↦
    ⟨a, g, 𝟙 a, by simpa only [Functor.map_id] using IsPullback.id_vert g, P.id_mem a⟩

/-- Suppose `P` is stable under composition and every `P`-map into a `T`-object has
source in `T'`. If `f` passes the `T'`-tests and `g` passes the `T`-tests, their composite
passes the `T`-tests. Taking `T' = T` fails for pro-étale maps into strictly totally
disconnected spaces since the source need not be quasicompact. -/
lemma relativeOnTests_comp [P.IsStableUnderComposition] {T' : ObjectProperty C}
    (hT : ∀ ⦃a b : C⦄ (u : b ⟶ a), T a → P u → T' b)
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : P.relativeOnTests F T' f) (hg : P.relativeOnTests F T g) :
    P.relativeOnTests F T (f ≫ g) := by
  refine relativeOnTests_iff.mpr fun _ ha k ↦ ?_
  obtain ⟨b, fst, u, pb, hu⟩ := relativeOnTests_iff.mp hg ha k
  obtain ⟨c, fst', v, pb', hv⟩ := relativeOnTests_iff.mp hf (hT u ha hu) fst
  refine ⟨c, fst', v ≫ u, ?_, P.comp_mem v u hv hu⟩
  rw [Functor.map_comp]
  exact pb'.paste_vert pb

/-- Composition for one test class inherited along `P`-maps when `P` is stable
under composition. -/
instance relativeOnTests_isStableUnderComposition [P.IsStableUnderComposition]
    [T.InheritedFromTarget P] : (P.relativeOnTests F T).IsStableUnderComposition where
  comp_mem _ _ hf hg :=
    relativeOnTests_comp (fun _ _ u ha hu ↦ T.of_hom_of_target u hu ha) hf hg

/-- The restricted property is multiplicative when `P` is and tests are inherited
along `P`-maps. -/
instance relativeOnTests_isMultiplicative [P.IsMultiplicative] [T.InheritedFromTarget P] :
    (P.relativeOnTests F T).IsMultiplicative where

/-- For full `F` and `P` stable under base change, `F.map f` passes the tests if `P f`
and pullbacks of `f` exist and are preserved by `F`. -/
lemma relativeOnTests_map [F.Full] [P.IsStableUnderBaseChange] {a b : C} {f : a ⟶ b}
    [∀ c (g : c ⟶ b), HasPullback f g] [∀ c (g : c ⟶ b), PreservesLimit (cospan f g) F]
    (hf : P f) : P.relativeOnTests F T (F.map f) := by
  refine relativeOnTests_iff.mpr fun c _ g ↦ ?_
  obtain ⟨g, rfl⟩ := F.map_surjective g
  exact ⟨_, _, _, (IsPullback.of_hasPullback f g).map F, P.pullback_snd _ _ hf⟩

/-- For fully faithful `F` and iso-invariant `P`, testing `F.map f` at its target detects
`P f` if that target comes from a test object. -/
lemma of_relativeOnTests_map [F.Full] [F.Faithful] [P.RespectsIso] {a b : C} {f : a ⟶ b}
    (hb : T b) (hf : P.relativeOnTests F T (F.map f)) : P f :=
  hf.property hb (𝟙 _) (𝟙 _) f (IsPullback.id_horiz (F.map f))

/-- For fully faithful `F` and `P` stable under base change, assume the pullbacks of `f`
exist and are preserved by `F`. If its target satisfies `T`, then `F.map f` passes the
tests exactly when `P f`. -/
@[simp]
lemma relativeOnTests_map_iff [F.Full] [F.Faithful] [P.IsStableUnderBaseChange]
    {a b : C} {f : a ⟶ b} [∀ c (g : c ⟶ b), HasPullback f g]
    [∀ c (g : c ⟶ b), PreservesLimit (cospan f g) F] (hb : T b) :
    P.relativeOnTests F T (F.map f) ↔ P f :=
  ⟨of_relativeOnTests_map hb, relativeOnTests_map⟩

/-- Suppose `F` is fully faithful and preserves pullbacks, `C` has pullbacks, and `P`
is stable under base change and admits right cancellation against `Q`. If `g` passes
the `Q`-tests and `f ≫ g` passes the `P`-tests on `T`, then `f` passes the `P`-tests
on `T`. This needs no inheritance condition on `T` or base change stability of `Q`. -/
instance relativeOnTests_hasOfPostcompProperty {Q : MorphismProperty C}
    [F.Full] [F.Faithful] [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan F]
    [P.IsStableUnderBaseChange] [P.HasOfPostcompProperty Q] :
    (P.relativeOnTests F T).HasOfPostcompProperty (Q.relativeOnTests F T) where
  of_postcomp f g hg hfg := by
    refine relativeOnTests_iff.mpr fun _ ha k ↦ ?_
    obtain ⟨_, _, u, pb, hu⟩ := relativeOnTests_iff.mp hg ha (k ≫ g)
    obtain ⟨_, j, v, outer, hv⟩ := relativeOnTests_iff.mp hfg ha (k ≫ g)
    -- Cancel the projection of the lower square to get a P-map over its vertex.
    obtain ⟨w, hw⟩ := F.map_surjective
      (pb.lift (j ≫ f) (F.map v) (by rw [Category.assoc, outer.w]))
    have eq : w ≫ u = v := F.map_injective (by rw [Functor.map_comp, hw, IsPullback.lift_snd])
    have h : P w := P.of_postcomp w u hu (by rwa [eq])
    have top := outer.of_bot' pb
    rw [← hw] at top
    -- Pull back along the section given by the original test map.
    obtain ⟨d, l, t, left, ht⟩ := relativeOnTests_iff.mp
      (relativeOnTests_map (F := F) (T := T) h) ha (pb.lift k (𝟙 _) (by simp))
    exact ⟨d, l ≫ j, t, by simpa only [IsPullback.lift_fst] using left.paste_horiz top, ht⟩

/-- Testing all objects gives `P.relative F` if `F` is full and faithful and `P` respects
isomorphisms. -/
@[simp]
lemma relativeOnTests_top (P : MorphismProperty C) (F : C ⥤ D)
    [F.Full] [F.Faithful] [P.RespectsIso] : P.relativeOnTests F ⊤ = P.relative F := by
  refine le_antisymm ?_ (relative_le_relativeOnTests P F ⊤)
  intro X Y f hf
  apply relative.of_exists
  intro a g
  obtain ⟨b, fst, u, pb, hu⟩ := (relativeOnTests_iff.mp hf) (a := a) trivial g
  exact ⟨b, fst, u, pb, hu⟩

end CategoryTheory.MorphismProperty
