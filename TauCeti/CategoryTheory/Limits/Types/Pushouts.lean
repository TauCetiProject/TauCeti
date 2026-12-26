/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
# Pushouts of types: ranges, their complements, and dependent functions

Consider a pushout square of types
```
     g
  A ───> B
f │      │ f'
  v      v
  A' ──> B'
     g'
```
The map `g'` is injective off the range of `f` (`TauCeti.Types.injOn_compl_range_of_isPushout`),
and it carries the complement of the range of `f` exactly onto the complement of the range of
`f'` (`TauCeti.Types.image_compl_range_of_isPushout`). No injectivity of `f` is needed: the points
of `A'` outside the range of `f` are not identified with anything in the pushout.

When `f` attaches cells along their boundaries, the complement of the range of `f` is the union of
the interiors of the cells, so these statements say that the open cells of the pushout are copies
of the open cells of `A'`, disjoint from `B`.

The two pieces of the pushout meet exactly along the image of `A`
(`TauCeti.Types.range_inter_range_of_isPushout`). Away from that image, the pushout is the
union of the images of the complements of the two attaching ranges
(`TauCeti.Types.compl_range_comp_eq_union_image_compl_ranges_of_isPushout`), and these two
images are disjoint (`TauCeti.Types.disjoint_images_compl_ranges_of_isPushout`).

Dependent functions out of the pushout are glued from dependent functions on `B` and on `A'` that
agree on `A` (`TauCeti.Types.exists_forall_eq_of_isPushout`).
-/

public section

open CategoryTheory Limits

universe u v

namespace TauCeti.Types

variable {A A' B B' : Type u} {g : A ⟶ B} {f : A ⟶ A'} {f' : B ⟶ B'} {g' : A' ⟶ B'}

/-- The map from a pushout to `Option A'` that remembers the points of `A'` outside the range of
`f` and forgets everything else. -/
private noncomputable def complRangeIndicator (sq : IsPushout g f f' g') : B' ⟶ Option A' := by
  classical
  exact sq.desc (TypeCat.ofHom fun _ ↦ none)
    (TypeCat.ofHom fun a' ↦ if a' ∈ Set.range f then none else some a') (by
      ext a
      simp)

private lemma complRangeIndicator_inl (sq : IsPushout g f f' g') (b : B) :
    complRangeIndicator sq (f' b) = none := by
  simp [complRangeIndicator, ← types_comp_apply f' (sq.desc _ _ _)]

private lemma complRangeIndicator_inr (sq : IsPushout g f f' g') {a' : A'}
    (ha' : a' ∉ Set.range f) : complRangeIndicator sq (g' a') = some a' := by
  simp [complRangeIndicator, ← types_comp_apply g' (sq.desc _ _ _), ha']

/-- In a pushout square of types, the map opposite to `f'` is injective on the complement of the
range of `f`. -/
theorem injOn_compl_range_of_isPushout (sq : IsPushout g f f' g') :
    Set.InjOn g' (Set.range f)ᶜ := fun a₁ h₁ a₂ h₂ h ↦ by
  simpa [complRangeIndicator_inr sq h₁, complRangeIndicator_inr sq h₂] using
    congr(complRangeIndicator sq $h)

/-- In a pushout square of types, the map opposite to `f'` carries the complement of the range of
`f` onto the complement of the range of `f'`. -/
theorem image_compl_range_of_isPushout (sq : IsPushout g f f' g') :
    g' '' (Set.range f)ᶜ = (Set.range f')ᶜ := by
  refine subset_antisymm ?_ fun b' hb' ↦ ?_
  · rintro _ ⟨a', ha', rfl⟩ ⟨b, hb⟩
    simpa [complRangeIndicator_inl sq, complRangeIndicator_inr sq ha'] using
      congr(complRangeIndicator sq $hb)
  · obtain ⟨b, rfl⟩ | ⟨a', rfl, ha'⟩ := Types.eq_or_eq_of_isPushout' sq b'
    · exact (hb' ⟨b, rfl⟩).elim
    · exact ⟨a', ha', rfl⟩

open Set in
/-- In a pushout square of types, the ranges of `g'` and `f'` meet exactly along the image of the
attaching type. -/
theorem range_inter_range_of_isPushout (sq : IsPushout g f f' g') :
    range g' ∩ range f' = range (g' ∘ f) := by
  ext z
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    by_contra hz
    have hy' : y ∉ range f := fun ⟨x, hx⟩ ↦ hz ⟨x, congrArg g' hx⟩
    have hImage : g' y ∈ g' '' (range f)ᶜ := ⟨y, hy', rfl⟩
    rw [image_compl_range_of_isPushout sq] at hImage
    exact hImage hy
  · rintro ⟨x, rfl⟩
    refine ⟨mem_range_self (f x), g x, ?_⟩
    rw [← types_comp_apply g f', sq.w, types_comp_apply, Function.comp_apply]

open Set in
/-- In a pushout square of types, the complements of the two attaching ranges map to disjoint
subsets. -/
theorem disjoint_images_compl_ranges_of_isPushout (sq : IsPushout g f f' g') :
    Disjoint (g' '' (range f)ᶜ) (f' '' (range g)ᶜ) := by
  rw [image_compl_range_of_isPushout sq]
  exact disjoint_compl_left_iff_subset.mpr (image_subset_range _ _)

open Set in
/-- In a pushout square of types, away from the image of the attaching type every point comes
from a piece away from its attaching range. -/
theorem compl_range_comp_eq_union_image_compl_ranges_of_isPushout
    (sq : IsPushout g f f' g') :
    (range (g' ∘ f))ᶜ = g' '' (range f)ᶜ ∪ f' '' (range g)ᶜ := by
  rw [← range_inter_range_of_isPushout sq, compl_inter,
    image_compl_range_of_isPushout sq, image_compl_range_of_isPushout sq.flip, union_comm]

/-- **Dependent functions out of a pushout.** Let `T` be a family of types over the corner of a
pushout square of types. Sections of `T` over the two sides that agree on the attaching type come
from a section over the corner. Values over equal points are compared by heterogeneous equality. -/
theorem exists_forall_eq_of_isPushout (sq : IsPushout g f f' g') {T : B' → Type v}
    (s : ∀ b, T (f' b)) (t : ∀ a', T (g' a')) (hst : ∀ a, s (g a) ≍ t (f a)) :
    ∃ r : ∀ b', T b', (∀ b, r (f' b) = s b) ∧ ∀ a', r (g' a') = t a' := by
  -- Glue the two maps into `Σ b', T b'`, after lifting the square to the universe of this type.
  have sq' := sq.map uliftFunctor.{v, u}
  let S : ULift.{v} B ⟶ Σ b', T b' := TypeCat.ofHom fun b ↦ ⟨f' b.down, s b.down⟩
  let R : ULift.{v} A' ⟶ Σ b', T b' := TypeCat.ofHom fun a' ↦ ⟨g' a'.down, t a'.down⟩
  -- In `hSR`, `hs` and `ht` the maps of the lifted square are evaluated at a lifted point. By
  -- definition of composition and of `uliftFunctor` this is the value of the original maps.
  have hSR : uliftFunctor.{v, u}.map g ≫ S = uliftFunctor.{v, u}.map f ≫ R :=
    ConcreteCategory.hom_ext _ _ fun a ↦
      Sigma.ext (by simpa using! congr($sq.w a.down)) (hst a.down)
  let d (b' : B') : Σ b', T b' := sq'.desc S R hSR ⟨b'⟩
  have hs (b : B) : d (f' b) = ⟨f' b, s b⟩ := congr($(sq'.inl_desc S R hSR) ⟨b⟩)
  have ht (a' : A') : d (g' a') = ⟨g' a', t a'⟩ := congr($(sq'.inr_desc S R hSR) ⟨a'⟩)
  have hd (b' : B') : (d b').1 = b' := by
    obtain ⟨b, rfl⟩ | ⟨a', rfl⟩ := Types.eq_or_eq_of_isPushout sq b'
    exacts [congrArg Sigma.fst (hs b), congrArg Sigma.fst (ht a')]
  exact ⟨fun b' ↦ hd b' ▸ (d b').2,
    fun b ↦ eq_of_heq ((eqRec_heq _ _).trans (Sigma.ext_iff.1 (hs b)).2),
    fun a' ↦ eq_of_heq ((eqRec_heq _ _).trans (Sigma.ext_iff.1 (ht a')).2)⟩

end TauCeti.Types
