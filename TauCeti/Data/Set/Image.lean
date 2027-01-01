/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Image
import Mathlib.Data.Quot

/-!
# Set images and preimages

This file contains elementary lemmas about images of sets under composed functions and preimages
under an injective function. A function whose range is contained in the range of an injection
factors uniquely through it (`Function.Injective.existsUnique_comp_eq_of_range_subset`).
In a commutative square, taking the image along an injective side commutes with taking the preimage
along the other sides (`Function.Injective.preimage_image_eq_image_preimage`), and surjectivity
passes to the parallel side (`Function.Injective.surjective_of_preimage_range_subset`).
The complement of the range of the inclusion `Subtype.val : sᶜ → α` is `s`
(`Set.compl_range_subtypeVal_compl`): this is how a closed boundary `s` of a space is recovered
from the inclusion of the open part `sᶜ`.
The image of `W \ B` is `f '' W \ A` when `f z ∈ A ↔ z ∈ B` holds for each `z ∈ W`
(`TauCeti.image_sdiff_of_mem_iff`).
The left summand meets the range of a map of sums in the image under its left component
(`Set.range_inl_inter_range_sumMap`).
The file also describes the smallest set stable under an involution containing a given set.
A set disjoint from its
preimage under an involution extends to a set that meets every two-element orbit exactly once
(`Function.Involutive.exists_superset_disjoint_preimage`).
-/

public section

open Function Set

namespace TauCeti

/-- If `c` maps `A` onto `S` with the point `ζ ∈ S` deleted, then restoring the value `g ζ` to the
image of `A` under `g ∘ c` recovers the image of `S` under `g`. -/
lemma insert_image_comp_of_image_eq_sdiff_singleton {α β γ : Type*} {c : α → β}
    {g : β → γ} {A : Set α} {S : Set β} {ζ : β} (hc : c '' A = S \ {ζ}) (hζ : ζ ∈ S) :
    insert (g ζ) ((g ∘ c) '' A) = g '' S := by
  rw [image_comp, hc, ← image_insert_eq, insert_sdiff_self_of_mem hζ]

/-- If `g'` and `g` are intertwined by `ι` along `f` on `s ∩ A`, `f` maps `s ∩ A` into `B`, and for
`z ∈ s` with `f z ∈ B` the point `g' (f z)` lies in `U` exactly when `z ∈ A`, then the image of
`g '' (s ∩ A)` under `ι` is the part in `U` of the image under `g'` of `f '' s ∩ B`. -/
lemma image_image_inter_eq_inter_image {α β γ δ : Type*} {A s : Set α} {B : Set β} {U : Set δ}
    {f : α → β} {g : α → γ} {g' : β → δ} {ι : γ → δ} (hform : ∀ z ∈ s ∩ A, g' (f z) = ι (g z))
    (hAB : MapsTo f (s ∩ A) B) (hU : ∀ z ∈ s, f z ∈ B → (g' (f z) ∈ U ↔ z ∈ A)) :
    ι '' (g '' (s ∩ A)) = U ∩ g' '' (f '' s ∩ B) := by
  grind [MapsTo]

/-- A function maps a set difference to the difference of its image and an excluded set
if membership in the excluded sets agrees along the original set. -/
theorem image_sdiff_of_mem_iff {α β : Type*} {f : α → β} {W B : Set α} {A : Set β}
    (h : ∀ z ∈ W, f z ∈ A ↔ z ∈ B) : f '' (W \ B) = f '' W \ A := by
  rw [← image_sdiff_preimage]
  congr 1
  ext z
  by_cases hz : z ∈ W
  · simp only [mem_sdiff, mem_preimage, hz, true_and, h z hz]
  · simp [hz]

end TauCeti

namespace Set

/-- The left summand meets the range of a map of sums exactly in the image under the left
component of that map. -/
theorem range_inl_inter_range_sumMap {α α' β β' : Type*} (φ : α → α') (ψ : β → β') :
    range (Sum.inl : α' → α' ⊕ β') ∩ range (Sum.map φ ψ) = range (Sum.inl ∘ φ) := by
  ext z
  constructor
  · rintro ⟨⟨_, rfl⟩, ⟨x | x, hx⟩⟩
    · exact ⟨x, hx⟩
    · cases hx
  · rintro ⟨x, rfl⟩
    exact ⟨⟨φ x, rfl⟩, ⟨.inl x, rfl⟩⟩


/-- The complement of the range of the inclusion of `sᶜ` is `s`. -/
theorem compl_range_subtypeVal_compl {α : Type*} {s : Set α} :
    (range (Subtype.val : ↥sᶜ → α))ᶜ = s := by
  rw [Subtype.range_coe, compl_compl]

end Set

namespace Function.Injective

variable {α β γ : Type*} {f : β → γ}

/-- A function whose range is contained in the range of an injection factors uniquely
through it. -/
theorem existsUnique_comp_eq_of_range_subset {g : α → γ} (hf : Injective f)
    (hg : range g ⊆ range f) : ∃! h : α → β, f ∘ h = g := by
  obtain ⟨h, hh⟩ := range_subset_range_iff_exists_comp.mp hg
  exact ⟨h, hh.symm, fun h' hh' ↦ hf.comp_left (hh'.trans hh)⟩

/-- An injective function `f` pulls the range of `f ∘ g` back to the range of `g`. -/
theorem preimage_range_comp (hf : Injective f) (g : α → β) : f ⁻¹' range (f ∘ g) = range g := by
  rw [range_comp, hf.preimage_image]

/-- The fibre of an injective function `f` over `f a` is `{a}`. -/
theorem preimage_singleton (hf : Injective f) (a : β) : f ⁻¹' {f a} = {a} := by
  rw [← image_singleton, hf.preimage_image]

/-- In a commutative square `f ∘ p' = p ∘ i` with `f` injective, for which the range of `i` contains
the preimage under `p` of the range of `f`, the preimage of the image of `s` is the image of the
preimage of `s`. -/
theorem preimage_image_eq_image_preimage {δ : Type*} {p : δ → γ} {p' : α → β} {i : α → δ}
    (hf : Injective f) (hsq : ∀ x, f (p' x) = p (i x)) (hrange : p ⁻¹' range f ⊆ range i)
    (s : Set β) : p ⁻¹' (f '' s) = i '' (p' ⁻¹' s) := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨x, rfl⟩ := hrange ⟨y, hyx⟩
    exact ⟨x, (hf (hyx.trans (hsq x).symm) ▸ hy : p' x ∈ s), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨p' x, hx, hsq x⟩

/-- In a commutative square `f ∘ p' = p ∘ i` with `f` injective, for which the range of `i` contains
the preimage under `p` of the range of `f`, the map `p'` is surjective if `p` is. -/
theorem surjective_of_preimage_range_subset {δ : Type*} {p : δ → γ} {p' : α → β} {i : α → δ}
    (hf : Injective f) (hsq : ∀ x, f (p' x) = p (i x)) (hrange : p ⁻¹' range f ⊆ range i)
    (hp : Surjective p) : Surjective p' := by
  intro y
  obtain ⟨x, hx⟩ := hp (f y)
  obtain ⟨x, rfl⟩ := hrange ⟨y, hx.symm⟩
  exact ⟨x, hf ((hsq x).trans hx)⟩

end Function.Injective

namespace Function.Involutive

variable {α : Type*} {f : α → α}

/-- For an involution `f`, the union of a set `s` with its preimage under `f` is stable under `f`:
it is the smallest such set containing `s`. -/
theorem preimage_union_preimage (hf : Involutive f) (s : Set α) :
    f ⁻¹' (s ∪ f ⁻¹' s) = s ∪ f ⁻¹' s := by
  rw [preimage_union, hf.preimage s, union_comm]

/-- For an involution `f`, if `t` is disjoint from `s ∪ f ⁻¹' s`, then `s` is disjoint from
`t ∪ f ⁻¹' t`. -/
theorem disjoint_union_preimage (hf : Involutive f) {s t : Set α}
    (h : Disjoint (s ∪ f ⁻¹' s) t) : Disjoint s (t ∪ f ⁻¹' t) :=
  disjoint_union_right.2 ⟨disjoint_of_subset_left subset_union_left h,
    disjoint_left.2 fun x hx hfx ↦ disjoint_left.1 h (Or.inr (by rwa [mem_preimage, hf x])) hfx⟩

/-- For an involution `f`, if `t` is disjoint from `s ∪ f ⁻¹' s`, then so is `t ∪ f ⁻¹' t`. -/
theorem disjoint_union_preimage_union_preimage (hf : Involutive f) {s t : Set α}
    (h : Disjoint (s ∪ f ⁻¹' s) t) : Disjoint (s ∪ f ⁻¹' s) (t ∪ f ⁻¹' t) :=
  hf.disjoint_union_preimage (by rwa [hf.preimage_union_preimage, union_self])

/-- **Extending a partial transversal of an involution.** If `S` is disjoint from `f ⁻¹' S`, it
lies in a set `T` disjoint from `f ⁻¹' T` such that every point outside `T ∪ f ⁻¹' T` is fixed
by `f`; that is, `T` holds one point of every orbit `{a, f a}` with `f a ≠ a`. -/
theorem exists_superset_disjoint_preimage (hf : Involutive f) {S : Set α}
    (hS : Disjoint S (f ⁻¹' S)) :
    ∃ T, S ⊆ T ∧ Disjoint T (f ⁻¹' T) ∧ ∀ a ∉ T ∪ f ⁻¹' T, f a = a := by
  -- `r a` is a chosen representative of the orbit `{a, f a}`.
  let s : Setoid α := ⟨fun a b ↦ b = a ∨ b = f a, ⟨fun _ ↦ .inl rfl,
    fun {a b} h ↦ h.elim (fun h ↦ .inl h.symm) fun h ↦ .inr (by rw [h, hf]),
    fun {a b c} hab hbc ↦ by rcases hab with rfl | rfl <;> rcases hbc with rfl | rfl <;>
      simp [hf _]⟩⟩
  let r : α → α := fun a ↦ (Quotient.mk s a).out
  have hr (a : α) : r a = a ∨ r a = f a := (Quotient.mk_out (s := s) a).imp Eq.symm
    fun h ↦ ((congrArg f h).trans (hf _)).symm
  have hrf (a : α) : r (f a) = r a :=
    (congrArg Quotient.out (Quotient.sound (s := s) (Or.inr rfl : f a = a ∨ f a = f a))).symm
  have hS' (a : α) : a ∈ S → f a ∉ S := fun h h' ↦ Set.disjoint_left.mp hS h h'
  -- `a` is in `T` when it is in `S`, or when neither `a` nor `f a` is and `a` represents its orbit.
  refine ⟨{a | f a ≠ a ∧ (a ∈ S ∨ f a ∉ S ∧ r a = a)},
    fun a ha ↦ ⟨fun h ↦ hS' a ha (by rwa [h]), .inl ha⟩,
    Set.disjoint_left.mpr fun a ha hfa ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf a] at ha hfa
    have := hrf a
    have := hS' a
    have := hS' (f a)
    rw [hf a] at this
    grind
  · by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, hf a] at ha
    have := hr a
    have := hrf a
    have := hS' a
    have := hS' (f a)
    rw [hf a] at this
    grind

/-- For an involution `f`, the union of `{a}` with its preimage under `f` is `{a, f a}`. -/
theorem singleton_union_preimage (hf : Involutive f) (a : α) :
    ({a} ∪ f ⁻¹' {a} : Set α) = {a, f a} := by
  rw [← hf.image_eq_preimage_symm, Set.image_singleton, Set.singleton_union]

/-- For an involution `f`, if `a ∉ s ∪ f ⁻¹' s`, then `{a, f a} ⊆ (s ∪ f ⁻¹' s)ᶜ`. -/
theorem pair_subset_compl_union_preimage (hf : Involutive f) {s : Set α} {a : α}
    (ha : a ∉ s ∪ f ⁻¹' s) : ({a, f a} : Set α) ⊆ (s ∪ f ⁻¹' s)ᶜ :=
  Set.pair_subset ha fun h ↦
    ha (by rwa [← mem_preimage, hf.preimage_union_preimage s] at h)

end Function.Involutive
