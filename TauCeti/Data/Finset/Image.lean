/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Images of finsets

* `Finset.exists_subset_disjoint_image`: a fixed-point-free injection on a finset admits a
  subset of at least a third of its size disjoint from its image.

* `Finset.preimage_image_eq`: the preimage of the image of a finset under an injective map is the
  finset.
* `Finset.image_filter_mem_subset`: the image under `f` of the elements of `s` that `f` maps into
  `t` lies in `t`.
* `Finset.disjoint_of_disjoint_image_of_image_subset`: if `f` maps `s` away from `u` and `t` into
  `u`, then `s` and `t` are disjoint.
* `Finset.image_filter_mem_union_eq`: the elements of `s` that `f` maps into `u`, together with a
  set `t` mapping onto `u ∩ v`, map onto `u` when `u ⊆ f(s) ∪ v`.
* `Finset.mem_map_subtype`: an element lies in the image of a finset of a subtype under the
  subtype embedding exactly when it satisfies the predicate and lies in the finset.
* `Finset.subtype_map_subtype`: restricting the image of a finset of a subtype under the subtype
  embedding to the subtype gives back the finset.
* `Finset.image_univ_eq_univ_iff`: `Finset.univ.image f = Finset.univ` if and only if `f` is
  surjective.
* `Finset.card_union_map_of_forall_notMem`, `Finset.union_map_injective_of_forall_notMem`: for an
  embedding `e` mapping `T` away from `A`, the set `A ∪ e(T)` has cardinality `#A + #T`, and when
  the range of `e` avoids `A` these sets determine `T`.
* `Finset.card_filter_union_map_lt`: for an order embedding `e` mapping `T` away from `A`, the
  elements of `A ∪ e(T)` below `e t` are those of `A` below `e t` and the images of those of `T`
  below `t`.
* `Finset.subset_union_image_of_forall_mem_or_mem`,
  `Finset.card_le_two_mul_card_of_forall_mem_or_mem`: if `c` is an involution and every element
  `w` of `s` has `w ∈ t` or `c w ∈ t`, then `s ⊆ t ∪ t.image c`, so `#s ≤ 2 * #t`.
* `Finset.mem_union_image_add_iff_of_le`, `Finset.add_mem_union_image_add_iff`: membership in the
  union `s ∪ (t + k)` of two finsets of natural numbers, with `s` in `[0, k]` and `t` in `[1, ∞)`.
-/

public section

namespace Finset

variable {α β : Type*} [DecidableEq β]

/-- Updating an injective enumeration at one index replaces its old value in the image. -/
theorem image_univ_update [Fintype α] [DecidableEq α] {f : α → β} (i : α) (b : β)
    (hf : Function.Injective f) :
    univ.image (Function.update f i b) = insert b ((univ.image f).erase (f i)) := by
  have hrest : (univ.erase i).image (Function.update f i b) = (univ.erase i).image f :=
    image_congr fun _ hj ↦ Function.update_of_ne (mem_erase.mp hj).1 ..
  conv_lhs => rw [← insert_erase (mem_univ i)]
  rw [image_insert, Function.update_self, hrest, image_erase hf]

/-- The preimage of the image of a finset under an injective map is the finset. This is the version
of `Finset.preimage_map` for `Finset.image`. -/
@[simp]
theorem preimage_image_eq {f : α → β} (s : Finset α) (hf : Function.Injective f) :
    (s.image f).preimage f hf.injOn = s :=
  coe_injective <| by simp only [coe_preimage, coe_image, Set.preimage_image_eq _ hf]

/-- The image under `f` of the elements of `s` that `f` maps into `t` lies in `t`. -/
theorem image_filter_mem_subset (f : α → β) (s : Finset α) (t : Finset β) :
    {a ∈ s | f a ∈ t}.image f ⊆ t :=
  image_subset_iff.2 fun _ ha ↦ (mem_filter.1 ha).2

/-- If `f` maps `s` away from `u` and `t` into `u`, then `s` and `t` are disjoint. -/
theorem disjoint_of_disjoint_image_of_image_subset {f : α → β} {s t : Finset α} {u : Finset β}
    (hs : Disjoint (s.image f) u) (ht : t.image f ⊆ u) : Disjoint s t :=
  (disjoint_of_subset_right ht hs).of_image_finset

/-- The elements of `s` that `f` maps into `u`, together with a set `t` that `f` maps onto
`u ∩ v`, are mapped onto `u`, provided every element of `u` outside `v` is the image of an element
of `s`. -/
theorem image_filter_mem_union_eq [DecidableEq α] {f : α → β} {s t : Finset α} {u v : Finset β}
    (hu : u ⊆ s.image f ∪ v) (ht : t.image f = u ∩ v) : ({a ∈ s | f a ∈ u} ∪ t).image f = u := by
  refine (image_union _ _).trans <| subset_antisymm
    (union_subset (image_filter_mem_subset f s u) (ht.le.trans inter_subset_left)) fun b hb ↦ ?_
  rcases mem_union.1 (hu hb) with hbs | hbv
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hbs
    exact mem_union_left _ (mem_image_of_mem f (mem_filter.2 ⟨ha, hb⟩))
  · exact mem_union_right _ (ht ▸ mem_inter.2 ⟨hb, hbv⟩)

/-- The union of `A` with the image of `T` under an embedding that maps `T` away from `A` has
cardinality `#A + #T`. -/
theorem card_union_map_of_forall_notMem {A : Finset β} {e : α ↪ β} {T : Finset α}
    (hAe : ∀ t ∈ T, e t ∉ A) : #(A ∪ T.map e) = #A + #T := by
  rw [card_union_of_disjoint, card_map]
  exact disjoint_left.2 fun _ hx hx' ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_map.1 hx'
    exact hAe t ht hx

/-- For an order embedding `e` that maps `T` away from `A`, the elements of `A ∪ e(T)` below `e t`
are those of `A` below `e t` and the images of those of `T` below `t`. -/
theorem card_filter_union_map_lt [LinearOrder α] [LinearOrder β] {A : Finset β} {e : α ↪o β}
    {T : Finset α} (hAe : ∀ s ∈ T, e s ∉ A) (t : α) :
    #{b ∈ A ∪ T.map e.toEmbedding | b < e t} = #{a ∈ A | a < e t} + #{s ∈ T | s < t} := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter (disjoint_left.2
    fun _ hx hx' ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_map.1 hx'
      exact hAe s hs hx)), filter_map, card_map]
  congr 2
  ext s
  simp

/-- For an embedding whose range avoids `A`, the set `A ∪ e(T)` determines `T`. -/
theorem union_map_injective_of_forall_notMem {A : Finset β} {e : α ↪ β} (hAe : ∀ t, e t ∉ A) :
    Function.Injective fun T : Finset α ↦ A ∪ T.map e := by
  intro T T' h
  ext t
  have key (U : Finset α) : t ∈ U ↔ e t ∈ A ∪ U.map e := by simp [hAe t]
  rw [key, key T', show A ∪ T.map e = A ∪ T'.map e from h]

/-- An element lies in the image of a finset of a subtype under the subtype embedding exactly when
it satisfies the predicate and, as an element of the subtype, lies in the finset. -/
theorem mem_map_subtype {p : α → Prop} {s : Finset {a // p a}} {a : α} :
    a ∈ s.map (Function.Embedding.subtype p) ↔ ∃ h : p a, ⟨a, h⟩ ∈ s := by
  constructor
  · rintro h
    obtain ⟨⟨b, hb⟩, hs, rfl⟩ := mem_map.1 h
    exact ⟨hb, hs⟩
  · rintro ⟨h, hs⟩
    exact mem_map_of_mem _ hs

/-- A finset of a subtype, sent to the ambient type by the subtype embedding and restricted to the
subtype again, is unchanged. The composite in the other order is `Finset.subtype_map`. -/
@[simp]
theorem subtype_map_subtype {p : α → Prop} [DecidablePred p] (s : Finset {a // p a}) :
    (s.map (Function.Embedding.subtype p)).subtype p = s := by
  ext a
  simp [a.property]

/-- The image of `Finset.univ` under `f` is `Finset.univ` exactly when `f` is surjective. -/
@[simp]
theorem image_univ_eq_univ_iff [Fintype α] [Fintype β] {f : α → β} :
    univ.image f = univ ↔ Function.Surjective f :=
  ⟨fun h y ↦ by simpa using (Finset.ext_iff.1 h y).2 (mem_univ y), image_univ_of_surjective⟩

/-- If `c` is an involution and every element `w` of `s` has `w ∈ t` or `c w ∈ t`, then `s` lies
in `t ∪ t.image c`. -/
theorem subset_union_image_of_forall_mem_or_mem {c : β → β} (hc : Function.Involutive c)
    {s t : Finset β} (h : ∀ w ∈ s, w ∈ t ∨ c w ∈ t) : s ⊆ t ∪ t.image c := fun w hw ↦
  (h w hw).elim (mem_union_left _) fun hcw ↦ mem_union_right _ (mem_image.2 ⟨_, hcw, hc w⟩)

omit [DecidableEq β] in
/-- If `c` is an involution and every element `w` of `s` has `w ∈ t` or `c w ∈ t`, then `s` has
at most twice as many elements as `t`. -/
theorem card_le_two_mul_card_of_forall_mem_or_mem {c : β → β} (hc : Function.Involutive c)
    {s t : Finset β} (h : ∀ w ∈ s, w ∈ t ∨ c w ∈ t) : #s ≤ 2 * #t := by
  classical
  calc #s ≤ #(t ∪ t.image c) := card_le_card (subset_union_image_of_forall_mem_or_mem hc h)
    _ ≤ #t + #(t.image c) := card_union_le _ _
    _ ≤ #t + #t := Nat.add_le_add_left card_image_le _
    _ = 2 * #t := by omega

section NatShift

variable {s t : Finset ℕ} {i k : ℕ}

/-- If `0 ∉ t`, then every element of `t + k` is greater than `k`, so a number `i ≤ k` lies in
`s ∪ (t + k)` exactly when it lies in `s`. -/
theorem mem_union_image_add_iff_of_le (ht : 0 ∉ t) (hi : i ≤ k) :
    i ∈ s ∪ t.image (· + k) ↔ i ∈ s := by
  rw [mem_union, or_iff_left]
  intro h
  obtain ⟨j, hj, rfl⟩ := mem_image.1 h
  obtain rfl : j = 0 := by omega
  exact ht hj

/-- If every element of `s` is at most `k`, then for `0 < i` the number `i + k` lies in
`s ∪ (t + k)` exactly when `i` lies in `t`. -/
theorem add_mem_union_image_add_iff (hs : ∀ j ∈ s, j ≤ k) (hi : 0 < i) :
    i + k ∈ s ∪ t.image (· + k) ↔ i ∈ t := by
  rw [mem_union, or_iff_right fun h => by have := hs _ h; omega]
  simp

end NatShift

/-- If `f` is injective on `s` and moves every element of `s`, some subset of `s` containing
at least a third of its elements is disjoint from its image under `f`. -/
theorem exists_subset_disjoint_image (s : Finset β) {f : β → β} (hf : Set.InjOn f s)
    (hne : ∀ x ∈ s, f x ≠ x) :
    ∃ t ⊆ s, Disjoint t (t.image f) ∧ #s ≤ 3 * #t := by
  classical
  let C := s.powerset.filter fun t ↦ Disjoint t (t.image f)
  obtain ⟨t, ht, hmax⟩ := C.exists_max_image card ⟨∅, by simp [C]⟩
  simp only [C, mem_filter, mem_powerset] at ht hmax
  refine ⟨t, ht.1, ht.2, ?_⟩
  let u := s.filter fun x ↦ f x ∈ t
  have hu : #u ≤ #t := card_le_card_of_injOn f (fun _ hx ↦ (mem_filter.1 hx).2)
    (hf.mono (filter_subset _ _))
  have hcov : s ⊆ t ∪ t.image f ∪ u := by
    intro x hx
    by_contra h
    simp only [u, mem_union, mem_filter, hx, true_and, not_or] at h
    obtain ⟨⟨hxt, hxf⟩, hfx⟩ := h
    have := hmax (insert x t) ⟨insert_subset hx ht.1, by
      simp only [image_insert, disjoint_insert_left, disjoint_insert_right, mem_insert, not_or]
      exact ⟨⟨hne x hx, hfx⟩, hxf, ht.2⟩⟩
    rw [card_insert_of_notMem hxt] at this
    omega
  have := (card_le_card hcov).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) hu))
  have := card_image_le (s := t) (f := f)
  omega

end Finset
