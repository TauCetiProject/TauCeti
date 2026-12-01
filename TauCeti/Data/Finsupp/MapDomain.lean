/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Injective relabeling as extension by zero

For an injective index map, pushing forward a finitely supported function is ordinary
function extension by zero, over any additive commutative monoid. For an arbitrary index map `f`,
the range of `Finsupp.mapDomain f` consists of the finitely supported functions vanishing outside
the range of `f` (`Finsupp.mem_range_mapDomain_iff'`). Restricting to a predicate commutes with
pushing forward along `f` when the predicate on the source is the pullback along `f` of a
predicate on the target (`Finsupp.mapDomain_subtypeDomain`). Pushing forward along the inclusion
of a subtype is a section of restricting to it (`Finsupp.subtypeDomain_mapDomain_subtype`), and
restricting to a predicate and pushing forward along the inclusion keeps the part of the function
on the predicate (`Finsupp.mapDomain_subtypeDomain_eq_filter`); for the complement of a pair
`{x, y}` this subtracts the components at `x` and `y`
(`Finsupp.mapDomain_subtypeDomain_compl_pair`). The weight of the push-forward along `f` is the
weight for the pulled-back weights (`Finsupp.weight_mapDomain`).

Restricting `Finsupp.single a m` to a predicate gives `Finsupp.single ⟨a, ha⟩ m` when the predicate
holds at `a` (`Finsupp.subtypeDomain_single_of_pos`), and `0` otherwise
(`Finsupp.subtypeDomain_single_of_neg`).

Pushing forward along a strictly monotone map of linearly ordered indices preserves and reflects
the strict and non-strict lexicographic orders, since the relabeled functions vanish off the image
and the order relabels the positions where they first differ.
-/

public section

open scoped ENNReal

namespace Finsupp

/-- Pushing a finitely supported function along an injection extends its values by zero
outside the image. -/
theorem coe_mapDomain_eq_extend {α β M : Type*} [AddCommMonoid M]
    {e : α → β} (he : Function.Injective e) (x : α →₀ M) :
    (mapDomain e x : β → M) = Function.extend e x 0 := by
  classical
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp [he]
  · simp [mapDomain_of_notMem_range _ _ hj, Function.extend_apply' _ _ _ hj]

/-- **The range of `Finsupp.mapDomain f` for an arbitrary index map `f`** consists of the finitely
supported functions vanishing outside the range of `f`. Mathlib's `Finsupp.mem_range_mapDomain_iff`
is the case of an injective `f`; this one needs no injectivity. -/
theorem mem_range_mapDomain_iff' {α β M : Type*} [AddCommMonoid M] (f : α → β) (x : β →₀ M) :
    x ∈ Set.range (mapDomain f) ↔ ∀ b ∉ Set.range f, x b = 0 := by
  have h : LinearMap.range (lmapDomain M ℕ f) = supported M ℕ (Set.range f) := by
    simpa only [supported_univ, Submodule.map_top, Set.image_univ] using
      lmapDomain_supported M ℕ f Set.univ
  simpa only [LinearMap.mem_range, lmapDomain_apply, mem_supported', Set.mem_range] using
    SetLike.ext_iff.1 h x

/-- Pulling back a set along `Finsupp.equivMapDomain e` equals pulling it back along
`Finsupp.mapDomain e`. -/
theorem preimage_equivMapDomain {σ τ M : Type*} [AddCommMonoid M] (e : σ ≃ τ)
    (D : Set (τ →₀ M)) :
    equivMapDomain e ⁻¹' D = mapDomain e ⁻¹' D := by
  ext; simp [equivMapDomain_eq_mapDomain]

/-- Any canonically ordered finitely supported function bounded above by `α.mapDomain f` lies in
the range of `Finsupp.mapDomain f`. -/
theorem mem_range_mapDomain_of_le {σ τ M : Type*} [AddCommMonoid M] [PartialOrder M]
    [CanonicallyOrderedAdd M] {f : σ → τ} {α : σ →₀ M} {γ : τ →₀ M}
    (hle : γ ≤ α.mapDomain f) : γ ∈ Set.range (mapDomain f) :=
  (mem_range_mapDomain_iff' f γ).mpr fun b hb ↦
    nonpos_iff_eq_zero.mp ((hle b).trans_eq (mapDomain_of_notMem_range α b hb))

/-- The weight of the push-forward of `u` along `f` is the weight of `u` for the weights `w ∘ f`. -/
theorem weight_mapDomain {σ τ M R : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (f : σ → τ) (w : τ → M) (u : σ →₀ R) :
    weight w (u.mapDomain f) = weight (w ∘ f) u := by
  simp [weight, linearCombination_mapDomain]

/-- A finitely supported function supported on a set `s` is the push-forward along the inclusion
of its restriction to `s`. -/
theorem mapDomain_subtypeDomain_subtype {α M : Type*} [AddCommMonoid M] {s : Set α} {f : α →₀ M}
    (hf : ↑f.support ⊆ s) : (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f := by
  classical
  have h := extendDomain_subtypeDomain f (P := (· ∈ s)) fun _ ha ↦ hf ha
  rwa [extendDomain_eq_embDomain_subtype, embDomain_eq_mapDomain] at h

/-- Restricting to a predicate `p` the push-forward of a function on `Subtype p` along the
inclusion recovers the function. -/
@[simp]
theorem subtypeDomain_mapDomain_subtype {α M : Type*} [AddCommMonoid M] {p : α → Prop}
    (f : Subtype p →₀ M) : (f.mapDomain Subtype.val).subtypeDomain p = f := by
  ext a
  rw [subtypeDomain_apply, mapDomain_apply_of_injective Subtype.val_injective]

/-- Restricting a finitely supported function to a predicate `p` and pushing it forward along the
inclusion keeps the part of the function on `p`. -/
@[simp]
theorem mapDomain_subtypeDomain_eq_filter {α M : Type*} [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : α →₀ M) : (f.subtypeDomain p).mapDomain Subtype.val = f.filter p := by
  ext a
  by_cases ha : p a
  · simpa [ha] using mapDomain_apply_of_injective Subtype.val_injective (f.subtypeDomain p) ⟨a, ha⟩
  · rw [filter_apply_neg _ _ ha, mapDomain_of_notMem_range _ _ (by simpa using ha)]

/-- Restricting to the complement of a pair `{x, y}` of distinct indices and pushing forward along
the inclusion subtracts the components at `x` and `y`. -/
theorem mapDomain_subtypeDomain_compl_pair {α M : Type*} [AddCommGroup M] {x y : α} (hxy : x ≠ y)
    (f : α →₀ M) :
    (f.subtypeDomain (· ∈ ({x, y}ᶜ : Set α))).mapDomain Subtype.val =
      f - single x (f x) - single y (f y) := by
  classical
  ext i
  rw [mapDomain_subtypeDomain_eq_filter]
  by_cases hi : i ∈ ({x, y}ᶜ : Set α)
  · have hix : i ≠ x := fun h ↦ hi (by simp [h])
    have hiy : i ≠ y := fun h ↦ hi (by simp [h])
    rw [filter_apply_pos _ _ hi]
    simp [single_eq_of_ne hix, single_eq_of_ne hiy]
  · rw [filter_apply_neg _ _ hi]
    by_cases hix : i = x
    · subst hix
      simp [single_eq_of_ne hxy]
    · obtain rfl : i = y := by simpa [hix] using hi
      simp [single_eq_of_ne hix]

/-- Restricting `single a m` to a predicate `p` which holds at `a` gives `single ⟨a, ha⟩ m`. -/
@[simp]
theorem subtypeDomain_single_of_pos {α M : Type*} [Zero M] {p : α → Prop} {a : α} (ha : p a)
    (m : M) : (single a m).subtypeDomain p = single ⟨a, ha⟩ m := by
  ext x
  exact single_apply_left Subtype.val_injective ⟨a, ha⟩ x m

/-- Restricting `single a m` to a predicate `p` which fails at `a` gives `0`. -/
@[simp]
theorem subtypeDomain_single_of_neg {α M : Type*} [Zero M] {p : α → Prop} {a : α} (ha : ¬p a)
    (m : M) : (single a m).subtypeDomain p = 0 :=
  subtypeDomain_eq_zero_iff'.2 fun _ hx ↦ single_eq_of_ne (by rintro rfl; exact ha hx)

/-- If the predicate `p` on the source is the pullback along `f` of the predicate `q` on the
target, restricting to `p` and then pushing forward along `f` is pushing forward along `f` and
then restricting to `q`. -/
theorem mapDomain_subtypeDomain {α β M : Type*} [AddCommMonoid M] {p : α → Prop} {q : β → Prop}
    {f : α → β} (hf : ∀ a, q (f a) ↔ p a) (c : α →₀ M) :
    mapDomain (Subtype.map f fun a ↦ (hf a).2) (c.subtypeDomain p) =
      (mapDomain f c).subtypeDomain q := by
  classical
  induction c using induction_linear with
  | zero => simp
  | add c d hc hd => simp [mapDomain_add, hc, hd]
  | single a m =>
    ext ⟨b, hb⟩
    by_cases ha : p a
    · simp [subtypeDomain_single_of_pos ha, single_apply, Subtype.ext_iff, Subtype.map]
    · simp [subtypeDomain_single_of_neg ha, show f a ≠ b by rintro rfl; exact ha ((hf a).1 hb)]

/-- Pushing forward along a strictly monotone map of indices preserves and reflects the strict
lexicographic order: the first position at which two relabeled functions differ is the image of
the first position at which the original functions differ. -/
theorem toLex_mapDomain_lt_toLex_mapDomain_iff {α β M : Type*} [LinearOrder α] [Preorder β]
    [AddCommMonoid M] [Preorder M] {f : α → β} (hf : StrictMono f) {x y : α →₀ M} :
    toLex (mapDomain f x) < toLex (mapDomain f y) ↔ toLex x < toLex y := by
  simp only [Lex.lt_iff, ofLex_toLex]
  constructor
  · rintro ⟨k, hk, hlt⟩
    -- Off the image of `f` both relabeled functions vanish, so `k` is a value of `f`.
    obtain ⟨i, rfl⟩ : k ∈ Set.range f := by
      by_contra h
      simp [mapDomain_of_notMem_range _ _ h] at hlt
    refine ⟨i, fun j hj ↦ ?_, by simpa [hf.injective] using hlt⟩
    simpa [hf.injective] using hk (f j) (hf hj)
  · rintro ⟨i, hi, hlt⟩
    refine ⟨f i, fun l hl ↦ ?_, by simpa [hf.injective] using hlt⟩
    by_cases h : l ∈ Set.range f
    · obtain ⟨j, rfl⟩ := h
      simpa [hf.injective] using hi j (hf.lt_iff_lt.1 hl)
    · simp [mapDomain_of_notMem_range _ _ h]

/-- Pushing forward along a strictly monotone map of linearly ordered indices preserves and
reflects the lexicographic order. -/
theorem toLex_mapDomain_le_toLex_mapDomain_iff {α β M : Type*} [LinearOrder α] [LinearOrder β]
    [AddCommMonoid M] [PartialOrder M] {f : α → β} (hf : StrictMono f) {x y : α →₀ M} :
    toLex (mapDomain f x) ≤ toLex (mapDomain f y) ↔ toLex x ≤ toLex y := by
  simp only [le_iff_lt_or_eq, toLex_mapDomain_lt_toLex_mapDomain_iff hf, toLex_inj,
    (mapDomain_injective hf.injective).eq_iff]

/-- Combining integer coefficients over a map of index sets does not increase the weighted sum
of their absolute values. -/
theorem sum_natAbs_mul_mapDomain_le {A B : Type*}
    (p : A → B) (c : A →₀ ℤ) (w : B → ℝ≥0∞) :
    (c.mapDomain p).sum (fun b i ↦ (i.natAbs : ℝ≥0∞) * w b) ≤
      c.sum (fun a i ↦ (i.natAbs : ℝ≥0∞) * w (p a)) := by
  classical
  let s := c.support
  rw [Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ (fun _ _ ↦ by simp)]
  calc
    _ ≤ ∑ b ∈ s.image p, ∑ a ∈ s.filter (fun a ↦ p a = b),
          ((c a).natAbs : ℝ≥0∞) * w (p a) := by
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hs : c.mapDomain p b = ∑ a ∈ s.filter (fun a ↦ p a = b), c a := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_filter]
        simp only [Finsupp.single_apply, s]
      rw [hs]
      have hw : ∀ a ∈ s.filter (fun a ↦ p a = b), w (p a) = w b :=
        fun a ha ↦ congrArg w (Finset.mem_filter.1 ha).2
      have hwSum : (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞) * w (p a)) =
          (∑ a ∈ s.filter (fun a ↦ p a = b), ((c a).natAbs : ℝ≥0∞)) * w b := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a ha ↦ by rw [hw a ha])
      rw [hwSum]
      gcongr
      exact_mod_cast Int.natAbs_sum_le (s.filter (fun a ↦ p a = b)) c
    _ = _ := by
      unfold Finsupp.sum
      exact Finset.sum_fiberwise_of_maps_to (fun a ha ↦ Finset.mem_image_of_mem p ha) _

end Finsupp
