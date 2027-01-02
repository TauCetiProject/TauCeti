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
`{x, y}` of distinct indices, with values in a group, this subtracts the components at `x` and `y`
(`Finsupp.mapDomain_subtypeDomain_compl_pair`); a function is the push-forward of its restriction
to a set exactly when it is supported there (`Finsupp.mapDomain_subtypeDomain_eq_self_iff`).
Restricting the push-forward from a set `s` to a set disjoint from `s` gives zero
(`Finsupp.subtypeDomain_mapDomain_of_disjoint`), and a function vanishing on a set `t` is the sum
of the push-forwards of its restrictions to `(s ∪ t)ᶜ` and to `s`
(`Finsupp.mapDomain_subtypeDomain_compl_union_add_mapDomain_subtypeDomain`). The
push-forward along a constant map is a `Finsupp.single` (`Finsupp.mapDomain_const`). The
weight of the push-forward along `f` is the weight for the pulled-back weights
(`Finsupp.weight_mapDomain`), and pushing forward does not increase a sum whose summand is
subadditive and nonnegative at `0` (`Finsupp.sum_mapDomain_index_le`). For a function `α` on a
finite type and a summand `g` that is additive and vanishes at `0`, the sum of `g` over the
push-forward along `x` of `α` is the sum of `g (x i) (α i)`
(`Finsupp.sum_mapDomain_equivFunOnFinite_symm`). Applying this twice gives the corresponding
identity for quadratic forms (`Finsupp.sum_sum_mapDomain_equivFunOnFinite_symm`).

A finitely supported function on pairs is the diagonal push-forward of `α` exactly when it is
supported on the diagonal and its push-forward along `Prod.fst` is `α`
(`Finsupp.eq_mapDomain_diag_iff`).

Restricting `Finsupp.single a m` to a predicate gives `Finsupp.single ⟨a, ha⟩ m` when the predicate
holds at `a` (`Finsupp.subtypeDomain_single_of_pos`), and `0` otherwise
(`Finsupp.subtypeDomain_single_of_neg`).

Pushing forward along negation reflects the argument (`Finsupp.mapDomain_neg_apply`).

The push-forward along a monotone map out of a linear order is supported on a chain
(`Finsupp.isChain_support_mapDomain`).

Pushing forward along a strictly monotone map of linearly ordered indices preserves and reflects
the strict and non-strict lexicographic orders, since the relabeled functions vanish off the image
and the order relabels the positions where they first differ.
-/

public section

namespace Finsupp

/-- Pushing forward along negation reflects the argument of a finitely supported function. -/
@[simp]
theorem mapDomain_neg_apply {α M : Type*} [InvolutiveNeg α] [AddCommMonoid M]
    (b : α →₀ M) (h : α) : b.mapDomain Neg.neg h = b (-h) := by
  simpa only [neg_neg] using mapDomain_apply_of_injective neg_injective b (-h)

/-- A finitely supported function on pairs is the diagonal push-forward of `α` exactly when
it is supported on the diagonal and its push-forward along the first projection is `α`. -/
theorem eq_mapDomain_diag_iff {ι M : Type*} [AddCommMonoid M]
    (s : ι × ι →₀ M) (α : ι →₀ M) :
    s = α.mapDomain (fun i ↦ (i, i)) ↔
      (∀ ij ∈ s.support, ij.1 = ij.2) ∧ s.mapDomain Prod.fst = α := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun ij hij ↦ ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hij)
      rfl
    · rw [← Finsupp.mapDomain_comp]
      exact Finsupp.mapDomain_id
  · rintro ⟨hs, rfl⟩
    rw [← Finsupp.mapDomain_comp]
    conv_lhs => rw [← Finsupp.mapDomain_id (v := s)]
    exact Finsupp.mapDomain_congr rfl fun ij hij ↦ Prod.ext rfl (hs ij hij).symm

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

/-- The push-forward of `x` along a constant map is concentrated at its value `b`, where it is the
sum of the values of `x`. -/
theorem mapDomain_const {α β M : Type*} [AddCommMonoid M] (b : β) (x : α →₀ M) :
    mapDomain (fun _ ↦ b) x = single b (x.sum fun _ r ↦ r) := by
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [mapDomain_add, hx, hy, sum_add_index' (by simp) (by simp), single_add]
  | single a m => simp

/-- Restricting to a predicate `p` the push-forward of a function on `Subtype p` along the
inclusion recovers the function. -/
@[simp]
theorem subtypeDomain_mapDomain_subtype {α M : Type*} [AddCommMonoid M] {p : α → Prop}
    (f : Subtype p →₀ M) : (f.mapDomain Subtype.val).subtypeDomain p = f := by
  ext a
  rw [subtypeDomain_apply, mapDomain_apply_of_injective Subtype.val_injective]

/-- Pushing forward a finitely supported function on a set `s` along the inclusion and restricting
to a set `t` disjoint from `s` gives zero. -/
theorem subtypeDomain_mapDomain_of_disjoint {α M : Type*} [AddCommMonoid M] {s t : Set α}
    (hst : Disjoint s t) (f : s →₀ M) : (f.mapDomain Subtype.val).subtypeDomain (· ∈ t) = 0 := by
  ext ⟨a, ha⟩
  rw [subtypeDomain_apply, mapDomain_of_notMem_range _ _ (by
    rintro ⟨b, rfl⟩
    exact Set.disjoint_left.1 hst b.property ha), zero_apply]

/-- Restricting a finitely supported function to a predicate `p` and pushing it forward along the
inclusion keeps the part of the function on `p`. -/
@[simp]
theorem mapDomain_subtypeDomain_eq_filter {α M : Type*} [AddCommMonoid M] (p : α → Prop)
    [DecidablePred p] (f : α →₀ M) : (f.subtypeDomain p).mapDomain Subtype.val = f.filter p := by
  ext a
  by_cases ha : p a
  · simpa [ha] using mapDomain_apply_of_injective Subtype.val_injective (f.subtypeDomain p) ⟨a, ha⟩
  · rw [filter_apply_neg _ _ ha, mapDomain_of_notMem_range _ _ (by simpa using ha)]

/-- A finitely supported function is the push-forward along the inclusion of its restriction to a
set `s` if and only if it is supported on `s`. -/
theorem mapDomain_subtypeDomain_eq_self_iff {α M : Type*} [AddCommMonoid M] {s : Set α}
    {f : α →₀ M} : (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f ↔ ↑f.support ⊆ s := by
  classical
  rw [mapDomain_subtypeDomain_eq_filter, filter_eq_self_iff]
  exact ⟨fun h _ ha ↦ h _ (mem_support_iff.1 ha), fun h _ ha ↦ h (mem_support_iff.2 ha)⟩

/-- Restricting to a predicate containing the support and pushing forward along its inclusion
recovers the original finitely supported function. -/
theorem mapDomain_subtypeDomain_of_support_subset {α M : Type*} [AddCommMonoid M]
    (f : α →₀ M) (p : α → Prop) (hp : ∀ a ∈ f.support, p a) :
    (f.subtypeDomain p).mapDomain Subtype.val = f := by
  simpa only [← Set.eq_mem_ofPred p] using
    (mapDomain_subtypeDomain_eq_self_iff (s := {a | p a})).mpr hp

/-- Restricting a finitely supported function to a predicate containing its support preserves
its degree. -/
theorem degree_subtypeDomain_of_support_subset {α M : Type*} [AddCommMonoid M]
    (f : α →₀ M) (p : α → Prop) (hp : ∀ a ∈ f.support, p a) :
    (f.subtypeDomain p).degree = f.degree := by
  rw [← degree_mapDomain Subtype.val, mapDomain_subtypeDomain_of_support_subset f p hp]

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

/-- A finitely supported function vanishing on a set `t` is the sum of the push-forwards along the
inclusions of its restrictions to the complement of `s ∪ t` and to `s`. -/
theorem mapDomain_subtypeDomain_compl_union_add_mapDomain_subtypeDomain {α M : Type*}
    [AddCommMonoid M] {s t : Set α} {f : α →₀ M} (hf : f.subtypeDomain (· ∈ t) = 0) :
    (f.subtypeDomain (· ∈ (s ∪ t)ᶜ)).mapDomain Subtype.val +
      (f.subtypeDomain (· ∈ s)).mapDomain Subtype.val = f := by
  classical
  ext i
  rw [add_apply, mapDomain_subtypeDomain_eq_filter, mapDomain_subtypeDomain_eq_filter]
  by_cases his : i ∈ s
  · simp [his]
  by_cases hit : i ∈ t
  · have hfi : f i = 0 := by simpa using congr($hf ⟨i, hit⟩)
    simp [his, hit, hfi]
  · simp [his, hit]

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

/-- Pushing a finitely supported function forward along `f` does not increase a sum whose summand
`h b` is subadditive and nonnegative at `0`: each pushed-forward coefficient is the sum of the
original coefficients over its fiber. This is the subadditive counterpart of
`Finsupp.sum_mapDomain_index`. -/
theorem sum_mapDomain_index_le {α β M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Preorder N]
    [IsOrderedAddMonoid N] {f : α → β} {h : β → M → N} (h_zero : ∀ b, 0 ≤ h b 0)
    (h_add : ∀ b m₁ m₂, h b (m₁ + m₂) ≤ h b m₁ + h b m₂) (c : α →₀ M) :
    (c.mapDomain f).sum h ≤ c.sum fun a m ↦ h (f a) m := by
  classical
  refine (Finset.sum_le_sum_of_subset_of_nonneg mapDomain_support fun b _ hb ↦ ?_).trans ?_
  · rw [notMem_support_iff.1 hb]
    exact h_zero b
  rw [Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to fun a ha ↦ Finset.mem_image_of_mem f ha]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.1 hb
  calc h (f a₀) (c.mapDomain f (f a₀)) = h (f a₀) (∑ a ∈ c.support with f a = f a₀, c a) := by
        rw [mapDomain_apply_eq_sum]
    _ ≤ ∑ a ∈ c.support with f a = f a₀, h (f a₀) (c a) :=
        Finset.le_sum_nonempty_of_subadditive (h (f a₀)) (h_add (f a₀)) ⟨a₀, by simp [ha₀]⟩ _
    _ = ∑ a ∈ c.support with f a = f a₀, h (f a) (c a) :=
        Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.1 ha).2]

/-- The push-forward of a finitely supported function along a monotone map out of a linear order is
supported on a chain: its support lies in the range of the map. -/
theorem isChain_support_mapDomain {α β M : Type*} [LinearOrder α] [Preorder β] [AddCommMonoid M]
    {f : α → β} (hf : Monotone f) (v : α →₀ M) :
    IsChain (· ≤ ·) ((v.mapDomain f).support : Set β) := by
  classical
  refine hf.isChain_range.mono fun b hb ↦ ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support (Finset.mem_coe.1 hb))
  exact Set.mem_range_self a

/-- Summing an additive function over the push-forward along `x` of the finitely supported
function on a finite type with values `α` is summing over the indices, provided the summand
`g b` is additive and satisfies `g b 0 = 0`. -/
theorem sum_mapDomain_equivFunOnFinite_symm {ι β M N : Type*} [Fintype ι] [AddCommMonoid M]
    [AddCommMonoid N] (α : ι → M) (x : ι → β) {g : β → M → N} (hg0 : ∀ b, g b 0 = 0)
    (hgadd : ∀ b m₁ m₂, g b (m₁ + m₂) = g b m₁ + g b m₂) :
    ((equivFunOnFinite.symm α).mapDomain x).sum g = ∑ i, g (x i) (α i) := by
  rw [sum_mapDomain_index hg0 hgadd, sum_fintype _ _ fun i ↦ hg0 _]
  simp only [coe_equivFunOnFinite_symm]

/-- The quadratic form of `K` on the push-forward along `x` of a family `α` on a finite type is
`∑ᵢ ∑ⱼ αᵢ K(xᵢ, xⱼ) αⱼ`. -/
theorem sum_sum_mapDomain_equivFunOnFinite_symm {ι β R : Type*} [Fintype ι]
    [NonUnitalNonAssocSemiring R] (α : ι → R) (x : ι → β) (K : β → β → R) :
    (((equivFunOnFinite.symm α).mapDomain x).sum fun z a ↦
      ((equivFunOnFinite.symm α).mapDomain x).sum fun w b ↦ a * K z w * b) =
      ∑ i, ∑ j, α i * K (x i) (x j) * α j := by
  rw [sum_mapDomain_equivFunOnFinite_symm α x (by simp)
    fun _ _ _ ↦ by simp only [add_mul, sum_add]]
  exact Finset.sum_congr rfl fun i _ ↦ sum_mapDomain_equivFunOnFinite_symm α x
    (g := fun w b ↦ α i * K (x i) w * b) (by simp) fun _ _ _ ↦ mul_add _ _ _

end Finsupp
