/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Negation, translation and the ends of a subset of an ordered group

For a subset `s` of a linearly ordered additive group, the filter `map (↑) atBot` of `atBot` on
the subtype `s` describes the approach to the left end of `s` within `s`; for `s = (a, b)` in `ℝ`
it is `x → a+`. Negation reverses the order, so it maps this filter to the approach
`map (↑) atTop` to the right end of `-s` within `-s` (`TauCeti.map_neg_map_val_atBot`); for
`s = (a, b)` this is `t → (-a)-`. In particular negation tends from each of these filters to the
other (`TauCeti.tendsto_neg_map_val_atBot` and `TauCeti.tendsto_neg_map_val_atTop`). This reduces
statements at the left end of an interval to statements at its right end.

Translations fix the ends of an ordered additive group and of its nonnegative part:
`map (· + k) atBot = atBot` (`TauCeti.map_add_atBot_eq`, the dual of Mathlib's
`Filter.map_add_atTop_eq`), and `map (· + k) atTop = atTop` on `AddSubmonoid.nonneg α` for
`0 ≤ k` (`TauCeti.map_add_atTop_nonneg_eq`). So `atBot` on `ℝ` and `ℤ` and `atTop` on the
nonnegative reals are invariant under translation and every one of their sets is, up to a set of
the filter, the translate of another: the two conditions under which limit sets of flows and
semiflows are invariant and carried onto themselves. Counting down from an integer in natural steps
runs to the left end of `ℤ` (`TauCeti.map_sub_natCast_atTop_eq`), which turns limits at `-∞` of
sequences indexed by `ℤ` into limits of sequences indexed by `ℕ`; at `+∞` the same is done by
counting up from an integer (`TauCeti.tendsto_natCast_add_atTop_iff`). A property of integers that
holds somewhere, but not far to the left, begins to hold at some integer
(`Int.exists_and_not_sub_one`). In every Archimedean ordered
ring the intervals `(-∞, -n)`, for natural numbers `n`, form a basis of the left end
(`TauCeti.atBot_basis_Iio_neg_natCast`).
-/

public section

open Set Filter

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Negation maps the image of `atBot` on the subtype `s` (the approach to the left end of `s`
within `s`) to the image of `atTop` on the subtype `-s` (the approach to the right end of `-s`
within `-s`). -/
theorem map_neg_map_val_atBot (s : Set α) :
    map Neg.neg (map ((↑) : s → α) atBot) = map ((↑) : (Neg.neg ⁻¹' s : Set α) → α) atTop := by
  rcases isEmpty_or_nonempty s with hs0 | hne
  · have : IsEmpty (Neg.neg ⁻¹' s : Set α) := ⟨fun t ↦ hs0.false ⟨-t, t.property⟩⟩
    rw [filter_eq_bot_of_isEmpty (atBot : Filter s),
      filter_eq_bot_of_isEmpty (atTop : Filter (Neg.neg ⁻¹' s : Set α)), map_bot, map_bot,
      map_bot]
  obtain ⟨x₀⟩ := hne
  have : Nonempty s := ⟨x₀⟩
  have : Nonempty (Neg.neg ⁻¹' s : Set α) := ⟨⟨-x₀, by simp⟩⟩
  ext u
  simp only [mem_map, mem_atBot_sets, mem_atTop_sets, mem_preimage]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨-a, by simp⟩, fun b hb ↦ ?_⟩
    simpa using ha ⟨-b, b.property⟩ (Subtype.coe_le_coe.1 (neg_le.1 (Subtype.coe_le_coe.2 hb)))
  · rintro ⟨a, ha⟩
    refine ⟨⟨-a, a.property⟩, fun b hb ↦ ?_⟩
    simpa using ha ⟨-b, by simp⟩ (Subtype.coe_le_coe.1 (le_neg.2 (Subtype.coe_le_coe.2 hb)))

/-- Negation tends from the image of `atBot` on the subtype `s` to the image of `atTop` on the
subtype `-s`. -/
theorem tendsto_neg_map_val_atBot (s : Set α) :
    Tendsto Neg.neg (map ((↑) : s → α) atBot) (map ((↑) : (Neg.neg ⁻¹' s : Set α) → α) atTop) :=
  (map_neg_map_val_atBot s).le

/-- Negation tends from the image of `atTop` on the subtype `-s` back to the image of `atBot` on
the subtype `s`. -/
theorem tendsto_neg_map_val_atTop (s : Set α) :
    Tendsto Neg.neg (map ((↑) : (Neg.neg ⁻¹' s : Set α) → α) atTop) (map ((↑) : s → α) atBot) := by
  rw [Tendsto, ← map_neg_map_val_atBot, map_map, neg_involutive.comp_self, map_id]

/-- Translation by any element fixes the filter `atBot` of a codirected ordered additive group.
This is the dual of Mathlib's `Filter.map_add_atTop_eq`. -/
theorem map_add_atBot_eq {β : Type*} [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    [IsCodirectedOrder β] (k : β) : map (fun a ↦ a + k) atBot = atBot :=
  map_add_atTop_eq (α := βᵒᵈ) k

/-- Counting down from an integer `n` in natural steps runs to the left end of `ℤ`: the image of
`atTop` under `i ↦ n - i` is `atBot`. So a limit as `j → -∞` along `ℤ` is the limit of the
sequence `i ↦ u (n - i)` indexed by `ℕ`. -/
theorem map_sub_natCast_atTop_eq (n : ℤ) : map (fun i : ℕ ↦ n - i) atTop = atBot := by
  have h : (fun i : ℕ ↦ n - i) = (fun k ↦ k + n) ∘ Neg.neg ∘ ((↑) : ℕ → ℤ) := by
    ext i
    simp [neg_add_eq_sub]
  rw [h, ← map_map, ← map_map, Nat.map_cast_int_atTop, map_neg_atTop, map_add_atBot_eq]

/-- In an Archimedean ordered ring, the open intervals `(-∞, -n)` for natural numbers `n` form a
basis of `atBot`. -/
theorem atBot_basis_Iio_neg_natCast {R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    [Archimedean R] : (atBot : Filter R).HasBasis (fun _ : ℕ ↦ True) fun n ↦ Iio (-(n : R)) :=
  atBot_basis_Iio.to_hasBasis
    (fun a _ ↦ (exists_nat_ge (-a)).imp fun _ hn ↦ ⟨trivial, Iio_subset_Iio (neg_le.1 hn)⟩)
    fun n _ ↦ ⟨-n, trivial, subset_rfl⟩

/-- A sequence `x` indexed by `ℤ` converges as `j → +∞` if and only if its values `x (n + k)` at
the times `n + k`, `n : ℕ`, converge as `n → ∞`, to the same limit. -/
theorem tendsto_natCast_add_atTop_iff {β : Type*} {x : ℤ → β} {l : Filter β} (k : ℤ) :
    Tendsto (fun n : ℕ ↦ x (n + k)) atTop l ↔ Tendsto x atTop l := by
  rw [← map_add_atTop_eq k, ← Nat.map_cast_int_atTop, map_map, tendsto_map'_iff]
  rfl

/-- Translation by a nonnegative element fixes the filter `atTop` on the nonnegative elements of a
linearly ordered additive group, such as the times `AddSubmonoid.nonneg ℝ` of a semiflow. -/
theorem map_add_atTop_nonneg_eq (k : AddSubmonoid.nonneg α) :
    map (fun a ↦ a + k) (atTop : Filter (AddSubmonoid.nonneg α)) = atTop :=
  map_atTop_eq_of_gc (fun c ↦ ⟨max ((c : α) - k) 0, le_max_right _ _⟩) k
    add_left_mono
    (fun a c hkc ↦ by
      simp [← Subtype.coe_le_coe, max_eq_left (sub_nonneg.2 (Subtype.coe_le_coe.2 hkc)),
        le_sub_iff_add_le])
    (fun c hkc ↦ by
      simp [← Subtype.coe_le_coe, max_eq_left (sub_nonneg.2 (Subtype.coe_le_coe.2 hkc))])

end TauCeti

/-- If a property of integers holds for some integer but fails for `-n` when `n : ℕ` is large, then
it holds for some `m` and fails for `m - 1`. -/
theorem Int.exists_and_not_sub_one {P : ℤ → Prop} (h : ∃ n, P n)
    (hneg : ∀ᶠ n : ℕ in atTop, ¬P (-n)) : ∃ m, P m ∧ ¬P (m - 1) := by
  by_contra! hP
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk, hkn⟩ := (hneg.and (eventually_ge_atTop (-n).toNat)).exists
  exact hk (Int.leInductionDown (motive := fun m _ ↦ P m) hn (fun m _ ↦ hP m) _ (by lia))
