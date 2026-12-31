/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Algebra.Order.BigOperators.Sum.FiniteSet

/-!
# Bounds for finite expectations and averages

Lower and upper bounds for `Finset.expect` (`𝔼`) in a preordered `ℚ≥0`-module whose addition and
nonnegative rational scalar multiplication are monotone (`IsOrderedAddMonoid E` and
`PosSMulMono ℚ≥0 E`), without requiring antisymmetry:

* `TauCeti.expect_nonneg`: the expectation of nonnegative terms over any finset is nonnegative.
* `TauCeti.expect_le`: the expectation over a nonempty finset of terms bounded above by `c` is at
  most `c`.
* `TauCeti.expect_le_of_nonneg`: the expectation over any finset (including empty, where it is `0`)
  of terms bounded above by a nonnegative bound `c` is at most `c`.

In an ordered semifield, `TauCeti.mul_frequency_le_average` bounds a window average below
using the frequency of sites where the summand exceeds or equals a threshold.

In an ordered field:

* `TauCeti.dens_ne_ite_le_expect_sq_sub`: rounding a function `g` to the sign `1` where `g ≥ 0`
  and `-1` elsewhere disagrees with a sign-valued `f` on a fraction of the points at most the mean
  square `𝔼 x, (f x - g x) ^ 2` of `f - g`.
-/

public section

open scoped BigOperators

namespace TauCeti

section Order

variable {ι E : Type*} [AddCommMonoid E] [Preorder E] [IsOrderedAddMonoid E]
  [Module ℚ≥0 E] [PosSMulMono ℚ≥0 E] {s : Finset ι} {f : ι → E} {c : E}

/-- The expectation of nonnegative terms over any finset (including empty) is nonnegative, in any
preordered `ℚ≥0`-module with monotone addition and nonnegative rational scaling (generalizing
Mathlib's `Finset.expect_nonneg` by dropping antisymmetry). -/
theorem expect_nonneg (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ 𝔼 i ∈ s, f i := by
  rw [Finset.expect]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg hf)

/-- The expectation over a nonempty finset of terms bounded above by `c` is at most `c`, in any
preordered `ℚ≥0`-module with monotone addition and nonnegative rational scaling (generalizing
Mathlib's `Finset.expect_le` by dropping antisymmetry). -/
theorem expect_le (hs : s.Nonempty) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rw [Finset.expect]
  have hle := smul_le_smul_of_nonneg_left (a := (s.card : ℚ≥0)⁻¹)
    (Finset.sum_le_card_nsmul s f c hf) (by positivity)
  rwa [← Nat.cast_smul_eq_nsmul ℚ≥0, inv_smul_smul₀ (by exact_mod_cast hs.card_ne_zero)] at hle

/-- The expectation over any finset (including empty, where the expectation is `0`) of terms
bounded above by a nonnegative bound `c` is at most `c`, in any preordered `ℚ≥0`-module with
monotone addition and nonnegative rational scaling. -/
theorem expect_le_of_nonneg (hc : 0 ≤ c) (hf : ∀ i ∈ s, f i ≤ c) : 𝔼 i ∈ s, f i ≤ c := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hc
  · exact expect_le hs hf

end Order

section Field

variable {α K : Type*} [Fintype α] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Finset in
/-- **Rounding to a sign.** Rounding `g` to `1` where `g ≥ 0` and to `-1` elsewhere disagrees with
a sign-valued `f` on a fraction of the points at most the mean square of `f - g`: wherever the
two disagree, `|f x - g x| ≥ 1`. -/
theorem dens_ne_ite_le_expect_sq_sub {f g : α → K} (hf : ∀ x, f x = 1 ∨ f x = -1) :
    (({x | f x ≠ if 0 ≤ g x then 1 else -1} : Finset α).dens : K) ≤ 𝔼 x, (f x - g x) ^ 2 := by
  rw [← expect_indicator_one]
  refine expect_le_expect fun x _ ↦ ?_
  by_cases hx : f x ≠ if 0 ≤ g x then 1 else -1
  · rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply]
    split_ifs at hx with hg <;> rcases hf x with h | h <;> rw [h] at hx ⊢ <;>
      first | exact absurd rfl hx | nlinarith
  · rw [Set.indicator_of_notMem (by simpa using hx)]
    positivity

end Field

section Semifield

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

open scoped Finset in
/-- If `C` accounts for at least a fraction `r` of `S` in a window `D`, and `g` is nonnegative
there and at least `t` wherever `p` holds on `C`, then its average over `S` in the window is at
least `r * t` times the frequency of `p` among the points of `C` in the window. -/
theorem mul_frequency_le_average {I : Type*} {C S : Set I}
    [DecidablePred (· ∈ C)] [DecidablePred (· ∈ S)] (p : I → Prop) [DecidablePred p]
    {D : Finset I} (hCS : ∀ i ∈ D, i ∈ C → i ∈ S) {r t : K} (ht : 0 ≤ t)
    (hr : r * #{i ∈ D | i ∈ S} ≤ #{i ∈ D | i ∈ C})
    {g : I → K} (hg0 : ∀ i ∈ D, i ∈ S → 0 ≤ g i)
    (hg : ∀ i ∈ D, i ∈ C → p i → t ≤ g i) :
    r * t * ((#{i ∈ D | i ∈ C} : K)⁻¹ * #{i ∈ D | i ∈ C ∧ p i}) ≤
      (#{i ∈ D | i ∈ S} : K)⁻¹ * ∑ i ∈ D with i ∈ S, g i := by
  set N : K := (#{i ∈ D | i ∈ S} : K)
  set N₁ : K := (#{i ∈ D | i ∈ C} : K)
  set NA : K := (#{i ∈ D | i ∈ C ∧ p i} : K)
  have hsum : t * NA ≤ ∑ i ∈ D with i ∈ S, g i := by
    have hsub := Finset.monotone_filter_right D
      (p := fun i ↦ i ∈ C ∧ p i) (fun i hi h ↦ hCS i hi h.1)
    have hle := Finset.natCard_nsmul_le_sum_of_subset (Finset.coe_subset.mpr hsub)
      (c := t) (f := g) (fun i hi ↦ by
        obtain ⟨hiD, hiC, hp⟩ := Finset.mem_filter.1 hi
        exact hg i hiD hiC hp)
      (fun i hi _ ↦ hg0 i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2)
    simpa only [NA, Nat.card_coe_set_eq, Set.ncard_coe_finset, nsmul_eq_mul, mul_comm] using hle
  have hfreq : r * (N₁⁻¹ * NA) ≤ N⁻¹ * NA := by
    have hN₁ : 0 ≤ N₁ := Nat.cast_nonneg _
    rcases hN₁.eq_or_lt' with h0 | h0
    · rw [h0, inv_zero, zero_mul, mul_zero]
      positivity
    · have hN : 0 < N := h0.trans_le <| Nat.cast_le.2 <|
        Finset.card_le_card (Finset.monotone_filter_right D hCS)
      rw [← mul_assoc]
      gcongr
      rwa [← div_eq_mul_inv, div_le_iff₀ h0, inv_mul_eq_div, le_div_iff₀ hN]
  calc r * t * (N₁⁻¹ * NA) = t * (r * (N₁⁻¹ * NA)) := by ring
    _ ≤ t * (N⁻¹ * NA) := by gcongr
    _ = N⁻¹ * (t * NA) := by ring
    _ ≤ _ := by gcongr

end Semifield

end TauCeti
