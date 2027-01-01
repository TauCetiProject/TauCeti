/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Nonneg.Ring
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.SpecificLimits.NatPowLe

/-!
# Multiplicative maps that are additive up to a constant factor

Let `f` be a multiplicative map from an ordered commutative semiring to `ℝ` with `f n = n` on
natural numbers. If, on nonnegative elements, `f` is monotone and additive up to a constant factor,
`f (x + y) ≤ κ * max (f x) (f y)`, then `f` is additive on nonnegative elements
(`TauCeti.map_add_of_map_add_le_mul_max`). An example that is not additive on all elements is the
absolute value of `ℝ`, with `κ = 2`.

The proof compares `f (x + y) ^ N` with `(f x + f y) ^ N` through the binomial expansion of
`(x + y) ^ N`, which has `N + 1` terms. Each term lies below `(x + y) ^ N`, which bounds
`(f x + f y) ^ N` by `(N + 1) * f (x + y) ^ N`. Adding the terms in pairs, along a balanced binary
tree of depth `⌊log₂ N⌋ + 1` (`TauCeti.map_sum_le_pow_mul_of_card_le_two_pow`), bounds
`f (x + y) ^ N` by `κ ^ (⌊log₂ N⌋ + 1) * (f x + f y) ^ N`. Both factors grow at most polynomially in
`N`, so they do not survive `N`-th roots as `N → ∞`.

## Main results

* `TauCeti.map_add_map_pow_le`: the lower bound for `f (x + y) ^ N`, with values in any ordered
  semiring.
* `TauCeti.map_add_pow_le`: the upper bound for `f (x + y) ^ N`, with values in any linearly ordered
  semiring.
* `TauCeti.map_add_of_map_add_le_mul_max`: for real values, additivity up to a constant factor
  implies additivity on nonnegative elements.

## References

* OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, preprint dated November 24,
  2026, in the repository [openai/math](https://github.com/openai/math); not peer reviewed.
  Section 2.2, p. 8, proves additivity of the exponential of a price by the binomial blocks of a
  power of a direct sum, the argument used here.
-/

public section

namespace TauCeti

open Finset

variable {S T : Type*} [CommSemiring S] [Semiring T]

/-- **The binomial lower bound.** For a multiplicative `f` from an ordered commutative semiring
to an ordered semiring that is monotone on nonnegative elements, with `f n = n` on natural numbers,
and for `x, y ≥ 0`, `(f x + f y) ^ N ≤ (N + 1) * f (x + y) ^ N`. -/
theorem map_add_map_pow_le [PartialOrder S] [IsOrderedRing S] [PartialOrder T] [IsOrderedRing T]
    {f : S →* T} (hmono : MonotoneOn f (Set.Ici 0)) (hnat : ∀ n : ℕ, f n = n) {x y : S}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) : (f x + f y) ^ N ≤ (N + 1) * f (x + y) ^ N := by
  have hterm (m : ℕ) : 0 ≤ x ^ m * y ^ (N - m) * (N.choose m : S) := by positivity
  calc (f x + f y) ^ N = ∑ m ∈ range (N + 1), f (x ^ m * y ^ (N - m) * N.choose m) := by
        simp only [((Commute.all x y).map f).add_pow, map_mul, map_pow, hnat]
    _ ≤ #(range (N + 1)) • f ((x + y) ^ N) := sum_le_card_nsmul _ _ _ fun m hm =>
        hmono (hterm m) (pow_nonneg (add_nonneg hx hy) N) <| by
          rw [add_pow]
          exact single_le_sum (fun i _ => hterm i) hm
    _ = (N + 1) * f (x + y) ^ N := by simp

/-- **The binomial upper bound.** For a multiplicative `f` from a commutative semiring to a linearly
ordered semiring with `f n = n` on natural numbers and `f (x + y) ≤ κ * max (f x) (f y)`, and for
`x` and `y` at which `f` is nonnegative,
`f (x + y) ^ N ≤ κ ^ (⌊log₂ N⌋ + 1) * (f x + f y) ^ N`. -/
theorem map_add_pow_le [LinearOrder T] [IsOrderedRing T] {f : S →* T} (hnat : ∀ n : ℕ, f n = n)
    {κ : T} (hadd : ∀ x y, f (x + y) ≤ κ * max (f x) (f y)) {x y : S} (hx : 0 ≤ f x)
    (hy : 0 ≤ f y) (N : ℕ) : f (x + y) ^ N ≤ κ ^ (Nat.log 2 N + 1) * (f x + f y) ^ N := by
  have hf0 : f 0 = 0 := by simpa using hnat 0
  have hκ : 0 ≤ κ := zero_le_one.trans (by simpa [hf0] using hadd 1 0)
  rw [← map_pow, add_pow]
  refine map_sum_le_pow_mul_of_card_le_two_pow hκ hadd (hf0.trans_le (by positivity)) ?_
    fun m hm => ?_
  · rw [card_range]
    exact Nat.lt_pow_succ_log_self one_lt_two N
  · simp only [map_mul, map_pow, hnat, ((Commute.all x y).map f).add_pow]
    exact single_le_sum (f := fun i => f x ^ i * f y ^ (N - i) * (N.choose i : T))
      (fun i _ => by positivity) hm

/-- **Additivity up to a constant factor implies additivity.** Let `f` be a multiplicative map from
an ordered commutative semiring to `ℝ`, monotone on nonnegative elements, with `f n = n` on natural
numbers. If `f (x + y) ≤ κ * max (f x) (f y)` for all `x, y ≥ 0`, then `f` is additive on
nonnegative elements. -/
theorem map_add_of_map_add_le_mul_max [PartialOrder S] [IsOrderedRing S] {f : S →* ℝ}
    (hmono : MonotoneOn f (Set.Ici 0)) (hnat : ∀ n : ℕ, f n = n) {κ : ℝ}
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) ≤ κ * max (f x) (f y)) {x y : S} (hx : 0 ≤ x)
    (hy : 0 ≤ y) : f (x + y) = f x + f y := by
  have hf0 : f 0 = 0 := by simpa using hnat 0
  have hf {z : S} (hz : 0 ≤ z) : 0 ≤ f z := hf0.symm.trans_le (hmono Set.self_mem_Ici hz hz)
  have hκ : 0 ≤ κ := zero_le_one.trans (by simpa [hf0] using hadd 1 0 zero_le_one le_rfl)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt κ one_lt_two
  -- The restriction of `f` to the semiring of nonnegative elements, for the upper bound. Its values
  -- are those of `f` by the definition of `Nonneg.coeRingHom`, which has no lemma for its values.
  obtain ⟨g, hg⟩ : ∃ g : Nonneg S →* ℝ, ∀ z, g z = f z :=
    ⟨f.comp (Nonneg.coeRingHom : Nonneg S →+* S).toMonoidHom, fun _ => rfl⟩
  refine le_antisymm ?_ ?_
  · refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := κ) (k := k)
      (add_nonneg (hf hx) (hf hy)) ?_
    filter_upwards [Filter.eventually_ne_atTop 0] with N hN
    have key := map_add_pow_le (f := g) (κ := κ) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (fun n => by rw [hg, Nonneg.coe_natCast, hnat])
      (fun a b => by simpa only [hg, Nonneg.coe_add] using hadd a b a.val_nonneg b.val_nonneg)
      (by simpa only [hg] using hf hx) (by simpa only [hg] using hf hy) N
    simp only [hg, Nonneg.mk_add_mk] at key
    refine key.trans ?_
    have hlog : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN
    rw [pow_succ']
    gcongr ?_ * ?_ * _
    · exact pow_nonneg (add_nonneg (hf hx) (hf hy)) N
    calc κ ^ Nat.log 2 N ≤ ((2 : ℝ) ^ k) ^ Nat.log 2 N := by gcongr
      _ = ((2 : ℝ) ^ Nat.log 2 N) ^ k := pow_right_comm _ _ _
      _ ≤ (N : ℝ) ^ k := by gcongr
  · refine Real.le_of_eventually_pow_le_mul_pow_mul_pow (C := 2) (k := 1) (hf (add_nonneg hx hy)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    refine (map_add_map_pow_le hmono hnat hx hy N).trans ?_
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    gcongr
    · exact pow_nonneg (hf (add_nonneg hx hy)) N
    · linarith

end TauCeti
