/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CoordTensor.Crossing.Basic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import TauCeti.Data.Rat.Dyadic

/-!
# Exact rational resolutions of the crossing tensor

An exact rational resolution of the crossing tensor writes it exactly as a sum `∑ l, c l • τ l` of
square terms `τ l` with integral tables, with rational coefficients `c l`
(`TauCeti.HasExactCrossingResolution`). Such a resolution with heights linear in `w` gives the
two-error crossing rule, at no cost in the number of terms or in the load.

Write `c = 2 ^ (-b) m / q` with `q` odd, and replace `c • τ` by `2 ^ (-b) (m q') • τ`, where `q'` is
an inverse of `q` modulo `2 ^ (P + b)` with `0 ≤ q' < 2 ^ (P + b)`. The integer `m q'` is absorbed
into the first table of `τ`. Each replaced coefficient differs from `c` by `2 ^ P` times a rational
number with odd denominator, so the crossing tensor differs from the new sum by `2 ^ P` times a
tensor with odd denominators. That difference is also a dyadic rational, being the crossing
tensor minus a sum of integers divided by powers of `2`. A rational number with an odd and a
power-of-two denominator is an integer, so the new sum is `P`-close to the crossing tensor, with
no small error at all. If the numerators, the denominators and the tables are bounded by `2 ^ H`,
the new tables are bounded by `2 ^ (3 H + P)`.

## Main definitions

* `TauCeti.HasExactCrossingResolution`: the crossing tensor is a sum of at most `N` square terms of
  height `H` and load at most `L` with rational coefficients whose numerators and denominators are
  at most `2 ^ H`.

## Main results

* `TauCeti.HasExactCrossingResolution.mono`: exact resolutions survive a larger height, a larger
  load and more terms.
* `TauCeti.HasExactCrossingResolution.hasCloseCrossingResolution`: an exact rational resolution of
  height `H` gives a resolution that is `P`-close, of height `3 H + P`, with the same load and
  number of terms.
* `TauCeti.twoErrorCrossingRule_of_hasExactCrossingResolution`: if for every `D ≥ 1` the crossing
  tensors `X_w` have, for all large `w`, exact rational resolutions with at most `2 ^ ⌊w / D⌋` terms
  of load at most `w` and of height linear in `w`, then the two-error crossing rule holds.
-/

public section

open Filter

namespace TauCeti

variable {X : Type*} [DecidableEq X]

/-- The crossing tensor on the index type `X` is exactly a sum `∑ l, c l • τ l` of at most `N`
square terms `τ l` of height `H` and load at most `L`, with rational coefficients `c l` whose
numerators and denominators are at most `2 ^ H` in absolute value. -/
def HasExactCrossingResolution (X : Type*) [DecidableEq X] (H L N : ℕ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℚ) (τ : Fin m → SquareTerm ℤ X), m ≤ N ∧
    (∀ l, |(c l).num| ≤ 2 ^ H ∧ (c l).den ≤ 2 ^ H ∧ (τ l).IsOfHeight H ∧ (τ l).load ≤ L) ∧
    ∀ x : Fin 4 → X, (crossingCoeff x : ℚ) = ∑ l, c l * (τ l).coeff x

theorem hasExactCrossingResolution_iff {H L N : ℕ} :
    HasExactCrossingResolution X H L N ↔
      ∃ (m : ℕ) (c : Fin m → ℚ) (τ : Fin m → SquareTerm ℤ X), m ≤ N ∧
        (∀ l, |(c l).num| ≤ 2 ^ H ∧ (c l).den ≤ 2 ^ H ∧ (τ l).IsOfHeight H ∧ (τ l).load ≤ L) ∧
        ∀ x : Fin 4 → X, (crossingCoeff x : ℚ) = ∑ l, c l * (τ l).coeff x :=
  Iff.rfl

/-- An exact rational resolution of the crossing tensor survives a larger height, a larger load
and a larger number of terms. -/
theorem HasExactCrossingResolution.mono {H L N H' L' N' : ℕ}
    (h : HasExactCrossingResolution X H L N) (hH : H ≤ H') (hL : L ≤ L') (hN : N ≤ N') :
    HasExactCrossingResolution X H' L' N' := by
  obtain ⟨m, c, τ, hm, hτ, hx⟩ := h
  have h2 : (2 : ℕ) ^ H ≤ 2 ^ H' := Nat.pow_le_pow_right two_pos hH
  refine ⟨m, c, τ, hm.trans hN, fun l => ?_, hx⟩
  obtain ⟨hnum, hden, hh, hl⟩ := hτ l
  exact ⟨hnum.trans (by exact_mod_cast h2), hden.trans h2, hh.mono hH, hl.trans hL⟩

/-- One term of the passage from an exact rational resolution to a two-error one: if `c` has
denominator `2 ^ b * q` and `q * q' - 1 = 2 ^ (P + b) * k`, then replacing `c * T` by
`2 ^ (-b) * (num c * q' * T)` changes it by `2 ^ P * (-(num c * k * T) / q)`. -/
private theorem mul_sub_two_zpow_mul_eq {P : ℕ} {c : ℚ} {T : ℤ} {b q : ℕ} {q' k : ℤ}
    (hden : c.den = 2 ^ b * q) (hk : (q : ℤ) * q' - 1 = 2 ^ (P + b) * k) :
    c * T - (2 : ℚ) ^ (-(b : ℤ)) * ((c.num * q' * T : ℤ) : ℚ) =
      2 ^ P * (((-(c.num * k * T) : ℤ) : ℚ) / ((q : ℤ) : ℚ)) := by
  have hc : c = (c.num : ℚ) / ((2 : ℚ) ^ b * q) := by
    conv_lhs => rw [← Rat.num_div_den c]
    rw [hden]
    push_cast
    ring
  have hkl : ((q : ℤ) : ℚ) * q' - 1 = 2 ^ (P + b) * k := by exact_mod_cast hk
  have hq0 : (q : ℚ) ≠ 0 := by
    have h := c.den_ne_zero
    rw [hden] at h
    exact_mod_cast right_ne_zero_of_mul h
  generalize c.num = n at hc ⊢
  rw [hc, zpow_neg, zpow_natCast]
  push_cast at hkl ⊢
  field_simp
  linear_combination (-(n : ℚ) * T) * hkl

/-- The closeness step of the passage from an exact rational resolution to a two-error one, at one
coordinate. Let the integer `y` be `∑ l, c l * T l` with integers `T l` and rationals `c l` of
denominators `2 ^ b l * q l`, and let `q' l` invert `q l` modulo `2 ^ (P + b l)`. Then `y` is
`P`-close to `∑ l, 2 ^ (-b l) * (num (c l) * q' l * T l)`. For `P ≥ 1` there is no small error:
each `q l` is odd, and the difference is `2 ^ P` times a rational number with an odd denominator
that is also dyadic, hence an integer. -/
private theorem isPClose_sum_two_zpow_of_eq_sum {m P : ℕ} {y : ℤ} {c : Fin m → ℚ}
    {T : Fin m → ℤ} {b q : Fin m → ℕ} {q' k : Fin m → ℤ}
    (hden : ∀ l, (c l).den = 2 ^ b l * q l) (hk : ∀ l, (q l : ℤ) * q' l - 1 = 2 ^ (P + b l) * k l)
    (hy : (y : ℚ) = ∑ l, c l * T l) :
    IsPClose P y (∑ l, (2 : ℂ) ^ (-(b l : ℤ)) * (((c l).num * q' l * T l : ℤ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · exact isPClose_zero _ _
  -- Each `q l` is odd, since `q l * q' l` is `1` modulo the even number `2 ^ (P + b l)`.
  have hq (l : Fin m) : Odd (q l) := by
    have h : Odd ((q l : ℤ) * q' l) := by
      rw [show (q l : ℤ) * q' l = 2 ^ (P + b l) * k l + 1 by linear_combination hk l]
      exact ((Int.even_pow.2 ⟨even_two, by omega⟩).mul_right _).add_one
    exact (Int.odd_natCast _).1 (Int.odd_mul.1 h).1
  -- The difference is `2 ^ P * z` for a rational `z`.
  set z : ℚ := ∑ l, (-((c l).num * k l * T l) : ℤ) / ((q l : ℤ) : ℚ) with hz
  have hdiff : (y : ℚ) - ∑ l, (2 : ℚ) ^ (-(b l : ℤ)) * (((c l).num * q' l * T l : ℤ) : ℚ) =
      2 ^ P * z := by
    rw [hy, hz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => mul_sub_two_zpow_mul_eq (hden l) (hk l)
  -- `z` has an odd denominator, as a sum of fractions with odd denominators.
  have hodd : Odd z.den := by
    refine Nat.coprime_two_right.1 ((Nat.coprime_prod_left_iff.2 fun l _ =>
      Nat.coprime_two_right.2 ?_).coprime_dvd_left (Finset.Rat.den_sum_dvd_prod_den _ _))
    rw [← Rat.divInt_eq_div]
    exact (hq l).of_dvd_nat (Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _))
  -- `z` is dyadic, as `2 ^ (-P)` times an integer minus a sum of dyadic numbers.
  have hdyadic : (z : ℝ).IsDyadic := by
    have hzR : (z : ℝ) = ((y : ℝ) -
        ∑ l, (2 : ℝ) ^ (-(b l : ℤ)) * (((c l).num * q' l * T l : ℤ) : ℝ)) / 2 ^ P := by
      have hR := congrArg (fun r : ℚ => (r : ℝ)) hdiff
      rw [eq_div_iff (by positivity)]
      push_cast at hR ⊢
      linarith
    rw [hzR]
    exact ((Real.isDyadic_intCast _).sub (Finset.sum_induction _ Real.IsDyadic
      (fun _ _ => Real.IsDyadic.add) Real.isDyadic_zero fun l _ =>
        (Real.isDyadic_intCast _).two_zpow_mul _)).div_two_pow P
  -- So `z` is an integer, and the difference is `2 ^ P` times a Gaussian integer.
  have hzint : (z.num : ℚ) = z :=
    (Rat.den_eq_one_iff z).1 (Rat.den_eq_one_of_isDyadic_cast_of_odd_den hdyadic hodd)
  refine isPClose_iff.2 ⟨(z.num : GaussianInt), 0, ?_, by simp⟩
  have hC := congrArg (fun r : ℚ => (r : ℂ)) hdiff
  have hz' : ((z.num : ℤ) : ℂ) = ((z : ℚ) : ℂ) := by rw [← Rat.cast_intCast, hzint]
  rw [add_zero, map_intCast, hz']
  push_cast at hC ⊢
  exact hC

/-- An exact rational resolution of the crossing tensor whose numerators, denominators and tables
are bounded by `2 ^ H` gives, for every precision `P`, a resolution that is `P`-close, with the
same load and number of terms, of height `3 H + P`. -/
theorem HasExactCrossingResolution.hasCloseCrossingResolution {H L N : ℕ}
    (h : HasExactCrossingResolution X H L N) (P : ℕ) :
    HasCloseCrossingResolution X P (3 * H + P) L N := by
  obtain ⟨m, c, τ, hm, hτ, hx⟩ := h
  -- Write each denominator as `2 ^ b * q` with `q` odd, and invert `q` modulo `2 ^ (P + b)` by
  -- some `0 ≤ q' < 2 ^ (P + b)`.
  have hinv (l : Fin m) : ∃ (b q : ℕ) (q' k : ℤ), Odd q ∧ (c l).den = 2 ^ b * q ∧ 0 ≤ q' ∧
      q' < 2 ^ (P + b) ∧ (q : ℤ) * q' - 1 = 2 ^ (P + b) * k := by
    obtain ⟨b, q, hq, hden⟩ := Nat.exists_eq_two_pow_mul_odd (c l).den_ne_zero
    obtain ⟨y, hy, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime 1
      ((Nat.coprime_two_right.2 hq).pow_right (P + b)) (by positivity)
    obtain ⟨k, hk⟩ := (Int.natCast_modEq_iff.2 hmod.symm).dvd
    push_cast at hk
    exact ⟨b, q, y, k, hq, hden, y.cast_nonneg, by exact_mod_cast hy, hk⟩
  choose b q q' k hq hden hq'0 hq'lt hk using hinv
  -- The power of `2` in each denominator is at most `2 ^ H`.
  have hb (l : Fin m) : b l ≤ H := by
    have h1 : 2 ^ b l ≤ 2 ^ H :=
      (Nat.le_mul_of_pos_right _ (hq l).pos).trans ((hden l).symm.le.trans (hτ l).2.1)
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 h1
  rw [hasCloseCrossingResolution_iff]
  refine ⟨m, fun l => -(b l : ℤ), fun l => ((c l).num * q' l) • τ l, hm, fun l => ?_,
    fun x => ?_⟩
  · obtain ⟨hnum, -, hheight, hload⟩ := hτ l
    have hbH := hb l
    have hbl : b l ≤ 3 * H + P := by omega
    refine ⟨by rw [abs_neg, Nat.abs_cast]; exact_mod_cast hbl, ?_,
      by rw [SquareTerm.load_smul]; exact hload⟩
    -- The new first table is bounded by `2 ^ H * 2 ^ (P + H) * 2 ^ H`.
    have hcq : |(c l).num * q' l| ≤ 2 ^ (H + (P + H)) := by
      rw [abs_mul, abs_of_nonneg (hq'0 l), pow_add]
      exact mul_le_mul hnum ((hq'lt l).le.trans (pow_le_pow_right₀ one_le_two (by omega)))
        (hq'0 l) (by positivity)
    exact (hheight.smul hcq).mono (by omega)
  · simp only [SquareTerm.coeff_smul]
    have := isPClose_sum_two_zpow_of_eq_sum (T := fun l => (τ l).coeff x) hden hk (hx x)
    push_cast at this ⊢
    exact this

/-- If for every `D ≥ 1` there is an integer `C₀` such that, for all large `w`, the crossing tensor
`X_w` is exactly a sum of at most `2 ^ ⌊w / D⌋` square terms of height `C₀ w` and load at most `w`
with rational coefficients whose numerators and denominators are at most `2 ^ (C₀ w)`, then the
two-error crossing rule holds, with `C = 3 C₀ + A`. -/
theorem twoErrorCrossingRule_of_hasExactCrossingResolution
    (h : ∀ D : ℕ, 1 ≤ D → ∃ C₀ : ℕ, ∀ᶠ w : ℕ in atTop,
      HasExactCrossingResolution (Fin w → Fin 2) (C₀ * w) w (2 ^ (w / D))) :
    TwoErrorCrossingRule := by
  rw [twoErrorCrossingRule_iff]
  intro A D hD
  obtain ⟨C₀, hC₀⟩ := h D hD
  refine ⟨3 * C₀ + A, hC₀.mono fun w hw => ?_⟩
  rw [add_mul, mul_assoc]
  exact hw.hasCloseCrossingResolution (A * w)

end TauCeti
