/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Crossing.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Exact rational resolutions of the crossing tensor

An exact rational resolution of the crossing tensor writes each of its coordinates exactly as a
sum `∑ l, c l * (τ l).coeff x` of the coordinates of square terms `τ l` with integral tables, with
rational coefficients `c l` (`TauCeti.HasExactCrossingResolution`). Such a resolution with heights
linear in `w` gives the two-error crossing rule, at no cost in the number of terms or in the load.

Write `c = 2 ^ (-b) m / q` with `q` odd, and replace the coefficient `c` by `2 ^ (-b) (m q')`,
where `q'` is an inverse of `q` modulo `2 ^ (P + b)` with `0 ≤ q' < 2 ^ (P + b)`. The integer
`m q'` is absorbed into the first table of `τ`, which multiplies the bound on the tables by
`2 ^ (2 H + P)`, and the new sum is `P`-close to the crossing tensor by
`TauCeti.isPClose_sum_two_zpow_of_eq_sum`.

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

/-- Every coordinate of the crossing tensor on the index type `X` is exactly the sum
`∑ l, c l * (τ l).coeff x` of the coordinates of at most `N` square terms `τ l` of height `H` and
load at most `L`, with rational coefficients `c l` whose numerators and denominators are at most
`2 ^ H` in absolute value. -/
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
    have := isPClose_sum_two_zpow_of_eq_sum (T := fun l => (τ l).coeff x)
      (fun l _ => hden l) (fun l _ => hk l) (hx x)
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
