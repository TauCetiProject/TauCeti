/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Analysis.SpecialFunctions.Exp.ScaleComparison
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.NumberTheory.ThetaLift.GainLoss

/-!
# Summing the local losses in the Frobenius gain comparison

The gain comparison charges three local errors: an extra cost from primes below the
intermediate cutoff, a rounded logarithm per top, and a floor cost per lift that is
not multiplied by the number of tops. The all-prime costs fit within `b = exp (x ^ ε)`:
the cutoff is at most a polynomial times `exp (x ^ (ε / 3))`, and the remaining factors
in the costs are polynomially bounded. Thus an `O(b)` budget for the extra cost suffices
for the total local loss to be `O(b)` per top and per lift.

The loss decomposition is that of Levent Alpöge's
`Formalism.RankGapBounds.WeightedMeanData.Data.LoP` in
[`MeanBoundSecondForm.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/RankGapBounds/MeanBoundSecondForm.lean
-/

public section

open Asymptotics Filter Finset Real

namespace TauCeti

/-- The two costs extending to the full prime cutoff share a single budget of `b`. -/
private theorem eventually_thetaChain_rounding_add_floor_budget_le {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let b := exp (x ^ ε)
      let a := x * b
      ∀ {X L : ℝ} {f N : ℕ},
        0 ≤ X → X ≤ x ^ D * exp (x ^ (ε / 3)) → 0 ≤ L → L ≤ x ^ D →
        (f : ℝ) ≤ x ^ D → (N : ℝ) ≤ x ^ D →
        X * (L * log (2 * a) + f * (N ^ 2 * log (2 * a) + log (2 * a) ^ 2)) ≤ b := by
  let d := max D (1 + ε)
  have hsmall := ((isLittleO_rpow_mul_exp_rpow_atTop (5 * d) hε
    (by linarith : ε / 3 < ε)).const_mul_left (15 : ℝ)).eventuallyLE
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with x hsmall hx
  intro b a X L f N hX₀ hX hL₀ hL hf hN
  let u := x ^ d
  have hu : 1 ≤ u := one_le_rpow hx (by linarith [le_max_right D (1 + ε)])
  have hD : x ^ D ≤ u := rpow_le_rpow_of_exponent_le hx (le_max_left ..)
  have hlog : log (2 * a) ≤ 3 * u := (log_two_mul_mul_exp_rpow_le hε.le hx).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx (le_max_right ..)) (by norm_num))
  have hlog₀ : 0 ≤ log (2 * a) := log_nonneg (by
    have hb : 1 ≤ b := one_le_exp (rpow_nonneg (by positivity) _)
    nlinarith only [one_le_mul_of_one_le_of_one_le hx hb])
  have hdom : 15 * u ^ 5 * exp (x ^ (ε / 3)) ≤ b := by
    have hu5 : u ^ 5 = x ^ (5 * d) := by
      simpa only [Nat.cast_ofNat, mul_comm d 5] using
        (rpow_mul_natCast (zero_le_one.trans hx) d 5).symm
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
      abs_of_pos (exp_pos _), ← mul_assoc, ← hu5] at hsmall
  have hu₃ : u ^ 3 ≤ u ^ 5 := pow_le_pow_right₀ hu (by decide)
  calc
    _ ≤ (u * exp (x ^ (ε / 3))) *
        (u * (3 * u) + u * (u ^ 2 * (3 * u) + (3 * u) ^ 2)) := by
      gcongr
      · exact hX.trans (mul_le_mul_of_nonneg_right hD (exp_nonneg _))
      · exact hL.trans hD
      · exact hf.trans hD
      · exact hN.trans hD
    _ = (3 * u ^ 3 + 3 * u ^ 5 + 9 * (u ^ 2 * u ^ 2)) * exp (x ^ (ε / 3)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)).trans hdom
      have hu₄ : u ^ 2 * u ^ 2 ≤ u ^ 5 := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hu (by decide : 2 + 2 ≤ 5)
      linarith only [hu₃, hu₄]

/-- Combine the below-cutoff, per-top and per-lift budgets for the local gain error. -/
private theorem sum_two_log_mul_frobenius_local_loss_le {a X L b B C : ℝ} {P m f N : ℕ}
    (s : Finset ℕ) (short loss : ℕ → ℝ) (ha : 1 ≤ a) (hX : 0 ≤ X)
    (hs : s ⊆ Nat.primesLE ⌊X⌋₊) (hP : 0 < P) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hbudget : X * (L * log (2 * a) + f * (N ^ 2 * log (2 * a) + log (2 * a) ^ 2)) ≤ b) :
    let r := fun p : ℕ ↦ (⌊logb p (2 * a)⌋₊ : ℝ) + 1
    (∑ p ∈ s, log p * short p) ≤ B * b →
    (∀ p ∈ s, loss p ≤ m * (P * (short p + C * L * r p) +
      C * f * (N ^ 2 * r p + r p ^ 2))) →
    ∑ p ∈ s, (2 * log p) * loss p ≤ 2 * (B + 9 * C) * (m * P * b) := by
  intro r hshort hloss
  have hl : 0 ≤ log (2 * a) := log_nonneg (by linarith)
  have hR := sum_log_mul_thetaChainRoundingLoss_le ha hX hs (mul_nonneg hC hL) hC
    (le_refl (X * L * log (2 * a)))
  have hF := sum_log_mul_thetaChainSandwichLoss_le (N := (N : ℝ)) ha hX hs
    (mul_nonneg hC (Nat.cast_nonneg f))
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast hP
  let R := X * L * log (2 * a)
  let F := (f : ℝ) * X * (N ^ 2 * log (2 * a) + log (2 * a) ^ 2)
  have hRF : R + F ≤ b := by
    calc
      R + F = X * (L * log (2 * a) + f * (N ^ 2 * log (2 * a) + log (2 * a) ^ 2)) := by
        dsimp only [R, F]
        ring
      _ ≤ b := hbudget
  calc
    _ ≤ ∑ p ∈ s, (2 * log p) * (m * (P * (short p + C * L * r p) +
        C * f * (N ^ 2 * r p + r p ^ 2))) :=
      sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hloss p hp)
        (mul_nonneg (by norm_num) (log_natCast_nonneg p))
    _ = 2 * m * (P * ((∑ p ∈ s, log p * short p) + ∑ p ∈ s, log p * (C * L * r p)) +
        ∑ p ∈ s, log p * (C * f * (N ^ 2 * r p + r p ^ 2))) := by
      simp only [mul_add, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl fun p _ ↦ ?_
      ring
    _ ≤ 2 * m * (P * (B * b + 3 * C * R) + 9 * C * F) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add hshort hR) (Nat.cast_nonneg P)) ?_) (by positivity)
      convert hF using 1
      dsimp only [F]
      ring
    _ ≤ 2 * m * (P * (B * b + 9 * C * (R + F))) := by
      have hR₀ : 0 ≤ R := by dsimp only [R]; positivity
      have hF₀ : 0 ≤ F := by dsimp only [F]; positivity
      have hround : 3 * C * R ≤ 9 * C * R := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 9) (mul_nonneg hC hR₀)
      have hfloor : 9 * C * F ≤ P * (9 * C * F) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hF₀) hP₁
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hround (Nat.cast_nonneg P), hfloor]
    _ ≤ 2 * m * (P * (B * b + 9 * C * b)) := by gcongr
    _ = _ := by ring

/-- Uniform local-loss budget for the Frobenius Riesz comparison. Here `P` is the positive
number of tops, `m` the number of lifts, `f` the number of places, `N` the final ambient rank,
and `L` the coefficient of the common rounded-log cost before multiplication by `C`.
The extra cost `short` has budget `B * b`. A local loss dominated by these three costs
satisfies the weighted budget with constant `2 * (B + 9 * C)`, for any subset of primes up to
`X`. The large-scale threshold is uniform in the prime set, counts, ranks and cost functions. -/
theorem eventually_sum_two_log_mul_frobenius_local_loss_le {ε : ℝ} (hε : 0 < ε) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      let b := exp (x ^ ε)
      let a := x * b
      ∀ {X L B C : ℝ} {P m f N : ℕ} (s : Finset ℕ) (short loss : ℕ → ℝ),
        X ≤ x ^ D * exp (x ^ (ε / 3)) → s ⊆ Nat.primesLE ⌊X⌋₊ →
        0 < P → 0 ≤ C → L ≤ x ^ D → (f : ℝ) ≤ x ^ D → (N : ℝ) ≤ x ^ D →
        let r := fun p : ℕ ↦ (⌊logb p (2 * a)⌋₊ : ℝ) + 1
        (∑ p ∈ s, log p * short p) ≤ B * b →
        (∀ p ∈ s, loss p ≤ m * (P * (short p + C * L * r p) +
          C * f * (N ^ 2 * r p + r p ^ 2))) →
        ∑ p ∈ s, (2 * log p) * loss p ≤ 2 * (B + 9 * C) * (m * P * b) := by
  filter_upwards [eventually_thetaChain_rounding_add_floor_budget_le hε D,
    eventually_ge_atTop (1 : ℝ)] with x hscale hx
  intro b a X L B C P m f N s short loss hX hs hP hC hL hf hN r hshort hloss
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le hx (one_le_exp (rpow_nonneg (by positivity) _))
  have hs₀ : s ⊆ Nat.primesLE ⌊max X 0⌋₊ :=
    hs.trans (Nat.primesLE_mono (Nat.floor_mono (le_max_left X 0)))
  have hbudget := hscale (le_max_right X 0) (max_le hX (by positivity))
    (le_max_right L 0) (max_le hL (by positivity)) hf hN
  apply sum_two_log_mul_frobenius_local_loss_le s short loss ha (le_max_right X 0) hs₀
    hP hC (le_max_right L 0) hbudget hshort
  intro p hp
  refine (hloss p hp).trans ?_
  gcongr
  exact le_max_left L 0

end TauCeti
