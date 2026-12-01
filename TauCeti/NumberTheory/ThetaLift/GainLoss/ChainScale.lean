/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.GainLoss.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The served-prime loss at the chain scale

At the intermediate cutoff `X = exp (x ^ (ε / 3))`, the medium-prime cost `b' / x`
uses the full scale `b = exp (x ^ ε)` when summed against `log p`, because `X * b' = x * b`.
The depth, reciprocal-prime and square-root costs also fit in a constant multiple of
`b`, uniformly in the subset of primes served.

The split into small and medium primes follows L. Alpöge's
`Formalism.MainNotions.AuxBlock8.Pf.G5.PrimeSumNumericFacts` in
[`SecondConstantNonneg.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/SecondConstantNonneg.lean
-/

public section

open Finset Filter Real

namespace TauCeti

private theorem thetaChainDepthCosts_le {x b k Y : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b)
    (hk : x ≤ k) (hY : x ≤ Y) :
    k ^ 2 * Y * (log x * (x * b) / (k ^ 2 * Y ^ 3)) ≤ b ∧
      log x * (x * b) / (k ^ 2 * Y) ≤ b := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hk₀ := hx₀.trans_le hk
  have hY₀ := hx₀.trans_le hY
  have hlog := (log_le_sub_one_of_pos hx₀).trans (sub_le_self x zero_le_one)
  have hnum : log x * (x * b) ≤ b * x ^ 2 := by
    calc
      _ ≤ x * (x * b) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by ring
  constructor
  · calc
      _ = log x * (x * b) / Y ^ 2 := by field_simp
      _ ≤ b := (div_le_iff₀ (by positivity)).mpr (hnum.trans (by gcongr))
  · apply (div_le_iff₀ (by positivity)).mpr
    apply hnum.trans
    have hkY : k ^ 2 ≤ k ^ 2 * Y := le_mul_of_one_le_right (by positivity) (hx.trans hY)
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hx₀.le hk 2).trans hkY) hb

private theorem thetaChainReciprocalCost_le {x b k ε L : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 4) (hk : x ^ 2 ≤ k) (hL' : L ≤ x ^ (2 * ε))
    (hlog : log x ≤ x ^ (1 / 4 : ℝ)) :
    (log x * L * (x * b) / k) * (x ^ (ε / 3) + (log 4 + 4)) ≤ 7 * b := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hk₀ : 0 < k := (pow_pos hx₀ 2).trans_le hk
  have hL : 1 ≤ x ^ (ε / 3) := one_le_rpow hx (by positivity)
  have hC : x ^ (ε / 3) + (log 4 + 4) ≤ 7 * x ^ (ε / 3) := by
    linarith [log_four_le_two]
  have hp : x ^ (1 / 4 : ℝ) * x ^ (2 * ε) * x ^ (ε / 3) ≤ x := by
    rw [← rpow_add hx₀, ← rpow_add hx₀]
    simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx
      (by linarith : 1 / 4 + 2 * ε + ε / 3 ≤ 1))
  have hnum : log x * L ≤ x ^ (1 / 4 : ℝ) * x ^ (2 * ε) :=
    mul_le_mul_of_nonneg_left hL' (log_nonneg hx) |>.trans
      (mul_le_mul_of_nonneg_right hlog (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hk₀]
  calc
    _ = (log x * L) * (x ^ (ε / 3) + (log 4 + 4)) * (x * b) := by ring
    _ ≤ (x ^ (1 / 4 : ℝ) * x ^ (2 * ε)) * (7 * x ^ (ε / 3)) * (x * b) := by
      gcongr
    _ = 7 * (x ^ (1 / 4 : ℝ) * x ^ (2 * ε) * x ^ (ε / 3)) * (x * b) := by ring
    _ ≤ 7 * x * (x * b) := by gcongr
    _ = 7 * b * x ^ 2 := by ring
    _ ≤ _ := by gcongr

private theorem thetaChainMediumCost_le {x b X θ Sc W ε : ℝ} (hx : 1 ≤ x) (hX : 0 < X)
    (hb : 0 ≤ b) (hε : ε ≤ 1 / 4) (hlog : log x ≤ x ^ (1 / 4 : ℝ))
    (hθ : X * θ ≤ b) (hSc : X * Sc ≤ b) (hW : X * W ≤ b / x) :
    X * (x * b / X / x + θ + Sc + W * log x * x ^ (ε / 8)) ≤ 4 * b := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hp : log x * x ^ (ε / 8) ≤ x := calc
    _ ≤ x ^ (1 / 4 : ℝ) * x ^ (ε / 8) := by gcongr
    _ ≤ x := by
      rw [← rpow_add hx₀]
      simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx
        (by linarith : 1 / 4 + ε / 8 ≤ 1))
  have hterm : X * W * log x * x ^ (ε / 8) ≤ b := calc
    _ = (X * W) * (log x * x ^ (ε / 8)) := by ring
    _ ≤ (b / x) * x := mul_le_mul hW hp
      (mul_nonneg (log_nonneg hx) (rpow_nonneg hx₀.le _)) (by positivity)
    _ = b := div_mul_cancel₀ _ hx₀.ne'
  have hbase : X * (x * b / X / x) = b := by field_simp
  linear_combination hθ + hSc + hterm + hbase.le

open scoped Topology in
private theorem eventually_thetaChainLoss_cutoff_bounds {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ log x ≤ x ^ (1 / 4 : ℝ) ∧
      x ^ (A + 2) ≤ exp (x ^ (ε / 3)) ∧ exp (x ^ (ε / 3)) ≤ √(exp (x ^ ε)) := by
  have hε₃ : 0 < ε / 3 := by positivity
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound one_pos
  have hpoly := ((isLittleO_log_rpow_atTop hε₃).const_mul_left (A + 2)).bound one_pos
  filter_upwards [eventually_ge_atTop (2 : ℝ), hlog, hpoly,
    eventually_const_mul_rpow_le_rpow (by linarith : ε / 3 < ε) 2] with x hx hlog hpoly hgap
  have hx₀ : 0 < x := by linarith
  refine ⟨hx, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg (by linarith : 1 ≤ x)), one_mul,
      abs_of_nonneg (rpow_nonneg hx₀.le _)] using hlog
  · rw [rpow_def_of_pos hx₀, mul_comm (log x)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (rpow_nonneg hx₀.le _)] using hpoly))
  · rw [← exp_half, exp_le_exp]
    linarith

-- The small-prime contribution from the orbit parameter uses the polynomial budget for `P * r`.
private theorem thetaChainSmallCost_le {x b X P r A : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b)
    (hX : 0 < X) (hr : P * r ≤ x ^ A) (hpoly : x ^ (A + 2) ≤ X) :
    P * (r * (x * b / X) * log x) ≤ b := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₀ := log_nonneg hx
  have hlog := (log_le_sub_one_of_pos hx₀).trans (sub_le_self x zero_le_one)
  calc
    _ = (P * r) * (x * log x) * b / X := by ring
    _ ≤ x ^ A * (x * x) * b / X := by gcongr
    _ = x ^ (A + 2) * b / X := by rw [rpow_add hx₀, rpow_two, pow_two]
    _ ≤ b := (div_le_iff₀ hX).mpr (by rw [mul_comm b X]; exact mul_le_mul_of_nonneg_right hpoly hb)

-- The auxiliary rank is polynomial, while the thin weight has the extra host-degree divisor.
private theorem thetaChainWidthCost_le {x b X f t A : ℝ} (hx : 2 ≤ x) (hX : 0 < X)
    (hb : 0 ≤ b) (hf : x ^ 2 ≤ f) (ht : t ≤ x ^ A) (hpoly : x ^ (A + 2) ≤ X)
    (hXX : X * X ≤ b) : X * (b / (X * f) + t) ≤ b / x := by
  have hx₀ : 0 < x := by linarith
  have hthin : X * (b / (X * f)) ≤ b / x ^ 2 := by
    rw [← mul_div_assoc, mul_div_mul_left _ _ hX.ne']
    exact div_le_div_of_nonneg_left hb (by positivity) hf
  have ht' : X * t ≤ b / x ^ 2 := (le_div_iff₀ (by positivity)).mpr <| calc
    _ = X * (t * x ^ 2) := by ring
    _ ≤ X * x ^ (A + 2) := by rw [rpow_add hx₀, rpow_two]; gcongr
    _ ≤ X * X := by gcongr
    _ ≤ b := hXX
  rw [mul_add]
  calc
    _ ≤ b / x ^ 2 + b / x ^ 2 := add_le_add hthin ht'
    _ = (b + b) / x ^ 2 := (add_div ..).symm
    _ ≤ b * x / x ^ 2 := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ = b / x := by field_simp

open scoped NNReal Topology in
/-- The extra small- and medium-prime losses, beyond the common rounded logarithmic loss,
sum to at most `(23 * C + 2) * b` with weight `log p`, where `C` is the common cost coefficient
and the square-root term has coefficient one. The depth threshold is `k²Y` and the depth
denominator is `k²Y³`. The medium-prime width is the thin weight
`b / (X * f)` plus the auxiliary rank `t`, where `f` is the host group size; the top density
is `x ^ (-ε/8)`. The threshold in `x` is uniform in the prime subset and the remaining inputs. -/
theorem eventually_sum_log_mul_thetaChainSmallMediumLoss_le {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) (A : ℝ) (C : ℝ≥0) :
    ∀ᶠ x : ℝ in atTop,
      let b := exp (x ^ ε)
      let X := exp (x ^ (ε / 3))
      let a := x * b
      let b' := a / X
      ∀ (s : Finset ℕ) (k Y f : ℝ) (r Sc θ t L : ℝ≥0),
        s ⊆ Nat.primesLE ⌊X⌋₊ → x ^ 2 ≤ k → x ≤ Y → x ^ 2 ≤ f →
        k ^ 2 * Y * (r : ℝ) ≤ x ^ A → (Sc : ℝ) ≤ x ^ A → (t : ℝ) ≤ x ^ A →
        X * (θ : ℝ) ≤ b → (L : ℝ) ≤ x ^ (2 * ε) →
        let W := b / (X * f) + (t : ℝ)
        (∑ p ∈ s, log p * ((C : ℝ) * (log x * (L : ℝ) * a / k) / p +
          if (p : ℝ) < k ^ 2 * Y then (C : ℝ) * ((r : ℝ) * b' * log x) +
            (C : ℝ) * (log x * a) / (p : ℝ) ^ (⌈logb p (k ^ 2 * Y ^ 3)⌉₊ + 1 : ℕ)
          else (C : ℝ) * (b' / x + θ + Sc + W * log x * x ^ (ε / 8)) + √b +
            (C : ℝ) * (log x * a) / (p : ℝ) ^ 2)) ≤ (23 * (C : ℝ) + 2) * b := by
  filter_upwards [eventually_thetaChainLoss_cutoff_bounds hε A] with x ⟨hx₂, hlog', hpoly, hXb⟩
  intro b X a b' s k Y f r Sc θ t L hs hk hY hf hr hSc ht hθ hL W
  have hx : 1 ≤ x := one_le_two.trans hx₂
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hlog₀ := log_nonneg hx
  have hX : 1 ≤ X := one_le_exp (by positivity : 0 ≤ x ^ (ε / 3))
  have hb : 0 < b := exp_pos _
  have hsqrt : X * √b ≤ b := (mul_le_mul_of_nonneg_right hXb (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt hb.le)
  have hXX : X * X ≤ b := (mul_le_mul_of_nonneg_left hXb (by positivity)).trans hsqrt
  have hsmall := thetaChainSmallCost_le hx hb.le (exp_pos _) hr hpoly
  have hSc' : X * (Sc : ℝ) ≤ b := calc
    _ ≤ X * X := by
      exact mul_le_mul_of_nonneg_left (hSc.trans
        ((rpow_le_rpow_of_exponent_le hx (by linarith : A ≤ A + 2)).trans hpoly)) (by positivity)
    _ ≤ _ := hXX
  have hk' : x ≤ k := (by nlinarith : x ≤ x ^ 2).trans hk
  have hk₀ := hx₀.trans_le hk'
  have hY₀ := hx₀.trans_le hY
  have hf₀ : 0 < f := (pow_pos hx₀ 2).trans_le hf
  have hW : X * W ≤ b / x := thetaChainWidthCost_le hx₂ (by positivity) hb.le hf ht hpoly hXX
  obtain ⟨hd₁, hd₂⟩ := thetaChainDepthCosts_le hx hb.le hk' hY
  have hB := thetaChainReciprocalCost_le hx hb.le hε.le hε' hk hL hlog'
  have hM := thetaChainMediumCost_le hx (by positivity : 0 < X) hb.le hε' hlog' hθ hSc' hW
  have hsum := sum_log_mul_thetaChainSmallMediumLoss_le (P := k ^ 2 * Y) (D := k ^ 2 * Y ^ 3)
    (H := C * (log x * a)) (B := C * (log x * L * a / k)) (S := C * (r * b' * log x))
    (M := C * (b' / x + θ + Sc + W * log x * x ^ (ε / 8)) + √b)
    (by positivity) hX hs (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity)
  refine hsum.trans ?_
  have hLX : log X = x ^ (ε / 3) := log_exp _
  rw [hLX]
  have h₀ := mul_le_mul_of_nonneg_left hB C.prop
  have h₁ := mul_le_mul log_four_le_two (add_le_add hsmall hd₁) (by positivity) zero_le_two
  have h₂ := mul_le_mul log_four_le_two hM (by positivity) zero_le_two
  have h₃ := mul_le_mul (mul_le_mul_of_nonneg_left log_four_le_two zero_le_two) hd₂
    (by positivity) (by norm_num)
  have h₄ := mul_le_mul log_four_le_two hsqrt (by positivity) zero_le_two
  -- Give the unscaled square-root term its own budget.
  calc
    _ = C * ((log x * L * a / k) * (x ^ (ε / 3) + (log 4 + 4))) +
        C * (log 4 * (k ^ 2 * Y * (r * b' * log x) + k ^ 2 * Y * (log x * a / (k ^ 2 * Y ^ 3)))) +
        C * (log 4 * (X * (b' / x + θ + Sc + W * log x * x ^ (ε / 8)))) +
        C * (2 * log 4 * (log x * a / (k ^ 2 * Y))) + log 4 * (X * √b) := by ring
    _ ≤ C * (7 * b) + C * (2 * (b + b)) + C * (2 * (4 * b)) + C * (2 * 2 * b) + 2 * b := by
      exact add_le_add (add_le_add (add_le_add (add_le_add h₀
        (mul_le_mul_of_nonneg_left h₁ C.prop)) (mul_le_mul_of_nonneg_left h₂ C.prop))
        (mul_le_mul_of_nonneg_left h₃ C.prop)) h₄
    _ = _ := by ring

end TauCeti
