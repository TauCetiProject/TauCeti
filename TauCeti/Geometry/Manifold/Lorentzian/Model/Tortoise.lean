/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Deriv.Blowup
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tortoise coordinates for static black holes

A tortoise coordinate has derivative equal to the reciprocal of the function `D`
in `-D dt² + D⁻¹ dr²`. Factoring the Reissner–Nordström coefficient
by its roots gives two logarithms for distinct horizons. When the roots coalesce,
a pole replaces one of the logarithms.

The formulas use the real logarithm of the absolute value, so the derivative identities
also apply between horizons.
-/

public section

open Real

namespace TauCeti.Manifold

/-- The Schwarzschild tortoise coordinate, including the flat and negative mass cases. -/
theorem hasDerivAt_schwarzschildTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ 2 * M) :
    HasDerivAt (fun x => x + 2 * M * log (x - 2 * M)) (1 - 2 * M / r)⁻¹ r := by
  convert (hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M)) using 1
  rw [one_sub_div hr, inv_div]
  have := sub_ne_zero.mpr h
  field_simp
  ring

/-- The finite central limit of the Schwarzschild tortoise formula.
For negative mass this endpoint is accessible from the exterior. -/
theorem tendsto_schwarzschildTortoise_zero (M : ℝ) :
    Filter.Tendsto (fun x => x + 2 * M * log (x - 2 * M)) (nhds 0)
      (nhds (2 * M * log (2 * M))) := by
  by_cases h : M = 0
  · simp only [h, mul_zero, zero_mul, add_zero]
    exact Filter.tendsto_id
  have hc : ContinuousAt (fun x : ℝ => x + 2 * M * log (x - 2 * M)) 0 :=
    continuousAt_id.add (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).log (by simp [h])))
  simpa using hc.tendsto

/-- The subextremal Reissner–Nordström tortoise coordinate in terms of the two
distinct horizon radii `a` and `b`. -/
theorem hasDerivAt_reissnerNordstromTortoise {a b r : ℝ}
    (hab : a ≠ b) (ha : r ≠ a) (hb : r ≠ b) :
    HasDerivAt (fun x => x + a ^ 2 / (a - b) * log (x - a) -
      b ^ 2 / (a - b) * log (x - b)) (((r - a) * (r - b) / r ^ 2)⁻¹) r := by
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift ha).const_mul
    (a ^ 2 / (a - b)))).sub ((hasDerivAt_log_shift hb).const_mul (b ^ 2 / (a - b))) using 1
  rw [inv_div]
  have := sub_ne_zero.mpr hab
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  field_simp
  ring

/-- The extremal Reissner–Nordström tortoise coordinate at a double horizon. -/
theorem hasDerivAt_extremalReissnerNordstromTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ M) :
    HasDerivAt (fun x => x + 2 * M * log (x - M) - M ^ 2 / (x - M))
      ((1 - M / r) ^ 2)⁻¹ r := by
  have hn := sub_ne_zero.mpr h
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M))).sub
    ((hasDerivAt_const r (M ^ 2)).div ((hasDerivAt_id' r).sub_const M) hn) using 1
  rw [one_sub_div hr, div_pow, inv_div]
  field_simp
  ring

open Filter Set Topology

/-- At an upper horizon any tortoise coordinate on the side where the coefficient is
positive tends to plus infinity. Even for degenerate horizons, a one-sided derivative
at the zero gives a linear upper bound on the coefficient. -/
theorem tendsto_tortoise_nhdsLT {D f : ℝ → ℝ} {a : ℝ}
    (hD : DifferentiableWithinAt ℝ D (Iio a) a) (ha : D a = 0)
    (hf : ∀ᶠ x in 𝓝[<] a, 0 < D x ∧ HasDerivAt f (D x)⁻¹ x) :
    Tendsto f (𝓝[<] a) atTop := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hD.hasDerivWithinAt
  obtain ⟨C, hC⟩ := exists_gt (max 0 (-derivWithin D (Iio a) a))
  obtain ⟨hpos, hlt⟩ := max_lt_iff.mp hC
  refine tendsto_atTop_of_div_sub_le_deriv (inv_pos.mpr hpos)
    (f' := fun x => (D x)⁻¹) (hf.mono fun _ h => h.2) ?_
  have hlow : -C < derivWithin D (Iio a) a := by simpa using neg_lt_neg hlt
  filter_upwards [hf, self_mem_nhdsWithin, hs.eventually (lt_mem_nhds hlow)]
    with x hx hxa h
  change -C < slope D a x at h
  rw [slope_def_field, ha, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hxa),
    neg_mul, ← mul_neg, neg_sub] at h
  rw [div_eq_mul_inv, ← mul_inv]
  exact inv_anti₀ hx.1 h.le

/-- At a lower horizon the tortoise coordinate tends to minus infinity.
Reflect both the radius and the primitive to preserve the reciprocal derivative. -/
theorem tendsto_tortoise_nhdsGT {D f : ℝ → ℝ} {a : ℝ}
    (hD : DifferentiableWithinAt ℝ D (Ioi a) a) (ha : D a = 0)
    (hf : ∀ᶠ x in 𝓝[>] a, 0 < D x ∧ HasDerivAt f (D x)⁻¹ x) :
    Tendsto f (𝓝[>] a) atBot := by
  have hd : DifferentiableWithinAt ℝ (fun x => D (-x)) (Iio (-a)) (-a) := by
    apply DifferentiableWithinAt.comp (-a)
      (by simpa using hD : DifferentiableWithinAt ℝ D (Ioi a) (- -a))
      (hasDerivAt_neg (-a)).differentiableAt.differentiableWithinAt
    intro x hx
    simpa using neg_lt_neg (show x < -a from hx)
  have ht : Tendsto (fun x => -f (-x)) (𝓝[<] (-a)) atTop := by
    refine tendsto_tortoise_nhdsLT hd (by simpa using ha) ?_
    filter_upwards [tendsto_neg_nhdsLT_neg.eventually hf] with x hx
    have h := (hx.2.comp x (hasDerivAt_neg x)).neg
    rw [mul_neg_one, neg_neg] at h
    exact ⟨hx.1, h⟩
  simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp (ht.comp tendsto_neg_nhdsGT)

end TauCeti.Manifold
