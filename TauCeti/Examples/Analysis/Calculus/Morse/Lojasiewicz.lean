/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import TauCeti.Analysis.Calculus.Morse.Lojasiewicz
public import TauCeti.Examples.Analysis.Calculus.Morse.PowFour
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# The Łojasiewicz exponent of `x⁴`

The finite-length theorem for gradient trajectories
(`IsIntegralCurveOn.integral_Ioi_norm_gradient_le_of_lojasiewicz`) allows any exponent `θ < 1` in
the Łojasiewicz inequality `‖∇f‖ ≥ c (f - b) ^ θ`. This file tests it on the degenerate critical
point `0` of `f(x) = x⁴` on `ℝ`, where the exponent `1 / 2` of a nondegenerate critical point is
not available, and shows that its length bound is attained there.

* **The exponent.** The gradient is `∇f(x) = 4 x³` (`TauCeti.gradient_pow_four`), so
  `|∇f| = 4 |x|³ = 4 |f| ^ (3 / 4)` (`TauCeti.norm_gradient_pow_four`): the inequality holds with
  `c = 4` and `θ = 3 / 4`, with equality everywhere. Near `0` an inequality
  `c (x⁴) ^ θ ≤ |∇f(x)|` with `c > 0` holds exactly when `3 / 4 ≤ θ`
  (`TauCeti.exists_pos_eventually_mul_rpow_le_norm_gradient_pow_four_iff`). In particular the
  quadratic Morse estimate `|∇f| ≥ c |f| ^ (1 / 2)` fails on every neighbourhood of `0`, so the
  exponent `3 / 4` cannot be replaced by `1 / 2`.
* **The length.** For `c = 4` and `θ = 3 / 4`, the length bound
  `(f(x₀) - 0) ^ (1 - θ) / (c (1 - θ))` of a trajectory starting at `x₀` is
  `(x₀⁴) ^ (1 / 4) / 1 = |x₀|`. Every forward negative gradient trajectory converges to the
  critical point `0` (`IsIntegralCurveOn.tendsto_atTop_nhds_zero_of_neg_gradient_pow_four`), so
  it moves by `|x₀|`, and its length is at least that displacement. Hence its length is exactly
  `|x₀|` (`IsIntegralCurveOn.integral_Ioi_norm_gradient_pow_four`): the length bound, and with it
  the tail bound of `IsIntegralCurveOn.exists_tendsto_atTop_of_lojasiewicz`, is attained. At
  `x₀ = 0` both sides vanish.
* **The trajectories.** The negative gradient equation `x' = -4 x³` is solved by
  `x₀ (1 + 8 x₀² t) ^ (-1 / 2)` (`TauCeti.hasDerivAt_mul_rpow_neg_gradient_pow_four`), so
  through every `x₀` there is a forward trajectory, and its length is `|x₀|`
  (`TauCeti.integral_Ioi_norm_gradient_pow_four_mul_rpow`). For `x₀ ≠ 0` its distance to `0`
  decays like `t ^ (-1 / 2)`, not exponentially as near a nondegenerate critical point
  (`TauCeti.not_exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient_pow_four`
  in `TauCeti.Geometry.Manifold.Morse.Examples.ExponentialConvergence`).

## References

* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, arXiv:math/0410568.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Gradient

/-! ### The gradient inequality -/

namespace TauCeti

/-- **The Łojasiewicz inequality of `x⁴` holds with equality**: `|∇f(x)| = 4 |f(x)| ^ (3 / 4)` for
`f(x) = x⁴`. -/
theorem norm_gradient_pow_four (x : ℝ) :
    ‖∇ (fun y : ℝ ↦ y ^ 4) x‖ = 4 * (x ^ 4) ^ (3 / 4 : ℝ) := by
  rw [gradient_pow_four, ← Even.pow_abs (by decide : Even 4), ← Real.rpow_natCast_mul
    (abs_nonneg x), Real.norm_eq_abs, abs_mul, abs_pow]
  norm_num

/-- **The Łojasiewicz exponents of `x⁴` at `0`**: there are `c > 0` and a neighbourhood of `0` on
which `c (x⁴) ^ θ ≤ |∇(x⁴)|` exactly when `3 / 4 ≤ θ`. In particular the exponent `1 / 2` of a
nondegenerate critical point is not available. -/
theorem exists_pos_eventually_mul_rpow_le_norm_gradient_pow_four_iff (θ : ℝ) :
    (∃ c > 0, ∀ᶠ x in 𝓝 (0 : ℝ), c * (x ^ 4) ^ θ ≤ ‖∇ (fun y : ℝ ↦ y ^ 4) x‖) ↔
      3 / 4 ≤ θ := by
  have hpow (x s : ℝ) : (x ^ 4) ^ s = |x| ^ ((4 : ℕ) * s) := by
    rw [← Even.pow_abs (by decide : Even 4), Real.rpow_natCast_mul (abs_nonneg x)]
  simp_rw [norm_gradient_pow_four, hpow]
  constructor
  · rintro ⟨c, hc, hle⟩
    by_contra! hθ
    -- Near `0` the ratio `4 |x| ^ 3 / |x| ^ (4 θ) = 4 |x| ^ (3 - 4 θ)` tends to `0`, below `c`.
    have hlim : Tendsto (fun x : ℝ ↦ 4 * |x| ^ (3 - 4 * θ)) (𝓝 0) (𝓝 0) := by
      have h := ((Real.continuousAt_rpow_const 0 (3 - 4 * θ)
        (Or.inr (by linarith))).tendsto.comp
          (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero)).const_mul 4
      simpa [Function.comp_def, Real.zero_rpow (by linarith : (3 - 4 * θ) ≠ 0)] using h
    obtain ⟨x, ⟨hx, hlt⟩, hx₀⟩ := ((hle.and (hlim.eventually (gt_mem_nhds hc))).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists (f := 𝓝[≠] (0 : ℝ))
    have hpos : 0 < |x| := abs_pos.mpr hx₀
    have hsplit : |x| ^ ((4 : ℕ) * (3 / 4 : ℝ)) = |x| ^ (3 - 4 * θ) * |x| ^ ((4 : ℕ) * θ) := by
      rw [← Real.rpow_add hpos]
      push_cast
      ring_nf
    rw [hsplit, ← mul_assoc] at hx
    exact hlt.not_ge (le_of_mul_le_mul_right hx (Real.rpow_pos_of_pos hpos _))
  · intro hθ
    refine ⟨4, by norm_num, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hx
    gcongr 4 * ?_
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx.le (by norm_num)
      (by push_cast; linarith)

/-- For the constant `c = 4` and the exponent `θ = 3 / 4` of `x⁴`, the Łojasiewicz length bound
`(f(x) - 0) ^ (1 - θ) / (c (1 - θ))` of a trajectory starting at `x` is `|x|`. -/
private theorem lojasiewiczBound_pow_four (x : ℝ) :
    (x ^ 4 - 0) ^ (1 - 3 / 4 : ℝ) / (4 * (1 - 3 / 4)) = |x| := by
  rw [sub_zero, ← Even.pow_abs (by decide : Even 4), ← Real.rpow_natCast, ← Real.rpow_mul
    (abs_nonneg x)]
  norm_num

/-- The hypotheses of the Łojasiewicz length bound, with `b = 0`, `c = 4` and `θ = 3 / 4`, along a
curve, for `x⁴`. -/
private theorem lojasiewicz_hypotheses_pow_four (γ : ℝ → ℝ) (s : Set ℝ) :
    (∀ t ∈ s, DifferentiableAt ℝ (fun y : ℝ ↦ y ^ 4) (γ t)) ∧ (∀ t ∈ s, (0 : ℝ) ≤ γ t ^ 4) ∧
      ∀ t ∈ s, 4 * (γ t ^ 4 - 0) ^ (3 / 4 : ℝ) ≤ ‖∇ (fun y : ℝ ↦ y ^ 4) (γ t)‖ :=
  ⟨fun _ _ ↦ differentiableAt_pow 4, fun _ _ ↦ by positivity,
    fun t _ ↦ by rw [sub_zero, norm_gradient_pow_four]⟩

end TauCeti

/-! ### Gradient trajectories -/

namespace IsIntegralCurveOn

open TauCeti

variable {γ : ℝ → ℝ} {t₀ : ℝ}

/-- **Every forward negative gradient trajectory of `x⁴` converges to the critical point `0`.** -/
theorem tendsto_atTop_nhds_zero_of_neg_gradient_pow_four
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ (fun y : ℝ ↦ y ^ 4) x) (Ici t₀)) :
    Tendsto γ atTop (𝓝 0) := by
  obtain ⟨hf, hb, hL⟩ := lojasiewicz_hypotheses_pow_four γ (Ioi t₀)
  have hγ' := hγ.mono Ioi_subset_Ici_self
  have hfc := hγ.continuousOn.pow 4
  obtain ⟨p, hp, -⟩ := hγ'.exists_tendsto_atTop_of_lojasiewicz hfc hf
    (by norm_num : (0 : ℝ) < 4) (by norm_num : (3 / 4 : ℝ) < 1) hb
    (fun t ht _ ↦ hL t ht) hγ.continuousOn
  have hgrad : ∇ (fun y : ℝ ↦ y ^ 4) = fun x ↦ 4 * x ^ 3 := funext gradient_pow_four
  have hcrit := hγ'.gradient_eq_zero_of_tendsto hp (by rw [hgrad]; fun_prop)
  rw [gradient_pow_four, mul_eq_zero, pow_eq_zero_iff three_ne_zero] at hcrit
  rwa [hcrit.resolve_left four_ne_zero] at hp

/-- **The Łojasiewicz length bound is attained by `x⁴`.** A forward negative gradient trajectory
`γ` of `x⁴` on `[t₀, ∞)` has length exactly `|γ t₀|`. This is the bound
`(γ t₀ ^ 4 - 0) ^ (1 - θ) / (c (1 - θ))` of
`IsIntegralCurveOn.integral_Ioi_norm_gradient_le_of_lojasiewicz` for `c = 4` and `θ = 3 / 4`. -/
theorem integral_Ioi_norm_gradient_pow_four
    (hγ : IsIntegralCurveOn γ (fun _ x ↦ -∇ (fun y : ℝ ↦ y ^ 4) x) (Ici t₀)) :
    ∫ t in Ioi t₀, ‖∇ (fun y : ℝ ↦ y ^ 4) (γ t)‖ = |γ t₀| := by
  obtain ⟨hf, hb, hL⟩ := lojasiewicz_hypotheses_pow_four γ (Ioi t₀)
  have hγ' := hγ.mono Ioi_subset_Ici_self
  have hfc := hγ.continuousOn.pow 4
  have hc : (0 : ℝ) < 4 := by norm_num
  have hθ : (3 / 4 : ℝ) < 1 := by norm_num
  refine le_antisymm ?_ ?_
  · simpa only [lojasiewiczBound_pow_four] using
      hγ'.integral_Ioi_norm_gradient_le_of_lojasiewicz hfc hf hc hθ hb (fun t ht _ ↦ hL t ht)
  -- The trajectory converges to `0`, so it moves by `|γ t₀|`, which is at most its length.
  have hlen := intervalIntegral_tendsto_integral_Ioi t₀
    (hγ'.integrableOn_norm_gradient_Ioi_of_lojasiewicz hfc hf hc hθ hb
      (fun t ht _ ↦ hL t ht)) tendsto_id
  have hdisp : Tendsto (fun T ↦ ‖γ T - γ t₀‖) atTop (𝓝 ‖0 - γ t₀‖) :=
    ((hγ.tendsto_atTop_nhds_zero_of_neg_gradient_pow_four).sub_const (γ t₀)).norm
  rw [zero_sub, norm_neg, Real.norm_eq_abs] at hdisp
  refine le_of_tendsto_of_tendsto hdisp hlen ?_
  filter_upwards [eventually_ge_atTop t₀] with T hT
  have hsub : Icc t₀ T ⊆ Ici t₀ := Icc_subset_Ici_self
  have hderiv {t : ℝ} (ht : t ∈ Ioo t₀ T) :
      HasDerivAt γ (-∇ (fun y : ℝ ↦ y ^ 4) (γ t)) t :=
    (hγ t (mem_Ici.mpr ht.1.le)).hasDerivAt (Ici_mem_nhds ht.1)
  refine norm_sub_le_integral_of_norm_deriv_le_of_le hT (hγ.continuousOn.mono hsub)
    (fun t ht ↦ (hderiv ht).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun t ht ↦ by rw [(hderiv ht).deriv, norm_neg]) ?_
  rw [← uIcc_of_le hT] at hsub
  exact intervalIntegrable_norm_gradient t₀ T (hγ.mono hsub) fun _ _ ↦ differentiableAt_pow 4

end IsIntegralCurveOn

namespace TauCeti

/-- **The forward trajectory of `x⁴` through `x₀` has length `|x₀|`**, the Łojasiewicz length
bound: `t ↦ x₀ (1 + 8 x₀² t) ^ (-1 / 2)` solves `x' = -4 x³` for `t ≥ 0`
(`TauCeti.hasDerivAt_mul_rpow_neg_gradient_pow_four`). -/
theorem integral_Ioi_norm_gradient_pow_four_mul_rpow (x₀ : ℝ) :
    ∫ t in Ioi 0,
        ‖∇ (fun y : ℝ ↦ y ^ 4) (x₀ * (1 + 8 * x₀ ^ 2 * t) ^ (-(1 / 2 : ℝ)))‖ = |x₀| := by
  have hγ : IsIntegralCurveOn (fun t ↦ x₀ * (1 + 8 * x₀ ^ 2 * t) ^ (-(1 / 2 : ℝ)))
      (fun _ x ↦ -∇ (fun y : ℝ ↦ y ^ 4) x) (Ici 0) := fun t ht ↦
    (hasDerivAt_mul_rpow_neg_gradient_pow_four
      (by have := mem_Ici.mp ht; positivity)).hasDerivWithinAt
  simpa using hγ.integral_Ioi_norm_gradient_pow_four

end TauCeti
