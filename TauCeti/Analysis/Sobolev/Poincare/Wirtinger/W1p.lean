/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.WeakDeriv
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyAEConst
import TauCeti.MeasureTheory.Function.Lp.Const
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Poincaré–Wirtinger inequality on `W^{1,p}(Ω)`

Let `Ω` be a bounded convex open subset of a finite-dimensional real inner product space `E` of
dimension `n`, let `μ` be an additive Haar measure, and let `S ⊆ Ω` have positive measure.  This
file specializes `TauCeti.HasWeakFDerivOn.eLpNorm_sub_setAverage_le_of_convex` and its
consequences from `TauCeti.Analysis.Sobolev.Poincare.Wirtinger.WeakDeriv` to elements of
`W^{1,p}(Ω)` for `1 ≤ p ≤ ∞`:

`‖u - ⨍_S u‖_{Lᵖ(Ω)} ≤ μ(B(0, 1)) * (diam Ω) ^ (n + 1) / μ(S) * ‖∇u‖_{Lᵖ(Ω)}`,

with no measurability assumption on `S`.

## Reduction to weak derivatives

Every `u ∈ W^{1,p}(Ω)` has weak Fréchet derivative `x ↦ innerSL ℝ (W1p.gradient u x)`
(`TauCeti.W1p.hasWeakFDerivOn`), and `innerSL ℝ` is a linear isometry so `‖∇u‖_{Lᵖ(Ω)}` coincides
with the `Lᵖ` seminorm of the weak Fréchet derivative.  For every `1 ≤ p ≤ ∞`, the convex and ball
inequalities therefore follow directly from the `HasWeakFDerivOn` bounds.

## Main declarations

* `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex`: the inequality on `W^{1,p}(Ω)`.
* `TauCeti.W1p.setAverage_norm_sub_setAverage_le_of_convex`: the mean oscillation of `u` over
  `Ω`, by Hölder's inequality.
* `TauCeti.W1p.isClosed_range_gradientL_of_convex`: the weak gradients of the elements of
  `W^{1,p}(Ω)` form a closed subset of `Lᵖ(Ω)`.
* `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball`: the constant on a ball of radius `R`
  is `2 ^ (n + 1) * R`.
* `TauCeti.W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset`: the same bound in `L²`,
  for a ball contained in `Ω`, with both sides written as integrals over the ball.
* `TauCeti.W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset`: the same bound in `L¹`,
  for a ball contained in `Ω` and any `u ∈ W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_ae_eq_const_of_gradient_eq_zero`: on a preconnected `Ω`, a Sobolev
  function with vanishing weak gradient is almost everywhere constant.
* `TauCeti.W1p.exists_eq_const_of_gradient_eq_zero`: if moreover `Ω` has finite measure, such a
  Sobolev function is the constant `TauCeti.W1p.const c`.
* `TauCeti.W1p.eq_zero_of_gradient_eq_zero_of_setIntegral_eq_zero`: on a preconnected `Ω`, a
  Sobolev function with vanishing gradient and vanishing integral over a set of positive measure
  is zero.
* `TauCeti.W1p.eq_zero_of_gradient_eq_zero_of_integralL_eq_zero`: on a preconnected `Ω` of finite
  measure, a Sobolev function with vanishing gradient and vanishing integral over `Ω` is zero.
* `TauCeti.W1p.gradient_eq_zero_iff_exists_isLocallyConstant`: on any open `Ω`, a Sobolev
  function has vanishing weak gradient exactly when it is almost everywhere equal to a function
  locally constant on `Ω`.
* `TauCeti.W1p.eq_zero_of_gradient_eq_zero`: for `p < ∞`, a Sobolev function on the whole of a
  nontrivial space with vanishing weak gradient is zero.
* `TauCeti.W1p.exists_value_ae_eq_add_const_of_gradient_ae_eq`: on a preconnected `Ω`, a Sobolev
  function whose weak gradient agrees almost everywhere with `∇ q` for a `C¹` function `q` equals
  `q + c` almost everywhere.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.16.
* L. C. Evans, *Partial Differential Equations*, Section 5.8.1.
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {S : Set E}

/-! ### The inequality on the whole domain -/

/-- **The Poincaré–Wirtinger inequality on `W^{1,p}(Ω)`.**  Let `Ω` be a bounded convex open set
in a finite-dimensional real inner product space of dimension `n`, and let `S ⊆ Ω` have positive
measure.  For `1 ≤ p ≤ ∞`, every `u ∈ W^{1,p}(Ω)` deviates from its mean over `S` by at most
`μ(B(0, 1)) * (diam Ω) ^ (n + 1) / μ(S)` times the `Lᵖ` norm of its weak gradient. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hS : S ⊆ (Omega : Set E)) (hS0 : mu S ≠ 0) (u : W1p mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in S, W1p.value u y ∂mu) p (mu.restrict Omega) ≤
      ENNReal.ofReal (mu.real (ball 0 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) / mu.real S) *
        ‖W1p.gradient u‖ₑ := by
  have h := (W1p.hasWeakFDerivOn u).eLpNorm_sub_setAverage_le_of_convex
    hconv hb hS hS0 (Fact.out : 1 ≤ p)
  rwa [W1p.eLpNorm_innerSL_gradient u] at h

/-- **The mean oscillation of a `W^{1,p}` function on a bounded convex domain.**  Let `Ω` be a
bounded convex open set of positive measure in a finite-dimensional real inner product space of
dimension `n`.  For `1 ≤ p ≤ ∞`, the mean over `Ω` of `|u - ⨍_Ω u|` is at most
`μ(B(0, 1)) * (diam Ω) ^ (n + 1) * μ(Ω) ^ (-(1 + 1 / p))` times the `Lᵖ` norm of the weak gradient
of `u ∈ W^{1,p}(Ω)`.  This is `TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex` with
`S = Ω`, combined with Hölder's inequality. -/
theorem W1p.setAverage_norm_sub_setAverage_le_of_convex
    (hconv : Convex ℝ (Omega : Set E)) (hb : Bornology.IsBounded (Omega : Set E))
    (hOmega : mu Omega ≠ 0) (u : W1p mu Omega p) :
    ⨍ y in Omega, ‖W1p.value u y - ⨍ z in Omega, W1p.value u z ∂mu‖ ∂mu ≤
      mu.real (ball (0 : E) 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) *
        mu.real Omega ^ (-(1 + 1 / p.toReal)) * ‖W1p.gradient u‖ := by
  set g : E → ℝ := fun y ↦ W1p.value u y - ⨍ z in Omega, W1p.value u z ∂mu
  set m := mu.real Omega
  set K := mu.real (ball (0 : E) 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1)
  have hfin : mu Omega ≠ ∞ := hb.measure_lt_top.ne
  have hm : 0 < m := ENNReal.toReal_pos hOmega hfin
  have hK : 0 ≤ K := by positivity
  have : IsFiniteMeasure (mu.restrict Omega) := isFiniteMeasure_restrict.2 hfin
  -- The Poincaré–Wirtinger inequality in `Lᵖ(Ω)`.
  have hP : eLpNorm g p (mu.restrict Omega) ≤ ENNReal.ofReal (K / m) * ‖W1p.gradient u‖ₑ :=
    W1p.eLpNorm_value_sub_setAverage_le_of_convex hconv hb subset_rfl hOmega u
  have hPr : (eLpNorm g p (mu.restrict Omega)).toReal ≤ K / m * ‖W1p.gradient u‖ := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hP
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hK hm.le), toReal_eNorm] at this
  -- Hölder's inequality: `‖g‖_{L¹(Ω)} ≤ μ(Ω)^(1 - 1/p) ‖g‖_{Lᵖ(Ω)}`.
  have hg : MemLp g p (mu.restrict Omega) := (Lp.memLp (W1p.value u)).sub (memLp_const _)
  have hint := hg.integral_norm_le_mul_eLpNorm (Fact.out : 1 ≤ p)
  rw [Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, ← measureReal_def] at hint
  rw [setAverage_eq, smul_eq_mul]
  calc m⁻¹ * ∫ y in Omega, ‖g y‖ ∂mu
      ≤ m⁻¹ * (m ^ (1 - 1 / p.toReal) * (K / m * ‖W1p.gradient u‖)) := by
        gcongr
        exact hint.trans (by gcongr)
    _ = K * m ^ (-(1 + 1 / p.toReal)) * ‖W1p.gradient u‖ := by
        have h : m ^ (-(1 + 1 / p.toReal)) =
            m ^ (-1 : ℝ) * m ^ (-1 : ℝ) * m ^ (1 - 1 / p.toReal) := by
          rw [← Real.rpow_add hm, ← Real.rpow_add hm]
          congr 1
          ring
        rw [h, Real.rpow_neg_one]
        ring

/-- **The gradients of `W^{1,p}(Ω)` form a closed set.**  On a bounded convex open set `Ω`, a limit
in `Lᵖ(Ω)` of weak gradients of elements of `W^{1,p}(Ω)` is again the weak gradient of an element of
`W^{1,p}(Ω)`, for `1 ≤ p ≤ ∞`. -/
theorem W1p.isClosed_range_gradientL_of_convex (hconv : Convex ℝ (Omega : Set E))
    (hb : Bornology.IsBounded (Omega : Set E)) :
    IsClosed (range (W1p.gradientL : W1p mu Omega p →L[ℝ] Lp E p (mu.restrict Omega))) := by
  have : IsFiniteMeasure (mu.restrict (Omega : Set E)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  rcases eq_or_ne (mu Omega) 0 with h0 | h0
  · -- On a null set every class in `Lᵖ(Ω)` vanishes, so every one is a gradient.
    have hfalse : ∀ᵐ _ ∂mu.restrict (Omega : Set E), False := ae_iff.2 (by simp [h0])
    convert isClosed_univ
    exact eq_univ_of_forall fun g => ⟨0, Lp.ext (hfalse.mono fun _ h => h.elim)⟩
  have hR : mu.real Omega ≠ 0 := (ENNReal.toReal_pos h0 hb.measure_lt_top.ne).ne'
  -- Subtracting the mean over `Ω` keeps the gradient and makes the integral vanish.
  have hmean : ∀ v : W1p mu Omega p,
      W1p.integralL (v - W1p.const (⨍ x in Omega, W1p.value v x ∂mu)) = 0 := fun v => by
    rw [map_sub, W1p.integralL_const, W1p.integralL_apply, setAverage_eq, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hR, one_mul, sub_self]
  -- The Poincaré–Wirtinger inequality for functions of mean zero.
  set C : ℝ := mu.real (ball 0 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) / mu.real Omega
  have hC : 0 ≤ C := by positivity
  have hbound : ∀ v : W1p mu Omega p, W1p.integralL v = 0 →
      ‖v‖ ≤ (C + 1) * ‖W1p.gradientL v‖ := by
    intro v hv
    have hint : ∫ x in Omega, W1p.value v x ∂mu = 0 := by
      rw [← W1p.integralL_apply]
      exact hv
    have hP := W1p.eLpNorm_value_sub_setAverage_le_of_convex hconv hb subset_rfl h0 v
    simp only [setAverage_eq, hint, smul_zero, sub_zero] at hP
    have hval : ‖W1p.value v‖ ≤ C * ‖W1p.gradient v‖ := by
      rw [Lp.norm_def, ← toReal_eNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top) hP
    rw [W1p.gradientL_apply]
    linarith [W1p.norm_le_norm_value_add_norm_gradient v]
  -- On the closed set of mean-zero functions the gradient map is antilipschitz by `hbound`,
  -- so its range is closed, and subtracting the mean shows that this range is the whole range.
  set S : Set (W1p mu Omega p) := {v | W1p.integralL v = 0}
  have hS : ∀ v : S, W1p.integralL (v : W1p mu Omega p) = 0 := fun v => v.prop
  have : CompleteSpace S :=
    (isClosed_eq W1p.integralL.continuous continuous_const).completeSpace_coe
  have hanti : AntilipschitzWith ⟨C + 1, by positivity⟩
      fun v : S => W1p.gradientL (v : W1p mu Omega p) := by
    refine AntilipschitzWith.of_le_mul_dist fun v w => ?_
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact hbound _ (by rw [map_sub, hS, hS, sub_self])
  convert hanti.isClosed_range (W1p.gradientL.uniformContinuous.comp uniformContinuous_subtypeVal)
    using 1
  ext g
  refine ⟨fun ⟨v, hv⟩ => ⟨⟨_, hmean v⟩, ?_⟩, fun ⟨v, hv⟩ => ⟨v, hv⟩⟩
  simp only [← hv, map_sub, W1p.gradientL_apply, W1p.gradient_const, sub_zero]

/-- **The Poincaré–Wirtinger inequality on a ball.** When both the domain and the averaging set are
the ball `B(c, R)` of radius `R`, the coefficient of
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_convex` is bounded above by `2 ^ (n + 1) * R`: the
deviation of `u ∈ W^{1,p}(B(c, R))` from its mean over the ball is at most `2 ^ (n + 1) * R` times
the `Lᵖ` norm of its weak gradient. This upper bound is proportional to `R`, as the scaling of both
sides forces. -/
theorem W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball {c : E} {R : ℝ}
    (hOmega : (Omega : Set E) = ball c R) (u : W1p mu Omega p) :
    eLpNorm (fun x ↦ W1p.value u x - ⨍ y in (Omega : Set E), W1p.value u y ∂mu) p
        (mu.restrict Omega) ≤
      ENNReal.ofReal (2 ^ (finrank ℝ E + 1) * R) * ‖W1p.gradient u‖ₑ := by
  rcases le_or_gt R 0 with hR | hR
  · -- The ball is empty, so the measure vanishes.
    have h0 : mu.restrict (Omega : Set E) = 0 := by
      rw [hOmega, Metric.ball_eq_empty.2 hR, Measure.restrict_empty]
    simp [h0]
  have hpos : mu (Omega : Set E) ≠ 0 := by
    rw [hOmega]
    exact (measure_ball_pos mu c hR).ne'
  have hconst : mu.real (ball 0 1) * diam (Omega : Set E) ^ (finrank ℝ E + 1) /
      mu.real (Omega : Set E) ≤ 2 ^ (finrank ℝ E + 1) * R := by
    rw [hOmega]
    exact mu.addHaar_real_ball_mul_diam_ball_pow_div_le c hR
  refine (W1p.eLpNorm_value_sub_setAverage_le_of_convex (hOmega ▸ convex_ball c R)
    (hOmega ▸ Metric.isBounded_ball (x := c) (r := R)) subset_rfl hpos u).trans
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) le_rfl)

/-- **The Poincaré–Wirtinger inequality on a ball inside the domain, in `L²`.**  If
`u ∈ H¹(Ω)` and `B(c, R) ⊆ Ω`, then `∫_{B(c, R)} |u - ⨍_{B(c, R)} u|²` is at most
`(2 ^ (n + 1) * R)²` times `∫_{B(c, R)} ‖∇u‖²`.  This is
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball` for the restriction of `u` to the ball,
with both sides written as integrals. -/
theorem W1p.setIntegral_value_sub_setAverage_sq_le_of_ball_subset {c : E} {R : ℝ}
    (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega 2) :
    ∫ x in ball c R, (W1p.value u x - ⨍ y in ball c R, W1p.value u y ∂mu) ^ 2 ∂mu ≤
      (2 ^ (finrank ℝ E + 1) * R) ^ 2 * ∫ x in ball c R, ‖W1p.gradient u x‖ ^ 2 ∂mu := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  -- Restrict `u` to the ball `B = B(c, R)`, viewed as a domain of its own.
  set B : Opens E := ⟨ball c R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  set uB := W1p.restrictL hB u
  set m := ⨍ y in ball c R, W1p.value u y ∂mu
  have hval : W1p.value uB =ᵐ[mu.restrict (ball c R)] W1p.value u := W1p.value_restrictL_ae hB u
  have hP := W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball (p := 2)
    (rfl : (B : Set E) = ball c R) uB
  have havg : ⨍ y in (B : Set E), W1p.value uB y ∂mu = m := average_congr hval
  rw [havg] at hP
  have hcongr : (fun x ↦ W1p.value uB x - m) =ᵐ[mu.restrict (ball c R)]
      fun x ↦ W1p.value u x - m := hval.mono fun x hx ↦ congrArg (· - m) hx
  have : IsFiniteMeasure (mu.restrict (ball c R)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hmem : MemLp (fun x ↦ W1p.value uB x - m) 2 (mu.restrict (ball c R)) :=
    (Lp.memLp (W1p.value uB)).sub (memLp_const m)
  -- Convert the `eLpNorm` bound into a bound on integrals of squares.
  have hnorm : ‖hmem.toLp _‖ ≤ 2 ^ (finrank ℝ E + 1) * R * ‖W1p.gradient uB‖ := by
    rw [Lp.norm_toLp, ← toReal_eNorm (W1p.gradient uB),
      ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 ^ (finrank ℝ E + 1) * R),
      ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (by finiteness) hP
  have hsq : ∫ x in ball c R, (W1p.value u x - m) ^ 2 ∂mu = ‖hmem.toLp _‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, hcongr] with x hx hx'
    rw [hx, hx', Real.norm_eq_abs, sq_abs]
  have hgrad : ‖W1p.gradient uB‖ ^ 2 = ∫ x in ball c R, ‖W1p.gradient u x‖ ^ 2 ∂mu := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hB u] with x hx
    rw [hx]
  rw [hsq, ← hgrad, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- **The Poincaré–Wirtinger inequality on a ball inside the domain, in `L¹`.**  If
`u ∈ W^{1,p}(Ω)` and `B(c, R) ⊆ Ω`, then `∫_{B(c, R)} |u - ⨍_{B(c, R)} u|` is at most
`2 ^ (n + 1) * R` times `∫_{B(c, R)} ‖∇u‖`.  This is
`TauCeti.W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball` at exponent one, for the restriction of
`u` to the ball, which lies in `W^{1,1}` because the ball has finite measure. -/
theorem W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset {c : E} {R : ℝ}
    (hball : ball c R ⊆ (Omega : Set E)) (u : W1p mu Omega p) :
    ∫ x in ball c R, |W1p.value u x - ⨍ y in ball c R, W1p.value u y ∂mu| ∂mu ≤
      2 ^ (finrank ℝ E + 1) * R * ∫ x in ball c R, ‖W1p.gradient u x‖ ∂mu := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  -- Restrict `u` to the ball `B = B(c, R)`, viewed as a domain of its own, and lower the
  -- exponent to one.
  set B : Opens E := ⟨ball c R, isOpen_ball⟩
  have hB : B ≤ Omega := hball
  have : IsFiniteMeasure (mu.restrict (B : Set E)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set uB : W1p mu B 1 := W1p.ofExponentLE (Fact.out : 1 ≤ p) (W1p.restrictL hB u)
  set m := ⨍ y in ball c R, W1p.value u y ∂mu
  have hval : W1p.value uB =ᵐ[mu.restrict (ball c R)] W1p.value u :=
    (W1p.coeFn_value_ofExponentLE _ _).eventuallyEq.trans (W1p.value_restrictL_ae hB u)
  have hgrad : W1p.gradient uB =ᵐ[mu.restrict (ball c R)] W1p.gradient u :=
    (W1p.coeFn_gradient_ofExponentLE _ _).eventuallyEq.trans (W1p.gradient_restrictL_ae hB u)
  have hP := W1p.eLpNorm_value_sub_setAverage_le_of_eq_ball (p := 1)
    (rfl : (B : Set E) = ball c R) uB
  have havg : ⨍ y in (B : Set E), W1p.value uB y ∂mu = m := average_congr hval
  rw [havg] at hP
  have hle : mu.restrict (ball c R) ≤ mu.restrict Omega := Measure.restrict_mono hball le_rfl
  have hint : IntegrableOn (W1p.value u) (ball c R) mu :=
    ((Lp.memLp (W1p.value u)).mono_measure hle).integrable Fact.out
  have hgint : IntegrableOn (W1p.gradient u) (ball c R) mu :=
    ((Lp.memLp (W1p.gradient u)).mono_measure hle).integrable Fact.out
  -- Both sides of `hP` are the integrals in the statement.
  rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ W1p.value uB x - m)
      ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const),
    Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at hP
  simp_rw [← Real.norm_eq_abs]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
    ofReal_integral_norm_eq_lintegral_eNorm (f := fun x ↦ W1p.value u x - m)
      (hint.sub (integrable_const m)), ofReal_integral_norm_eq_lintegral_eNorm hgint]
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (hP.trans_eq ?_)
  · filter_upwards [hval] with x hx
    rw [hx]
  · congr 1
    exact lintegral_congr_ae (hgrad.mono fun x hx ↦ by simp only [hx])

/-! ### Functions with vanishing gradient -/

/-- A Sobolev function with vanishing weak gradient is almost everywhere constant on every ball
contained in its domain, by the `L¹` Poincaré–Wirtinger inequality on that ball. -/
private theorem W1p.exists_value_ae_eq_const_ball_of_gradient_eq_zero {u : W1p mu Omega p}
    (hu : W1p.gradient u = 0) {x : E} {r : ℝ} (hxr : ball x r ⊆ (Omega : Set E)) :
    ∃ c : ℝ, ∀ᵐ y ∂mu.restrict (ball x r), W1p.value u y = c := by
  have : IsFiniteMeasure (mu.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  set m := ⨍ y in ball x r, W1p.value u y ∂mu
  have hP := W1p.setIntegral_abs_value_sub_setAverage_le_of_ball_subset hxr u
  have hgrad : ∫ y in ball x r, ‖W1p.gradient u y‖ ∂mu = 0 := by
    refine integral_eq_zero_of_ae (ae_restrict_of_ae_restrict_of_subset hxr ?_)
    filter_upwards [(Lp.ext_iff.1 hu).trans (Lp.coeFn_zero _ _ _)] with y hy
    simp [hy]
  rw [hgrad, mul_zero] at hP
  have hint : IntegrableOn (fun y ↦ |W1p.value u y - m|) (ball x r) mu :=
    ((((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono hxr le_rfl)).integrable
      Fact.out).sub (integrable_const m)).abs
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint).1
    (hP.antisymm (integral_nonneg fun _ ↦ abs_nonneg _))
  exact ⟨m, hzero.mono fun y hy ↦ sub_eq_zero.1 (abs_eq_zero.1 hy)⟩

/-- A Sobolev function with vanishing weak gradient is almost everywhere constant near each point
of its domain. -/
private theorem W1p.forall_mem_exists_nhds_ae_eq_const_of_gradient_eq_zero
    {u : W1p mu Omega p} (hu : W1p.gradient u = 0) :
    ∀ x ∈ (Omega : Set E), ∃ c : ℝ, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂mu.restrict U, W1p.value u y = c := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := Metric.isOpen_iff.1 Omega.isOpen x hx
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_ball_of_gradient_eq_zero hu hxr
  exact ⟨c, ball x r, ball_mem_nhds x hr, hc⟩

/-- **A Sobolev function with vanishing gradient on a connected domain is constant.** If `Ω` is
preconnected and the weak gradient of `u ∈ W^{1,p}(Ω)` vanishes, then `u` agrees almost everywhere
on `Ω` with a constant. -/
theorem W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (hconn : IsPreconnected (Omega : Set E)) {u : W1p mu Omega p} (hu : W1p.gradient u = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂mu.restrict Omega, W1p.value u x = c := by
  refine (W1p.hasWeakFDerivOn u).exists_ae_eq_const_of_deriv_ae_eq_zero hconn ?_
  filter_upwards [(Lp.ext_iff.1 hu).trans (Lp.coeFn_zero _ _ _)] with x hx
  simp [hx]

/-- **A Sobolev function with vanishing gradient is locally constant.** If the weak gradient of
`u ∈ W^{1,p}(Ω)` vanishes, then `u` agrees almost everywhere on `Ω` with a function that is
locally constant on `Ω`, hence constant on each connected component of `Ω`. No connectedness or
regularity of `Ω` is needed. -/
theorem W1p.exists_isLocallyConstant_ae_eq_of_gradient_eq_zero {u : W1p mu Omega p}
    (hu : W1p.gradient u = 0) :
    ∃ g : E → ℝ, IsLocallyConstant ((Omega : Set E).domRestrict g) ∧
      W1p.value u =ᵐ[mu.restrict Omega] g :=
  IsOpen.exists_isLocallyConstant_ae_eq_of_forall_nhds Omega.isOpen
    (HereditarilyLindelofSpace.isLindelof _)
    (W1p.forall_mem_exists_nhds_ae_eq_const_of_gradient_eq_zero hu)

/-- **A locally constant Sobolev function has vanishing gradient.** If `u ∈ W^{1,p}(Ω)` agrees
almost everywhere on `Ω` with a function that is locally constant on `Ω`, then the weak gradient
of `u` vanishes. -/
theorem W1p.gradient_eq_zero_of_ae_eq_isLocallyConstant {u : W1p mu Omega p} {g : E → ℝ}
    (hg : IsLocallyConstant ((Omega : Set E).domRestrict g))
    (hug : W1p.value u =ᵐ[mu.restrict Omega] g) : W1p.gradient u = 0 := by
  refine Lp.ext ?_
  filter_upwards [((W1p.hasWeakFDerivOn u).congr_ae hug).ae_eq
    (hg.hasWeakFDerivOn_zero (μ := mu)), Lp.coeFn_zero E p (mu.restrict Omega)] with x hx h0
  rw [h0, Pi.zero_apply]
  exact innerSL_inj.mp (hx.trans (map_zero _).symm)

/-- **The Sobolev functions with vanishing gradient are the locally constant ones.** The weak
gradient of `u ∈ W^{1,p}(Ω)` vanishes exactly when `u` agrees almost everywhere on `Ω` with a
function that is locally constant on `Ω`. -/
theorem W1p.gradient_eq_zero_iff_exists_isLocallyConstant {u : W1p mu Omega p} :
    W1p.gradient u = 0 ↔ ∃ g : E → ℝ, IsLocallyConstant ((Omega : Set E).domRestrict g) ∧
      W1p.value u =ᵐ[mu.restrict Omega] g :=
  ⟨W1p.exists_isLocallyConstant_ae_eq_of_gradient_eq_zero,
    fun ⟨_, hg, hug⟩ => W1p.gradient_eq_zero_of_ae_eq_isLocallyConstant hg hug⟩

/-- **A Sobolev function with vanishing gradient on a connected domain is a constant.** If `Ω` is
preconnected and of finite measure and the weak gradient of `u ∈ W^{1,p}(Ω)` vanishes, then `u` is
the constant Sobolev function `TauCeti.W1p.const c` for some `c`. -/
theorem W1p.exists_eq_const_of_gradient_eq_zero [IsFiniteMeasure (mu.restrict (Omega : Set E))]
    (hconn : IsPreconnected (Omega : Set E)) {u : W1p mu Omega p} (hu : W1p.gradient u = 0) :
    ∃ c : ℝ, u = W1p.const c := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu
  refine ⟨c, W1p.ext_value (Lp.ext ?_)⟩
  filter_upwards [hc, W1p.value_const_ae (mu := mu) (Omega := Omega) (p := p) c] with x h1 h2
  rw [h1, h2]

/-- On a preconnected domain, a Sobolev function with vanishing gradient and vanishing integral
over a set of positive measure is zero. -/
theorem W1p.eq_zero_of_gradient_eq_zero_of_setIntegral_eq_zero
    (hconn : IsPreconnected (Omega : Set E)) (hS : S ⊆ (Omega : Set E)) (hS0 : mu.real S ≠ 0)
    {u : W1p mu Omega p} (hu : W1p.gradient u = 0) (hint : ∫ y in S, W1p.value u y ∂mu = 0) :
    u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hu
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hS hc), setIntegral_const,
    smul_eq_mul] at hint
  obtain rfl : c = 0 := (mul_eq_zero.1 hint).resolve_left hS0
  exact W1p.ext_value (by rw [W1p.value_zero]; exact Lp.eq_zero_iff_ae_eq_zero.2 hc)

section IntegralL

variable [IsFiniteMeasure (mu.restrict (Omega : Set E))]

/-- **A Sobolev function with vanishing gradient and mean is zero.** On a preconnected domain of
finite measure, if the weak gradient of `u ∈ W^{1,p}(Ω)` and its integral over `Ω` both vanish,
then `u = 0`. If `Ω` is a null set this holds because `W^{1,p}(Ω)` is trivial. -/
theorem W1p.eq_zero_of_gradient_eq_zero_of_integralL_eq_zero
    (hconn : IsPreconnected (Omega : Set E)) {u : W1p mu Omega p} (hu : W1p.gradient u = 0)
    (hint : W1p.integralL u = 0) : u = 0 := by
  by_cases h0 : mu.real Omega = 0
  · have hae : ae (mu.restrict (Omega : Set E)) = ⊥ := ae_restrict_eq_bot.2
      ((measureReal_eq_zero_iff (isFiniteMeasure_restrict.1 inferInstance)).1 h0)
    exact W1p.ext_value (Lp.ext (hae.le Filter.eventually_bot))
  · rw [W1p.integralL_apply] at hint
    exact W1p.eq_zero_of_gradient_eq_zero_of_setIntegral_eq_zero hconn subset_rfl h0 hu hint

end IntegralL

/-- **A Sobolev function on the whole space with vanishing gradient is zero.** For `p < ∞` and a
nontrivial space `E`, if the weak gradient of `u ∈ W^{1,p}(E)` vanishes, then `u = 0`: it is
almost everywhere constant, and the only constant in `Lᵖ(E)` is zero, since `E` has infinite
measure. -/
theorem W1p.eq_zero_of_gradient_eq_zero [Nontrivial E] (hp : p ≠ ∞) {u : W1p mu ⊤ p}
    (hu : W1p.gradient u = 0) : u = 0 := by
  obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero
    (by simpa using isPreconnected_univ) hu
  simp only [Opens.coe_top, Measure.restrict_univ] at hc
  have hc0 : c = 0 := by
    refine ((memLp_const_iff (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp).1
      ((W1p.memLp_value u).ae_eq hc)).resolve_right ?_
    rw [measure_univ_of_isAddLeftInvariant]
    exact lt_irrefl _
  subst hc0
  refine W1p.ext_value (Lp.ext ?_)
  simp only [Opens.coe_top, Measure.restrict_univ]
  filter_upwards [hc] with x hx
  simp [hx]

/-- **Two Sobolev functions with the same gradient differ by a constant.** If `U ≤ V` with `U`
preconnected, and the weak gradients of `u ∈ W^{1,p}(U)` and `v ∈ W^{1,p}(V)` agree almost
everywhere on `U`, then `v` agrees almost everywhere on `U` with `u` plus a constant. -/
theorem W1p.exists_value_ae_eq_add_const_of_gradient_ae_eq_of_le {V : Opens E} (hUV : U ≤ V)
    (hU : IsPreconnected (U : Set E)) {u : W1p mu U p} {v : W1p mu V p}
    (hgrad : (W1p.gradient v : E → E) =ᵐ[mu.restrict U] W1p.gradient u) :
    ∃ e : ℝ, (W1p.value v : E → ℝ) =ᵐ[mu.restrict U] fun x ↦ W1p.value u x + e := by
  have hd : W1p.gradient (W1p.restrictL hUV v - u) = 0 := by
    rw [W1p.gradient_sub, sub_eq_zero]
    exact Lp.ext ((W1p.gradient_restrictL_ae hUV v).trans hgrad)
  obtain ⟨e, he⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hU hd
  refine ⟨e, ?_⟩
  filter_upwards [he, W1p.value_sub_ae (W1p.restrictL hUV v) u, W1p.value_restrictL_ae hUV v]
    with x h₁ h₂ h₃
  rw [← h₃]
  linarith [h₂ ▸ h₁, Pi.sub_apply (W1p.value (W1p.restrictL hUV v)) (W1p.value u) x]

/-- **Integration up to a constant on a preconnected domain.** If `Ω` is preconnected and the weak
gradient of `u ∈ W^{1,p}(Ω)` agrees almost everywhere on `Ω` with the classical gradient `∇ q` of
a function `q` that is `C¹` on `Ω`, then `u` agrees almost everywhere on `Ω` with `q + c` for some
constant `c : ℝ`. Neither boundedness of `Ω` nor global `Lᵖ` integrability of `q` is needed. -/
theorem W1p.exists_value_ae_eq_add_const_of_gradient_ae_eq
    (hconn : IsPreconnected (Omega : Set E)) {u : W1p mu Omega p} {q : E → ℝ}
    (hq : ContDiffOn ℝ 1 q Omega)
    (hgrad : (W1p.gradient u : E → E) =ᵐ[mu.restrict Omega] ∇ q) :
    ∃ c : ℝ, (W1p.value u : E → ℝ) =ᵐ[mu.restrict Omega] fun x ↦ q x + c := by
  have hsub : HasWeakFDerivOn mu Omega (fun x ↦ W1p.value u x - q x)
      (fun x ↦ innerSL ℝ (W1p.gradient u x) - innerSL ℝ (∇ q x)) :=
    (W1p.hasWeakFDerivOn u).sub (hasWeakFDerivOn_gradient_of_contDiffOn hq)
  obtain ⟨c, hc⟩ := hsub.exists_ae_eq_const_of_deriv_ae_eq_zero hconn <| by
    filter_upwards [hgrad] with x hx
    simp [hx]
  refine ⟨c, hc.mono fun x hx ↦ ?_⟩
  linarith

end TauCeti
