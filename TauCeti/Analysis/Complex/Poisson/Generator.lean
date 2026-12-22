/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Fourier.AddCircle

/-!
# The Poisson generator on absolutely convergent Fourier series

For coefficients with summable `(1 + |n|) * ‖a n‖`, the quotients
`(f - P_exp(-t) f) / t` converge uniformly, as `t` decreases to zero, to the Fourier
series with coefficients `|n| * a n`. The limit can therefore be taken inside a
pairing with any integrable function. This identifies the generator in the energy
inequalities for Poisson dilation, including at the boundary time zero.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

private theorem summable_fourier_weights {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖)) :
    Summable (fun n ↦ ‖a n‖) ∧ Summable (fun n ↦ (n.natAbs : ℝ) * ‖a n‖) := by
  constructor
  · exact ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      nlinarith [norm_nonneg (a n), Nat.cast_nonneg (α := ℝ) n.natAbs]
  · exact ha.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by
      nlinarith [norm_nonneg (a n)]

private theorem tendsto_poisson_slope_series {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (n.natAbs : ℝ) * ‖a n‖)) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℤ, ((1 - Real.exp (-t * n.natAbs)) / t) •
      (a n • AddCircle.fourier n : C(UnitAddCircle, ℂ))) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, (n.natAbs : ℝ) • (a n • AddCircle.fourier n : C(UnitAddCircle, ℂ)))) := by
  apply tendsto_tsum_of_dominated_convergence ha
  · intro n
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t * n.natAbs)) (n.natAbs : ℝ) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (- (0 : ℝ) * n.natAbs)).comp 0
          ((hasDerivAt_id (0 : ℝ)).neg.mul_const (n.natAbs : ℝ))) using 1 <;>
        simp [Function.comp_def, Pi.sub_def]
    have h : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t * n.natAbs)) / t)
        (𝓝[>] 0) (𝓝 (n.natAbs : ℝ)) := by
      simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero_right
    exact h.smul_const _
  · filter_upwards [self_mem_nhdsWithin] with t ht n
    rw [norm_smul, norm_smul, AddCircle.fourier_norm, mul_one]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have h0 : 0 ≤ 1 - Real.exp (-t * n.natAbs) := by
      have := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg n.natAbs))
      linarith
    rw [Real.norm_of_nonneg (div_nonneg h0 ht.le), div_le_iff₀ ht]
    have := Real.add_one_le_exp (-t * n.natAbs)
    nlinarith

private theorem poisson_slope_tsum_apply {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ ‖a n‖)) {t : ℝ} (ht : 0 < t) (x : UnitAddCircle) :
    (∑' n : ℤ, ((1 - Real.exp (-t * n.natAbs)) / t) •
      (a n • AddCircle.fourier n : C(UnitAddCircle, ℂ))) x =
      t⁻¹ • ((∑' n, a n * AddCircle.fourier n x) -
        poissonDilation (Real.exp (-t))
          (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x) := by
  let v (n : ℤ) : C(UnitAddCircle, ℂ) := a n • AddCircle.fourier n
  have hv (n : ℤ) : ‖v n‖ = ‖a n‖ := by simp [v, norm_smul, AddCircle.fourier_norm]
  have hv0 : Summable v := ha.of_norm_bounded fun n ↦ (hv n).le
  have hb : ∀ n : ℤ, ‖Real.exp (-t * n.natAbs) • v n‖ ≤ ‖a n‖ := by
    intro n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hv]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Nat.cast_nonneg _)))
  have hb' := ha.of_norm_bounded hb
  have hm : (fun n : ℤ ↦ ((1 - Real.exp (-t * n.natAbs)) / t) • v n) =
      fun n ↦ t⁻¹ • (v n - Real.exp (-t * n.natAbs) • v n) := by
    funext n
    rw [smul_sub, smul_smul, ← sub_smul]
    congr 1
    simp only [div_eq_mul_inv]
    ring
  rw [hm, (hv0.sub hb').tsum_const_smul, hv0.tsum_sub hb']
  simp only [smul_apply, sub_apply]
  rw [show (∑' n, v n) x = ∑' n, v n x from
      (ContinuousMap.evalCLM ℂ x).map_tsum hv0,
    show (∑' n, Real.exp (-t * n.natAbs) • v n) x =
      ∑' n, (Real.exp (-t * n.natAbs) • v n) x from
      (ContinuousMap.evalCLM ℂ x).map_tsum hb',
    poissonDilation_tsum_fourier ha (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith))]
  simp only [v, smul_apply, smul_eq_mul]
  congr 2
  apply tsum_congr
  intro n
  rw [mul_comm (-t), Real.exp_natCast_mul, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The Poisson difference quotient converges uniformly to its Fourier generator.
Absolute summability with one frequency weight suffices; no finite Fourier support
or analyticity assumption is required. -/
theorem tendstoUniformly_sub_poissonDilation_div {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖)) :
    TendstoUniformly
      (fun t : ℝ ↦ fun x : UnitAddCircle ↦
        t⁻¹ • ((∑' n, a n * AddCircle.fourier n x) -
          poissonDilation (Real.exp (-t))
            (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x))
      (fun x ↦ ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) (𝓝[>] 0) := by
  let v (n : ℤ) : C(UnitAddCircle, ℂ) := a n • AddCircle.fourier n
  have hv (n : ℤ) : ‖v n‖ = ‖a n‖ := by simp [v, norm_smul, AddCircle.fourier_norm]
  obtain ⟨ha0, ha1⟩ := summable_fourier_weights ha
  have hv1 : Summable (fun n ↦ (n.natAbs : ℝ) • v n) :=
    ha1.of_norm_bounded fun n ↦ by simp [norm_smul, hv]
  have hlim := tendsto_poisson_slope_series ha1
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hlim ε hε, self_mem_nhdsWithin] with t ht ht0 x
  rw [dist_eq_norm, norm_sub_rev] at ht
  have h := (ContinuousMap.norm_coe_le_norm
    ((∑' n : ℤ, (n.natAbs : ℝ) • v n) -
      ∑' n : ℤ, ((1 - Real.exp (-t * n.natAbs)) / t) • v n) x).trans_lt ht
  rw [dist_eq_norm, ← poisson_slope_tsum_apply ha0 ht0 x]
  convert h using 1
  simp only [sub_apply]
  rw [show (∑' n, (n.natAbs : ℝ) • v n) x =
    ∑' n, ((n.natAbs : ℝ) • v n) x from (ContinuousMap.evalCLM ℂ x).map_tsum hv1]
  simp only [v, smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_natCast, mul_assoc]

/-- Pairing the Poisson difference quotients with any integrable scalar function
converges to the pairing with the Fourier generator. The limiting pairing is
expressed directly by Fourier coefficients. -/
theorem tendsto_integral_sub_poissonDilation_div_mul {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖))
    {g : UnitAddCircle → ℂ} (hg : Integrable g AddCircle.haarAddCircle) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ • ((∑' n, a n * AddCircle.fourier n x) -
      poissonDilation (Real.exp (-t)) (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x)) *
        g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourierCoeff g (-n))) := by
  obtain ⟨ha0, ha1⟩ := summable_fourier_weights ha
  have hf : Continuous (fun x : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier n x) :=
    continuous_tsum (fun _ ↦ by fun_prop) ha0 fun n x ↦ by
      simp [AddCircle.fourier_apply, Circle.norm_coe]
  have hG : Continuous (fun x : UnitAddCircle ↦
      ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) :=
    continuous_tsum (fun _ ↦ by fun_prop) ha1 fun n x ↦ by
      simp [AddCircle.fourier_apply, Circle.norm_coe]
  have hlim := (tendstoUniformly_sub_poissonDilation_div ha).tendsto_integral_smul_of_integrable
    (w := g) (μ := AddCircle.haarAddCircle) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hf.sub (continuous_poissonDilation (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) hf.integrable_of_compactSpace)).const_smul
          t⁻¹).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    hg (by simpa only [smul_eq_mul, mul_comm] using hg.mul_continuous_of_compactSpace hG)
  have hF (n : ℤ) : Integrable
      (fun x : UnitAddCircle ↦ ((n.natAbs : ℂ) * a n * AddCircle.fourier n x) * g x)
        AddCircle.haarAddCircle := by
    simpa only [mul_comm] using hg.mul_continuous_of_compactSpace
      (show Continuous (fun x : UnitAddCircle ↦
        (n.natAbs : ℂ) * a n * AddCircle.fourier n x) by fun_prop)
  have hnorm : Summable (fun n : ℤ ↦ ∫ x : UnitAddCircle,
      ‖((n.natAbs : ℂ) * a n * AddCircle.fourier n x) * g x‖
        ∂AddCircle.haarAddCircle) := by
    simpa only [norm_mul, Complex.norm_natCast, AddCircle.fourier_apply, Circle.norm_coe,
      mul_one, integral_const_mul] using ha1.mul_right (∫ x, ‖g x‖ ∂AddCircle.haarAddCircle)
  have hpair : (∫ x : UnitAddCircle,
      (∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) * g x
        ∂AddCircle.haarAddCircle) =
      ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourierCoeff g (-n) := by
    simp_rw [← tsum_mul_right]
    rw [← integral_tsum_of_summable_integral_norm hF hnorm]
    apply tsum_congr
    intro n
    rw [AddCircle.fourierCoeff, neg_neg, ← integral_const_mul]
    congr 1
    funext x
    simp only [smul_eq_mul, mul_assoc]
  simpa only [smul_eq_mul, hpair] using hlim

/-- The quadratic Poisson difference quotients converge to the Fourier energy
with weight `|n|`. The assertion concerns actual continuous representatives and
uses only absolute summability with one frequency weight. -/
theorem _root_.ContinuousMap.tendsto_integral_sub_poissonDilation_div_mul_conj
    (f : C(UnitAddCircle, ℂ))
    (hf : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖AddCircle.fourierCoeff f n‖)) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ • (f x - poissonDilation (Real.exp (-t)) f x)) *
      star (f x) ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (Complex.ofReal (∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff f n‖ ^ 2))) := by
  have hsum := (summable_fourier_weights hf).1.of_norm
  have heq (x : UnitAddCircle) : (∑' n, AddCircle.fourierCoeff f n * AddCircle.fourier n x) =
      f x := by
    simpa only [smul_eq_mul] using
      (AddCircle.hasSum_fourier_series_apply_of_summable hsum x).tsum_eq
  have hlim := tendsto_integral_sub_poissonDilation_div_mul hf
    (g := fun x ↦ star (f x))
    (show Continuous (fun x ↦ star (f x)) by fun_prop).integrable_of_compactSpace
  simp only [heq, fourierCoeff_star, neg_neg] at hlim
  have henergy : (∑' n : ℤ, (n.natAbs : ℂ) * AddCircle.fourierCoeff f n *
      star (AddCircle.fourierCoeff f n)) =
      Complex.ofReal (∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff f n‖ ^ 2) := by
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    simp only [RCLike.star_def, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  simpa only [henergy] using hlim

end TauCeti
