/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Fourier.AddCircle.RealPart
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The Poisson generator on absolutely convergent Fourier series

For coefficients with summable `(1 + |n|) * ‖a n‖`, the quotients
`(f - P_exp(-t) f) / t` converge uniformly, as `t` decreases to zero, to the Fourier
series with coefficients `|n| * a n`. The limit can therefore be taken inside a
pairing with any integrable function, including real-valued pairings. For the real part of a
Fourier series, the limit is the pairing with the real part of the series
with coefficients `|n| * a n`. Pairing a real function with itself gives its Fourier energy with
weight `|n|`. This identifies the generator in the energy inequalities for
Poisson dilation, including at the boundary time zero.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on
  the circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TauCeti

private theorem tendsto_poisson_slope_series {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (n.natAbs : ℝ) * ‖a n‖)) :
    Tendsto (fun t : ℝ ↦ ∑' n : ℤ, ((1 - Real.exp (-t * n.natAbs)) / t) •
      (a n • AddCircle.fourier n : C(UnitAddCircle, ℂ))) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, (n.natAbs : ℝ) • (a n • AddCircle.fourier n : C(UnitAddCircle, ℂ)))) := by
  apply tendsto_tsum_of_dominated_convergence ha
  · intro n
    have h : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t * n.natAbs)) / t)
        (𝓝[>] 0) (𝓝 (n.natAbs : ℝ)) := by
      simpa only [neg_neg, ← neg_div, neg_sub, neg_mul, mul_comm (n.natAbs : ℝ)] using
        ((Real.tendsto_exp_mul_sub_one_div (-(n.natAbs : ℝ))).mono_left
          (nhdsGT_le_nhdsNE 0)).neg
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
  rw [tsum_apply hv0 x, tsum_apply hb' x,
    ha.poissonDilation_tsum_fourier (Real.exp_pos _).le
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
theorem _root_.Summable.tendstoUniformly_sub_poissonDilation_div {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖)) :
    TendstoUniformly
      (fun t : ℝ ↦ fun x : UnitAddCircle ↦
        t⁻¹ • ((∑' n, a n * AddCircle.fourier n x) -
          poissonDilation (Real.exp (-t))
            (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x))
      (fun x ↦ ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) (𝓝[>] 0) := by
  let v (n : ℤ) : C(UnitAddCircle, ℂ) := a n • AddCircle.fourier n
  have hv (n : ℤ) : ‖v n‖ = ‖a n‖ := by simp [v, norm_smul, AddCircle.fourier_norm]
  obtain ⟨ha0, ha1⟩ := (summable_add_iff_of_nonneg
    (fun n : ℤ ↦ norm_nonneg (a n))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n.natAbs) (norm_nonneg (a n)))).mp
      (by simpa only [add_mul, one_mul] using ha)
  have hv1 : Summable (fun n ↦ (n.natAbs : ℝ) • v n) :=
    ha1.of_norm_bounded fun n ↦ by simp [norm_smul, hv]
  have hlim := tendsto_poisson_slope_series ha1
  have heq : ⇑(∑' n : ℤ, (n.natAbs : ℝ) • v n) =
      (fun x ↦ ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) := by
    funext x
    rw [tsum_apply hv1 x]
    simp only [v, smul_apply, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_natCast, mul_assoc]
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  rw [heq] at hu
  apply (tendstoUniformly_congr _).mp hu
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact funext (poisson_slope_tsum_apply ha0 ht)

/-- Pairing the Poisson difference quotients with any integrable scalar function
converges to the pairing with the Fourier generator. The limiting pairing is
expressed directly by Fourier coefficients. -/
theorem _root_.Summable.tendsto_integral_sub_poissonDilation_div_mul {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖))
    {g : UnitAddCircle → ℂ} (hg : Integrable g AddCircle.haarAddCircle) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ • ((∑' n, a n * AddCircle.fourier n x) -
      poissonDilation (Real.exp (-t)) (fun y ↦ ∑' n, a n * AddCircle.fourier n y) x)) *
        g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourierCoeff g (-n))) := by
  obtain ⟨ha0, ha1⟩ := (summable_add_iff_of_nonneg
    (fun n : ℤ ↦ norm_nonneg (a n))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n.natAbs) (norm_nonneg (a n)))).mp
      (by simpa only [add_mul, one_mul] using ha)
  have hf : Continuous (fun x : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier n x) :=
    continuous_tsum (fun _ ↦ by fun_prop) ha0 fun n x ↦ by
      simp [AddCircle.fourier_apply, Circle.norm_coe]
  have hG : Continuous (fun x : UnitAddCircle ↦
      ∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x) :=
    continuous_tsum (fun _ ↦ by fun_prop) ha1 fun n x ↦ by
      simp [AddCircle.fourier_apply, Circle.norm_coe]
  have hlim := ha.tendstoUniformly_sub_poissonDilation_div.tendsto_integral_smul_of_integrable
    (w := g) (μ := AddCircle.haarAddCircle) (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact ((hf.sub (continuous_poissonDilation (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht)) hf.integrable_of_compactSpace)).const_smul
          t⁻¹).aestronglyMeasurable.smul hg.aestronglyMeasurable)
    hg (by simpa only [smul_eq_mul, mul_comm] using hg.mul_continuous_of_compactSpace hG)
  have hb : Summable (fun n ↦ ‖(n.natAbs : ℂ) * a n‖) := by
    simpa only [norm_mul, Complex.norm_natCast] using ha1
  simpa only [smul_eq_mul, hb.integral_tsum_fourier_mul hg] using hlim

/-- The quadratic Poisson difference quotients converge to the Fourier energy
with weight `|n|`. The assertion concerns actual continuous representatives and
uses only absolute summability with one frequency weight. -/
theorem _root_.ContinuousMap.tendsto_integral_sub_poissonDilation_div_mul_conj
    (f : C(UnitAddCircle, ℂ))
    (hf : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖AddCircle.fourierCoeff f n‖)) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ • (f x - poissonDilation (Real.exp (-t)) f x)) *
      star (f x) ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (Complex.ofReal (∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff f n‖ ^ 2))) := by
  have hsum := ((summable_add_iff_of_nonneg
    (fun n : ℤ ↦ norm_nonneg (AddCircle.fourierCoeff f n))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n.natAbs) (norm_nonneg (AddCircle.fourierCoeff f n)))).mp
      (by simpa only [add_mul, one_mul] using hf)).1.of_norm
  have heq (x : UnitAddCircle) : (∑' n, AddCircle.fourierCoeff f n * AddCircle.fourier n x) =
      f x := by
    simpa only [smul_eq_mul] using
      (AddCircle.hasSum_fourier_series_apply_of_summable hsum x).tsum_eq
  have hlim := hf.tendsto_integral_sub_poissonDilation_div_mul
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

namespace ContinuousMap

/-- Pairing the real Poisson difference quotients with an integrable real function
converges to the Fourier pairing with the positive generator. -/
theorem tendsto_integral_sub_poissonDilation_div_mul_real
    (f : C(UnitAddCircle, ℝ))
    (hf : Summable (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n‖))
    {g : UnitAddCircle → ℝ} (hg : Integrable g AddCircle.haarAddCircle) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (f x - TauCeti.poissonDilation (Real.exp (-t)) f x)) *
      g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 ((∑' n : ℤ, (n.natAbs : ℂ) *
        AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n *
        AddCircle.fourierCoeff (fun x ↦ (g x : ℂ)) (-n)).re)) := by
  let F : C(UnitAddCircle, ℂ) := ⟨fun x ↦ (f x : ℂ), f.continuous.ofReal⟩
  have hf0 : Summable (AddCircle.fourierCoeff F) := by
    exact hf.of_norm_bounded fun n ↦
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have heq (x : UnitAddCircle) :
      (∑' n, AddCircle.fourierCoeff F n * AddCircle.fourier n x) = F x := by
    simpa only [smul_eq_mul] using
      (AddCircle.hasSum_fourier_series_apply_of_summable hf0 x).tsum_eq
  dsimp only [F, coe_mk] at heq
  have hlim := hf.tendsto_integral_sub_poissonDilation_div_mul
    (g := fun x ↦ (g x : ℂ)) hg.ofReal
  simp only [heq] at hlim
  have hcomm (t : ℝ) (ht : 0 < t) :
      TauCeti.poissonDilation (Real.exp (-t)) F =
        fun x ↦ ((TauCeti.poissonDilation (Real.exp (-t)) f x : ℝ) : ℂ) :=
    Complex.ofRealCLM.poissonDilation_comp (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by linarith)) (f.integrable _)
  dsimp only [F, coe_mk] at hcomm
  apply (Complex.continuous_re.tendsto _ |>.comp hlim).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply, hcomm t ht, Complex.real_smul,
    ← Complex.ofReal_sub, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]

/-- Pairing the Poisson difference quotients of a real continuous function with the function
itself converges to its Fourier energy with weight `|n|`, when its Fourier coefficients are
absolutely summable with weight `1 + |n|`. -/
theorem tendsto_integral_sub_poissonDilation_div_mul_self
    (f : C(UnitAddCircle, ℝ))
    (hf : Summable (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) *
      ‖AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n‖)) :
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (f x - TauCeti.poissonDilation (Real.exp (-t)) f x)) *
      f x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∑' n : ℤ, (n.natAbs : ℝ) *
        ‖AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ^ 2)) := by
  have henergy : (∑' n : ℤ, (n.natAbs : ℂ) *
      AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n *
      AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) (-n)).re =
      ∑' n : ℤ, (n.natAbs : ℝ) * ‖AddCircle.fourierCoeff (fun x ↦ (f x : ℂ)) n‖ ^ 2 := by
    rw [← Complex.ofReal_re (∑' n : ℤ, _), Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [TauCeti.fourierCoeff_ofReal_neg, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [← henergy]
  exact f.tendsto_integral_sub_poissonDilation_div_mul_real hf (f.integrable _)

end ContinuousMap

/-- Pairing the Poisson difference quotients of the real part of a Fourier series with an
integrable real function converges to the integral against the real part of the series
with coefficients `|n| * a n`. -/
theorem Summable.tendsto_integral_sub_poissonDilation_div_mul_re {a : ℤ → ℂ}
    (ha : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖a n‖))
    {g : UnitAddCircle → ℝ} (hg : Integrable g AddCircle.haarAddCircle) :
    let f := fun y : UnitAddCircle ↦ (∑' n, a n * AddCircle.fourier n y).re
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (f x - TauCeti.poissonDilation (Real.exp (-t)) f x)) *
      g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∫ x, (∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x).re * g x
        ∂AddCircle.haarAddCircle)) := by
  intro f
  have hF : Continuous (fun x : UnitAddCircle ↦ ∑' n, a n * AddCircle.fourier n x) := by
    refine continuous_tsum (fun _ ↦ by fun_prop) ha fun n x ↦ ?_
    simp only [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _))
  let Q := fun (t : ℝ) x ↦ t⁻¹ * (f x - TauCeti.poissonDilation (Real.exp (-t)) f x)
  have hu : TendstoUniformly Q
      (fun x ↦ (∑' n, (n.natAbs : ℂ) * a n * AddCircle.fourier n x).re) (𝓝[>] 0) := by
    apply (tendstoUniformly_congr _).mp ha.tendstoUniformly_sub_poissonDilation_div.re
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h := Complex.reCLM.poissonDilation_comp (Real.exp_pos (-t)).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)) hF.integrable_of_compactSpace
    simp only [Function.comp_def, Complex.reCLM_apply] at h
    simp only [Q, f, h, Complex.smul_re, Complex.sub_re, smul_eq_mul]
  have hQ : ∀ᶠ t in 𝓝[>] 0, Continuous (Q t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact continuous_const.mul (hF.re.sub (TauCeti.continuous_poissonDilation
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
      hF.re.integrable_of_compactSpace))
  simpa only [Q, smul_eq_mul] using hu.tendsto_integral_smul_of_integrable
    (hQ.mono fun _ ht ↦ ht.aestronglyMeasurable.smul hg.aestronglyMeasurable) hg
    (by simpa only [smul_eq_mul, mul_comm] using
      hg.mul_continuous_of_compactSpace (hu.continuous hQ.frequently))

namespace Finset

/-- For the real part `f` of a finite trigonometric polynomial, pairing the Poisson difference
quotients with an integrable real function converges to its pairing with the generator of `f`,
the real part of the polynomial with coefficients `|n| * a n`. -/
theorem tendsto_integral_sub_poissonDilation_div_mul_re_sum_fourier (s : Finset ℤ) (a : ℤ → ℂ)
    {g : UnitAddCircle → ℝ} (hg : Integrable g AddCircle.haarAddCircle) :
    let f := fun y : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n y).re
    Tendsto (fun t : ℝ ↦ ∫ x, (t⁻¹ * (f x - TauCeti.poissonDilation (Real.exp (-t)) f x)) *
      g x ∂AddCircle.haarAddCircle) (𝓝[>] 0)
      (𝓝 (∫ x, (∑ n ∈ s, (n.natAbs : ℂ) * a n * AddCircle.fourier n x).re * g x
        ∂AddCircle.haarAddCircle)) := by
  intro f
  let c := (s : Set ℤ).indicator a
  have hc : Summable (fun n ↦ (1 + (n.natAbs : ℝ)) * ‖c n‖) :=
    summable_of_ne_finset_zero (s := s) fun n hn ↦ by simp [c, hn]
  simpa only [f, c, sum_eq_tsum_indicator _ s (.unconditional ℤ), Set.indicator_mul_left,
    Set.indicator_mul_right _ (fun n : ℤ ↦ (n.natAbs : ℂ)) a] using
    hc.tendsto_integral_sub_poissonDilation_div_mul_re hg

end Finset
