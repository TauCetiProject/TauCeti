/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.LowerSemicontinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy
import TauCeti.Probability.Concentration.Poincare.CompactSupport

/-!
# The logarithmic Sobolev inequality in divergence form

The logarithmic Sobolev inequality `Ent_μ(f²) ≤ 2C ∫ ‖∇f‖² dμ` of
`MeasureTheory.Measure.LogSobolevInequality` is required of smooth test functions, and extends to
continuously differentiable functions with compact support
(`MeasureTheory.Measure.LogSobolevInequality.apply_of_hasCompactSupport`). This file extends it to
probability densities. If `μ` is a probability measure on a finite-dimensional real inner product
space and `h` is a positive continuously differentiable density with `∫ h dμ = 1`, then

`KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)`,

where `I(h μ ‖ μ) = ∫ ‖∇h‖²/h dμ` is the relative Fisher information
(`MeasureTheory.Measure.relativeFisherInformation`). No boundedness of `h` or of its gradient is
assumed: the densities of Gaussian laws against one another can be unbounded, and so can those of
a Gaussian law tilted by a function with Lipschitz gradient.

The proof applies the inequality to the compactly supported `C¹` functions `gₙ` of
`TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le`, which converge to `√h`
pointwise and in `L²(μ)` and, when `√h` has finite energy, also with their derivatives in
`L²(μ)`. It passes to the limit with the lower semicontinuity of the divergence (Fatou's lemma) on
the left and with `L²` convergence on the right. Positivity of `h` makes `√h` continuously
differentiable; densities with zeros are not treated.

For `C ≤ 0` the conclusion says that the divergence vanishes, since then the right side is `0`
whatever the Fisher information is.

## Main results

* `MeasureTheory.Measure.LogSobolevInequality.klDiv_withDensity_le_relativeFisherInformation`: the
  divergence form `KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)` for positive continuously differentiable
  probability densities `h`.
* `MeasureTheory.Measure.LogSobolevInequality.klDiv_tilted_le`: its form for the exponential
  tilt `μ.tilted F` by a continuously differentiable potential `F`, whose relative score is `∇F`:
  `KL(μ.tilted F ‖ μ) ≤ (C/2) ∫ ‖∇F‖² d(μ.tilted F)`.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
* D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren **348**, Springer, 2014, Chapter 5 (the inequality written with the Fisher
  information).
-/

public section

open Filter MeasureTheory InformationTheory
open scoped ContDiff Topology ENNReal Gradient

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [FiniteDimensional ℝ E] in
/-- The divergence form of the inequality for a `C¹` function `f` with compact support, normalised
by its mass `m = ∫ f² dμ > 0`: `KL((f²/m) μ ‖ μ) ≤ 2C ∫ ‖∇f‖² dμ / m`. -/
private lemma LogSobolevInequality.klDiv_withDensity_sq_div_le {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hμ : LogSobolevInequality μ C) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (hm : 0 < ∫ x, f x ^ 2 ∂μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x ^ 2 / ∫ y, f y ^ 2 ∂μ)) μ ≤
      ENNReal.ofReal (2 * C * (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ) / ∫ x, f x ^ 2 ∂μ) := by
  have hfcont := hf.continuous
  have hent := entropy_eq_mul_toReal_klDiv μ (.of_forall fun x ↦ sq_nonneg (f x))
    (Continuous.integrable_of_hasCompactSupport (f := fun x ↦ f x ^ 2) (by fun_prop)
      (hfc.comp_left (g := fun u : ℝ ↦ u ^ 2) (by simp)))
    (Continuous.integrable_of_hasCompactSupport (f := fun x ↦ f x ^ 2 * Real.log (f x ^ 2))
      (Real.continuous_mul_log.comp (hfcont.pow 2))
      (hfc.comp_left (g := fun u : ℝ ↦ u ^ 2 * Real.log (u ^ 2)) (by simp)))
  set m := ∫ x, f x ^ 2 ∂μ
  -- The density `f²/m` is bounded, so the divergence is finite.
  have hgc : Continuous fun x ↦ f x ^ 2 / m := (hf.continuous.pow 2).div_const m
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support
    (hfc.comp_left (g := fun u : ℝ ↦ u ^ 2 / m) (by simp))
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x ^ 2 / m)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hgc.aestronglyMeasurable _
      (.of_forall hM)).2
  have hfin : klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x ^ 2 / m)) μ ≠ ⊤ := by
    refine TauCeti.klDiv_ne_top_of_le_smul (c := M.toNNReal) ?_
    calc μ.withDensity (fun x ↦ ENNReal.ofReal (f x ^ 2 / m))
        ≤ μ.withDensity fun _ ↦ ENNReal.ofReal M :=
          withDensity_mono (.of_forall fun x ↦ ENNReal.ofReal_le_ofReal
            ((Real.le_norm_self _).trans (hM x)))
      _ = M.toNNReal • μ := by
          rw [withDensity_const, ENNReal.smul_def, ENNReal.ofNNReal_toNNReal]
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hm).2 ?_)
  rw [mul_comm, ← hent]
  exact hμ.apply_of_hasCompactSupport hf hfc

omit [FiniteDimensional ℝ E] in
/-- Lower semicontinuity of the divergence along compactly supported `C¹` functions `gₙ` that
converge pointwise to a square root `s` of a probability density `h`, with masses
`∫ gₙ² dμ → 1`: `KL(h μ ‖ μ)` is at most the `liminf` of the bounds
`2C ∫ ‖∇gₙ‖² dμ / ∫ gₙ² dμ` that the inequality gives for the normalised densities
`gₙ² / ∫ gₙ² dμ`. -/
private lemma LogSobolevInequality.klDiv_withDensity_le_liminf {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hμ : LogSobolevInequality μ C) {s h : E → ℝ}
    (hsh : ∀ x, s x ^ 2 = h x) (hint : ∫ x, h x ∂μ = 1) {g : ℕ → E → ℝ}
    (hg : ∀ n, ContDiff ℝ 1 (g n) ∧ HasCompactSupport (g n))
    (hpt : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (s x)))
    (hm : Tendsto (fun n ↦ ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 1)) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ ≤
      liminf (fun n ↦ ENNReal.ofReal (2 * C * (∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ) /
        ∫ x, g n x ^ 2 ∂μ)) atTop := by
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_integral_ne_zero (by simp [hint])).2
  -- The normalised densities `gₙ² / mₙ`, with `mₙ = ∫ gₙ² dμ`, converge to `h`.
  set m : ℕ → ℝ := fun n ↦ ∫ x, g n x ^ 2 ∂μ
  set d : ℕ → E → ℝ := fun n x ↦ g n x ^ 2 / m n
  have hdc (n : ℕ) : Continuous (d n) := ((hg n).1.continuous.pow 2).div_const _
  have : ∀ n, IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (d n x)) := fun n ↦
    isFiniteMeasure_withDensity_ofReal ((hdc n).integrable_of_hasCompactSupport
      ((hg n).2.comp_left (g := fun u : ℝ ↦ u ^ 2 / m n) (by simp))).2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((μ.withDensity fun y ↦
      ENNReal.ofReal (d n y)).rnDeriv μ x).toReal) atTop (𝓝 (h x)) := by
    have hrn := ae_all_iff.2 fun n ↦ rnDeriv_withDensity₀ μ
      (hdc n).measurable.ennreal_ofReal.aemeasurable
    filter_upwards [hrn] with x hrnx
    have hdx := ((hpt x).pow 2).div hm one_ne_zero
    rw [div_one, hsh] at hdx
    refine hdx.congr fun n ↦ ?_
    rw [hrnx n, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _))]
    rfl
  refine (TauCeti.klDiv_withDensity_le_liminf hlim).trans (liminf_le_liminf ?_)
  filter_upwards [hm.eventually (lt_mem_nhds one_pos)] with n hn
  exact hμ.klDiv_withDensity_sq_div_le (hg n).1 (hg n).2 hn

/-- For `C ≤ 0` the inequality forces `KL(h μ ‖ μ) = 0` for every probability density `h` with a
`C¹` square root `s` in `L²(μ)`: every bound `2C ∫ ‖∇gₙ‖² dμ / ∫ gₙ² dμ` vanishes. -/
private lemma LogSobolevInequality.klDiv_withDensity_eq_zero_of_nonpos {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hμ : LogSobolevInequality μ C) (hC : C ≤ 0) {s h : E → ℝ}
    (hs : ContDiff ℝ 1 s) (hsh : ∀ x, s x ^ 2 = h x) (hint : ∫ x, h x ∂μ = 1)
    (hsL : MemLp s 2 μ) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ = 0 := by
  have hmem : ∀ i ≤ 0, MemLp (iteratedFDeriv ℝ i s) 2 μ := fun i hi ↦ by
    rw [Nat.le_zero.1 hi]
    exact TauCeti.memLp_iteratedFDeriv_zero_iff.2 hsL
  obtain ⟨g, hg, -, hgL, hlim, hpt⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le (μ := μ)
      ENNReal.ofNat_ne_top hs 0 bot_le hmem
  have hm := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 0 le_rfl)
    (fun n ↦ hgL n 0 le_rfl) (hlim 0 le_rfl)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs, hsh, hint] at hm
  refine le_antisymm ((hμ.klDiv_withDensity_le_liminf hsh hint hg hpt hm).trans
    ((liminf_congr (.of_forall fun n ↦ ?_)).trans (liminf_const 0)).le) zero_le
  exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **The logarithmic Sobolev inequality in divergence form.** Let `μ` be a probability measure on
a finite-dimensional real inner product space satisfying the logarithmic Sobolev inequality with
constant `C`, and let `h` be a positive continuously differentiable density with `∫ h dμ = 1`. Then
`KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)`, where `I(h μ ‖ μ) = ∫ ‖∇h‖²/h dμ` is the relative Fisher
information. Neither `h` nor its gradient need be bounded. For `C ≤ 0` the right side is `0`, and
the divergence vanishes. -/
theorem LogSobolevInequality.klDiv_withDensity_le_relativeFisherInformation {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hμ : LogSobolevInequality μ C) {h : E → ℝ}
    (hh : ContDiff ℝ 1 h) (hpos : ∀ x, 0 < h x) (hint : ∫ x, h x ∂μ = 1) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ ≤
      ENNReal.ofReal (C / 2) * μ.relativeFisherInformation h := by
  -- Write `h = s²` with `s = √h`, which is `C¹` because `h` is positive.
  set s : E → ℝ := fun x ↦ √(h x)
  have hs : ContDiff ℝ 1 s := hh.sqrt fun x ↦ (hpos x).ne'
  have hsh (x : E) : s x ^ 2 = h x := Real.sq_sqrt (hpos x).le
  have hsL : MemLp s 2 μ := (memLp_two_iff_integrable_sq hs.continuous.aestronglyMeasurable).2
    (by simpa only [hsh] using Integrable.of_integral_ne_zero (f := h) (μ := μ) (by simp [hint]))
  rcases le_or_gt C 0 with hC | hC
  · rw [hμ.klDiv_withDensity_eq_zero_of_nonpos hC hs hsh hint hsL]
    exact zero_le
  have hng (x : E) : ‖∇ s x‖ₑ = ‖fderiv ℝ s x‖ₑ := by
    rw [← toDual_gradient, LinearIsometryEquiv.eNorm_map]
  have hI : μ.relativeFisherInformation h = 4 * ∫⁻ x, ‖fderiv ℝ s x‖ₑ ^ 2 ∂μ := by
    rw [← funext hsh, relativeFisherInformation_sq μ
      (.of_forall (hs.differentiable one_ne_zero))
      (.of_forall fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne')]
    simp_rw [hng]
  rw [hI]
  by_cases hfin : ∫⁻ x, ‖fderiv ℝ s x‖ₑ ^ 2 ∂μ = ⊤
  · rw [hfin, ENNReal.mul_top (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
    exact le_top
  -- For finite energy, the bounds converge to `2C ∫ ‖∇s‖² dμ = (C/2) I(h μ ‖ μ)`.
  have hDs := (hs.continuous_fderiv one_ne_zero).aestronglyMeasurable
    |>.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 hfin)
  have hmem := TauCeti.memLp_iteratedFDeriv_le_one (𝕜 := ℝ) hsL hDs
  obtain ⟨g, hg, -, hgL, hlim, hpt⟩ :=
    TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le (μ := μ)
      ENNReal.ofNat_ne_top hs 1 le_rfl hmem
  have hm := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 0 zero_le_one)
    (fun n ↦ hgL n 0 zero_le_one) (hlim 0 zero_le_one)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs, hsh, hint] at hm
  have hnum := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
    (fun n ↦ hgL n 1 le_rfl) (hlim 1 le_rfl)
  simp only [norm_iteratedFDeriv_one] at hnum
  refine (hμ.klDiv_withDensity_le_liminf hsh hint hg hpt hm).trans_eq <|
    ((ENNReal.continuous_ofReal.tendsto _).comp
      ((hnum.const_mul (2 * C)).div hm one_ne_zero)).liminf_eq.trans ?_
  rw [(hDs.integrable_norm_pow two_ne_zero).lintegral_enorm_pow_eq_ofReal_integral, div_one,
    ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- **The logarithmic Sobolev inequality for an exponential tilt.** Let `μ` be a probability measure
on a finite-dimensional real inner product space satisfying the logarithmic Sobolev inequality with
constant `C`, and let `F` be continuously differentiable with `exp ∘ F` integrable. Then the tilt
`μ.tilted F`, whose density with respect to `μ` is proportional to `exp F`, satisfies
`KL(μ.tilted F ‖ μ) ≤ (C/2) ∫ ‖∇F‖² d(μ.tilted F)`. Neither `F` nor `∇F` need be bounded. -/
theorem LogSobolevInequality.klDiv_tilted_le {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ}
    (hμ : LogSobolevInequality μ C) {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    (hexp : Integrable (fun x ↦ Real.exp (F x)) μ) :
    klDiv (μ.tilted F) μ ≤ ENNReal.ofReal (C / 2) * ∫⁻ x, ‖∇ F x‖ₑ ^ 2 ∂μ.tilted F := by
  have hZ := integral_exp_pos hexp
  set h : E → ℝ := fun x ↦ Real.exp (F x) / ∫ y, Real.exp (F y) ∂μ
  have hh : ContDiff ℝ 1 h := (Real.contDiff_exp.comp hF).div_const _
  have hlog : (fun x ↦ Real.log (h x)) = fun x ↦ F x - Real.log (∫ y, Real.exp (F y) ∂μ) := by
    funext x
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hgrad : ∇ (fun x ↦ Real.log (h x)) = ∇ F := by
    funext x
    simp only [hlog, gradient, fderiv_sub_const]
  have hint : ∫ x, h x ∂μ = 1 := by
    simp only [h, integral_div]
    exact div_self hZ.ne'
  have htilt : μ.tilted F = μ.withDensity fun x ↦ ENNReal.ofReal (h x) := rfl
  have := hμ.klDiv_withDensity_le_relativeFisherInformation hh
    (fun x ↦ div_pos (Real.exp_pos _) hZ) hint
  rwa [relativeFisherInformation_eq_lintegral_gradient_log μ (hh.differentiable one_ne_zero),
    hgrad, ← htilt] at this

end MeasureTheory.Measure
