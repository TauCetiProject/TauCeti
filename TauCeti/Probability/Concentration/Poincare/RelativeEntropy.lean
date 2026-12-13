/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.FisherInformation.Relative
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.InformationTheory.KullbackLeibler.LowerSemicontinuous
import TauCeti.MeasureTheory.Integral.Entropy.RelativeEntropy

/-!
# The logarithmic Sobolev inequality in divergence form

The logarithmic Sobolev inequality `Ent_μ(f²) ≤ 2C ∫ ‖∇f‖² dμ` of
`MeasureTheory.Measure.LogSobolevInequality` is required of smooth test functions. This file
extends it to two wider classes.

First, to continuously differentiable functions with compact support, on a finite measure: such a
function is approximated uniformly, together with its derivative, by smooth compactly supported
functions, and every term of the inequality passes to the limit.

Second, to probability densities. If `μ` is a probability measure on a finite-dimensional real
inner product space and `h` is a positive continuously differentiable density with `∫ h dμ = 1`,
then

`KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)`,

where `I(h μ ‖ μ) = ∫ ‖∇h‖²/h dμ` is the relative Fisher information
(`TauCeti.relativeFisherInformation`). No boundedness of `h` or of its gradient is assumed: the
densities of Gaussian laws against one another are unbounded, and so are those of a Gaussian law
tilted by a function with Lipschitz gradient. The proof applies the inequality to
`fₙ = χ(·/(n+1)) √h`, with `χ` a smooth cut-off equal to `1` on the unit ball, and passes to the
limit with the lower semicontinuity of the divergence (Fatou's lemma) on the left and dominated
convergence on the right. Positivity of `h` makes `√h` continuously differentiable; densities with
zeros are not treated.

For `C ≤ 0` the conclusion says that the divergence vanishes, since then the right side is `0`
whatever the Fisher information is.

## Main results

* `MeasureTheory.Measure.LogSobolevInequality.apply_of_hasCompactSupport`: the inequality holds
  for continuously differentiable functions with compact support.
* `MeasureTheory.Measure.LogSobolevInequality.klDiv_withDensity_le_relativeFisherInformation`: the
  divergence form `KL(h μ ‖ μ) ≤ (C/2) I(h μ ‖ μ)` for positive continuously differentiable
  probability densities `h`.

## References

* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
* D. Bakry, I. Gentil, M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren **348**, Springer, 2014, Chapter 5 (the inequality written with the Fisher
  information).
-/

public section

open Filter MeasureTheory InformationTheory Metric Set TopologicalSpace
open scoped ContDiff Topology ENNReal Gradient Distributions

namespace MeasureTheory.Measure

section CompactSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **The logarithmic Sobolev inequality for `C¹` functions with compact support.** On a finite
measure, a logarithmic Sobolev inequality required of smooth test functions also holds for every
continuously differentiable function with compact support: such a function is a uniform limit,
together with its derivative, of smooth functions with compact support. -/
theorem LogSobolevInequality.apply_of_hasCompactSupport {μ : Measure E} [IsFiniteMeasure μ]
    {C : ℝ} (h : LogSobolevInequality μ C) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  -- Smooth approximations within `1 / (n + 1)` of `f` and of its derivative.
  have hex (n : ℕ) : ∃ φ : 𝓓((⊤ : Opens E), ℝ), ∀ x, dist (φ x) (f x) ≤ 1 / (n + 1) ∧
      dist (fderiv ℝ φ x) (fderiv ℝ f x) ≤ 1 / (n + 1) := by
    obtain ⟨φ, -, hφ⟩ := hf.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⊤)
      hfc.isCompact subset_rfl one_pos (by simp) Nat.one_div_pos_of_nat
    exact ⟨φ, hφ⟩
  choose φ hφ using hex
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨M', hM'⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hφf (x : E) : Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).1) hε)
  have hDφf (x : E) : Tendsto (fun n ↦ ‖fderiv ℝ (φ n) x‖) atTop (𝓝 ‖fderiv ℝ f x‖) :=
    (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).2) hε)).norm
  -- Bounds on the approximations and on the integrands, uniform in `n`.
  have hφb (n : ℕ) (x : E) : ‖φ n x‖ ≤ M + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).1.trans (hle n))).trans
      (by linarith [hM x])
  have hDφb (n : ℕ) (x : E) : ‖fderiv ℝ (φ n) x‖ ≤ M' + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).2.trans (hle n))).trans
      (by linarith [hM' x])
  have hsqlog : Continuous fun u : ℝ ↦ u ^ 2 * Real.log (u ^ 2) :=
    Real.continuous_mul_log.comp (continuous_pow 2)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) (M + 1)).exists_bound_of_continuousOn
    hsqlog.continuousOn
  have hsqb (n : ℕ) (x : E) : ‖φ n x ^ 2‖ ≤ (M + 1) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hφb n x) 2
  have hlogb (n : ℕ) (x : E) : ‖φ n x ^ 2 * Real.log (φ n x ^ 2)‖ ≤ B :=
    hB _ (mem_closedBall_zero_iff.2 (hφb n x))
  have hDb (n : ℕ) (x : E) : ‖‖fderiv ℝ (φ n) x‖ ^ 2‖ ≤ (M' + 1) ^ 2 := by
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDφb n x) 2
  have hsqm (n : ℕ) : AEStronglyMeasurable (fun x ↦ φ n x ^ 2) μ :=
    ((φ n).continuous.pow 2).aestronglyMeasurable
  have hlogm (n : ℕ) : AEStronglyMeasurable (fun x ↦ φ n x ^ 2 * Real.log (φ n x ^ 2)) μ :=
    (hsqlog.comp (φ n).continuous).aestronglyMeasurable
  have hDφc (n : ℕ) : Continuous fun x ↦ ‖fderiv ℝ (φ n) x‖ :=
    ((φ n).contDiff.continuous_fderiv (by simp)).norm
  -- The inequality for each smooth approximation.
  have hLSI (n : ℕ) :
      entropy μ (fun x ↦ φ n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2 ∂μ :=
    h.apply _ (φ n).contDiff
      (MemLp.of_bound (hDφc n).aestronglyMeasurable (M' + 1)
        (.of_forall fun x ↦ (norm_norm (fderiv ℝ (φ n) x)).trans_le (hDφb n x)))
      (Integrable.of_bound (hsqm n) _ (.of_forall (hsqb n)))
      (Integrable.of_bound (hlogm n) _ (.of_forall (hlogb n)))
  -- Every term converges by dominated convergence.
  have h1 := tendsto_integral_filter_of_norm_le_const (μ := μ) (.of_forall hsqm)
    ⟨_, .of_forall fun n ↦ .of_forall (hsqb n)⟩ (.of_forall fun x ↦ (hφf x).pow 2)
  have h2 := tendsto_integral_filter_of_norm_le_const (μ := μ) (.of_forall hlogm)
    ⟨_, .of_forall fun n ↦ .of_forall (hlogb n)⟩
    (.of_forall fun x ↦ (hsqlog.tendsto _).comp (hφf x))
  have h3 := tendsto_integral_filter_of_norm_le_const (μ := μ)
    (.of_forall fun n ↦ ((hDφc n).pow 2).aestronglyMeasurable)
    ⟨_, .of_forall fun n ↦ .of_forall (hDb n)⟩ (.of_forall fun x ↦ (hDφf x).pow 2)
  have hent : Tendsto (fun n ↦ entropy μ (fun x ↦ φ n x ^ 2)) atTop
      (𝓝 (entropy μ (fun x ↦ f x ^ 2))) := by
    simp only [entropy_def]
    exact h2.sub ((Real.continuous_mul_log.tendsto _).comp h1)
  exact le_of_tendsto_of_tendsto' hent (h3.const_mul (2 * C)) hLSI

end CompactSupport

section CutOff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The smooth bump equal to `1` on the unit ball and to `0` outside the ball of radius `2`. -/
private noncomputable def bump : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off `x ↦ χ(x/(n+1))`, equal to `1` on the ball of radius `n + 1`. -/
private noncomputable def cutoff (n : ℕ) (x : E) : ℝ := bump (E := E) (((n : ℝ) + 1)⁻¹ • x)

private lemma cutoff_nonneg (n : ℕ) (x : E) : 0 ≤ cutoff n x := by
  unfold cutoff
  exact (bump (E := E)).nonneg

private lemma cutoff_le_one (n : ℕ) (x : E) : cutoff n x ≤ 1 := by
  unfold cutoff
  exact (bump (E := E)).le_one

private lemma contDiff_cutoff (n : ℕ) : ContDiff ℝ ∞ (cutoff (E := E) n) := by
  unfold cutoff
  exact (bump (E := E)).contDiff.comp (contDiff_const_smul _)

private lemma hasCompactSupport_cutoff [FiniteDimensional ℝ E] (n : ℕ) :
    HasCompactSupport (cutoff (E := E) n) := by
  unfold cutoff
  exact (bump (E := E)).hasCompactSupport.comp_smul (inv_ne_zero (by positivity))

/-- Near each point, the cut-offs are eventually equal to `1`. -/
private lemma eventually_cutoff_eventuallyEq_one (x : E) :
    ∀ᶠ n : ℕ in atTop, cutoff n =ᶠ[𝓝 x] 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
  have hpos : (0 : ℝ) < n + 1 := by positivity
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hn.trans (lt_add_one _)))]
    with y hy
  refine (bump (E := E)).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
    inv_mul_le_iff₀ hpos]
  simpa [bump] using (mem_ball_zero_iff.1 hy).le

/-- The derivatives of the cut-offs are bounded uniformly in `n`. -/
private lemma exists_norm_fderiv_cutoff_le [FiniteDimensional ℝ E] :
    ∃ K, ∀ (n : ℕ) (x : E), ‖fderiv ℝ (cutoff n) x‖ ≤ K := by
  obtain ⟨K, hK⟩ := ((bump (E := E)).contDiff (n := 1).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support ((bump (E := E)).hasCompactSupport.fderiv ℝ)
  refine ⟨K, fun n x ↦ ?_⟩
  have hpos : (0 : ℝ) < n + 1 := by positivity
  unfold cutoff
  rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  calc _ ≤ 1 * K := mul_le_mul (inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)]))
        (hK _) (norm_nonneg _) zero_le_one
    _ = K := one_mul K

/-- The derivative of a cut-off product is controlled by the derivative of the factor and by the
factor itself, uniformly in `n`. -/
private lemma norm_fderiv_cutoff_mul_le {s : E → ℝ} (hs : Differentiable ℝ s) {K : ℝ}
    (hK : ∀ (n : ℕ) (x : E), ‖fderiv ℝ (cutoff n) x‖ ≤ K) (n : ℕ) (x : E) :
    ‖fderiv ℝ (fun y ↦ cutoff n y * s y) x‖ ≤ ‖fderiv ℝ s x‖ + K * |s x| := by
  rw [fderiv_fun_mul ((contDiff_cutoff n).differentiable (by simp) x) (hs x)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (cutoff_nonneg n x), Real.norm_eq_abs,
    mul_comm |s x|]
  gcongr
  · exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_le_one n x)
  · exact hK n x

private lemma sq_cutoff_mul_le (n : ℕ) (s : E → ℝ) (x : E) : (cutoff n x * s x) ^ 2 ≤ s x ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (cutoff_nonneg n x) (cutoff_le_one n x))

end CutOff

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [OpensMeasurableSpace E]

omit [FiniteDimensional ℝ E] in
/-- The masses of the cut-off products converge to that of the factor. -/
private lemma tendsto_integral_cutoff_mul_sq {μ : Measure E} {s : E → ℝ} (hs : Continuous s)
    (hi : Integrable (fun x ↦ s x ^ 2) μ) :
    Tendsto (fun n ↦ ∫ x, (cutoff n x * s x) ^ 2 ∂μ) atTop (𝓝 (∫ x, s x ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (((contDiff_cutoff n).continuous.mul hs).pow 2).aestronglyMeasurable) hi
    (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_cutoff_mul_le n s x
  · exact tendsto_const_nhds.congr' ((eventually_cutoff_eventuallyEq_one x).mono fun n hn ↦ by
      simp only [hn.eq_of_nhds, Pi.one_apply, one_mul])

/-- The energies of the cut-off products converge to that of the factor, when it is finite. -/
private lemma tendsto_integral_norm_fderiv_cutoff_mul_sq {μ : Measure E} {s : E → ℝ}
    (hs : ContDiff ℝ 1 s) (hi : Integrable (fun x ↦ s x ^ 2) μ)
    (hDs : Integrable (fun x ↦ ‖fderiv ℝ s x‖ ^ 2) μ) :
    Tendsto (fun n ↦ ∫ x, ‖fderiv ℝ (fun y ↦ cutoff n y * s y) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ s x‖ ^ 2 ∂μ)) := by
  obtain ⟨K, hK⟩ := exists_norm_fderiv_cutoff_le (E := E)
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ 2 * ‖fderiv ℝ s x‖ ^ 2 + 2 * K ^ 2 * s x ^ 2)
    (fun n ↦ (((((contDiff_cutoff n).of_le (by simp)).mul hs).continuous_fderiv
      one_ne_zero).norm.pow 2).aestronglyMeasurable)
    ((hDs.const_mul 2).add (hi.const_mul _)) (fun n ↦ .of_forall fun x ↦ ?_)
    (.of_forall fun x ↦ ?_)
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := norm_fderiv_cutoff_mul_le (hs.differentiable one_ne_zero) hK n x
    calc _ ≤ (‖fderiv ℝ s x‖ + K * |s x|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ _ := by
        rw [← sq_abs (s x)]
        nlinarith [sq_nonneg (‖fderiv ℝ s x‖ - K * |s x|)]
  · refine tendsto_const_nhds.congr' ((eventually_cutoff_eventuallyEq_one x).mono fun n hn ↦ ?_)
    have heq : (fun y ↦ cutoff n y * s y) =ᶠ[𝓝 x] s :=
      hn.mono fun y hy ↦ by simp only [hy, Pi.one_apply, one_mul]
    simp only [heq.fderiv_eq]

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
  -- The density `f²/m` is continuous with compact support, so the divergence is finite.
  have hgc : Continuous fun x ↦ f x ^ 2 / m := (hf.continuous.pow 2).div_const m
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support
    (hfc.comp_left (g := fun u : ℝ ↦ u ^ 2 / m) (by simp))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℝ) M).exists_bound_of_continuousOn
    continuous_klFun.continuousOn
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f x ^ 2 / m)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound hgc.aestronglyMeasurable _
      (.of_forall hM)).2
  have hac := withDensity_absolutelyContinuous μ (fun x ↦ ENNReal.ofReal (f x ^ 2 / m))
  have hfin : klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (f x ^ 2 / m)) μ ≠ ⊤ := by
    refine klDiv_ne_top hac ((integrable_klFun_rnDeriv_iff hac).1 ?_)
    refine (Integrable.of_bound (continuous_klFun.comp hgc).aestronglyMeasurable B
      (.of_forall fun x ↦ hB _ (mem_closedBall_zero_iff.2 (hM x)))).congr ?_
    filter_upwards [rnDeriv_withDensity₀ μ hgc.measurable.ennreal_ofReal.aemeasurable] with x hx
    rw [Function.comp_apply, hx, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hm.le)]
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hm).2 ?_)
  rw [mul_comm, ← hent]
  exact hμ.apply_of_hasCompactSupport hf hfc

/-- Lower semicontinuity of the divergence along the truncations `fₙ = χ(·/(n+1)) s` of a `C¹`
square root `s` of a probability density `h`: `KL(h μ ‖ μ)` is at most the `liminf` of the bounds
`2C ∫ ‖∇fₙ‖² dμ / ∫ fₙ² dμ` that the inequality gives for the normalised truncations. -/
private lemma LogSobolevInequality.klDiv_withDensity_le_liminf_cutoff {μ : Measure E}
    [IsProbabilityMeasure μ] {C : ℝ} (hμ : LogSobolevInequality μ C) {s h : E → ℝ}
    (hs : ContDiff ℝ 1 s) (hsh : ∀ x, s x ^ 2 = h x) (hint : ∫ x, h x ∂μ = 1) :
    klDiv (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) μ ≤
      liminf (fun n ↦ ENNReal.ofReal
        (2 * C * (∫ x, ‖fderiv ℝ (fun y ↦ cutoff n y * s y) x‖ ^ 2 ∂μ) /
          ∫ x, (cutoff n x * s x) ^ 2 ∂μ)) atTop := by
  have hhi : Integrable h μ := Integrable.of_integral_ne_zero (by simp [hint])
  have hsi : Integrable (fun x ↦ s x ^ 2) μ := by simpa only [hsh] using hhi
  have : IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (h x)) :=
    isFiniteMeasure_withDensity_ofReal hhi.2
  -- The truncations `fₙ` and their masses `mₙ = ∫ fₙ² dμ → 1`.
  set f : ℕ → E → ℝ := fun n x ↦ cutoff n x * s x
  set m : ℕ → ℝ := fun n ↦ ∫ x, f n x ^ 2 ∂μ
  have hm : Tendsto m atTop (𝓝 1) := by
    simpa [m, f, hsh, hint] using tendsto_integral_cutoff_mul_sq hs.continuous hsi
  have hm0 (n : ℕ) : 0 ≤ m n := integral_nonneg fun _ ↦ sq_nonneg _
  have hfC (n : ℕ) : ContDiff ℝ 1 (f n) := ((contDiff_cutoff n).of_le (by simp)).mul hs
  -- The normalised densities `gₙ = fₙ²/mₙ`, bounded by `h/mₙ` and converging to `h`.
  set g : ℕ → E → ℝ := fun n x ↦ f n x ^ 2 / m n
  have hg0 (n : ℕ) (x : E) : 0 ≤ g n x := div_nonneg (sq_nonneg _) (hm0 n)
  have hgc (n : ℕ) : Continuous (g n) := ((hfC n).continuous.pow 2).div_const _
  have : ∀ n, IsFiniteMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (g n x)) := fun n ↦
    isFiniteMeasure_withDensity_ofReal ((hhi.div_const (m n)).mono' (hgc n).aestronglyMeasurable
      (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (hg0 n x), ← hsh x]
        exact div_le_div_of_nonneg_right (sq_cutoff_mul_le n s x) (hm0 n))).2
  have hgh (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)) := by
    have h1 : Tendsto (fun n ↦ h x / m n) atTop (𝓝 (h x / 1)) :=
      tendsto_const_nhds.div hm one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_cutoff_eventuallyEq_one x] with n hn
    simp only [g, f, ← hsh x, hn.eq_of_nhds, Pi.one_apply, one_mul]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ((μ.withDensity fun y ↦
      ENNReal.ofReal (g n y)).rnDeriv μ x).toReal) atTop (𝓝 (h x)) := by
    have hae := ae_all_iff.2 fun n ↦ rnDeriv_withDensity₀ μ
      (hgc n).measurable.ennreal_ofReal.aemeasurable
    filter_upwards [hae] with x hx
    refine (hgh x).congr fun n ↦ ?_
    rw [hx n, ENNReal.toReal_ofReal (hg0 n x)]
  exact (TauCeti.klDiv_withDensity_le_liminf hlim).trans <| liminf_le_liminf <|
    (hm.eventually (lt_mem_nhds one_pos)).mono fun n hn ↦
      hμ.klDiv_withDensity_sq_div_le (hfC n) ((hasCompactSupport_cutoff n).mul_right) hn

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
      ENNReal.ofReal (C / 2) * TauCeti.relativeFisherInformation μ h := by
  -- Write `h = s²` with `s = √h`, which is `C¹` because `h` is positive.
  set s : E → ℝ := fun x ↦ √(h x)
  have hs : ContDiff ℝ 1 s := hh.sqrt fun x ↦ (hpos x).ne'
  have hsh (x : E) : s x ^ 2 = h x := Real.sq_sqrt (hpos x).le
  have hKL := hμ.klDiv_withDensity_le_liminf_cutoff hs hsh hint
  rcases le_or_gt C 0 with hC | hC
  · -- For `C ≤ 0` every bound vanishes.
    have h0 (n : ℕ) : ENNReal.ofReal
        (2 * C * (∫ x, ‖fderiv ℝ (fun y ↦ cutoff n y * s y) x‖ ^ 2 ∂μ) /
          ∫ x, (cutoff n x * s x) ^ 2 ∂μ) = 0 :=
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _))
        (integral_nonneg fun _ ↦ sq_nonneg _))
    exact hKL.trans (le_of_eq_of_le ((liminf_congr (.of_forall h0)).trans (liminf_const 0))
      (by positivity))
  have hng (x : E) : ‖∇ s x‖ₑ = ‖fderiv ℝ s x‖ₑ := by
    rw [← toDual_gradient, LinearIsometryEquiv.eNorm_map]
  have hI : TauCeti.relativeFisherInformation μ h = 4 * ∫⁻ x, ‖fderiv ℝ s x‖ₑ ^ 2 ∂μ := by
    rw [← funext hsh, TauCeti.relativeFisherInformation_sq (hs.differentiable one_ne_zero)
      (fun x ↦ (Real.sqrt_pos.2 (hpos x)).ne') μ]
    simp_rw [hng]
  rw [hI]
  by_cases hfin : ∫⁻ x, ‖fderiv ℝ s x‖ₑ ^ 2 ∂μ = ⊤
  · rw [hfin, ENNReal.mul_top (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (by linarith)).ne']
    exact le_top
  -- For finite energy, the bounds converge to `2C ∫ ‖∇s‖² dμ = (C/2) I(h μ ‖ μ)`.
  have hDs : Integrable (fun x ↦ ‖fderiv ℝ s x‖ ^ 2) μ :=
    ⟨((hs.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable,
      by simpa [HasFiniteIntegral, eNorm_pow] using lt_top_iff_ne_top.2 hfin⟩
  have hsi : Integrable (fun x ↦ s x ^ 2) μ :=
    Integrable.of_integral_ne_zero (by simp [hsh, hint])
  have hB := ((tendsto_integral_norm_fderiv_cutoff_mul_sq hs hsi hDs).const_mul (2 * C)).div
    (by simpa [hsh, hint] using tendsto_integral_cutoff_mul_sq hs.continuous hsi) one_ne_zero
  refine hKL.trans_eq <| ((ENNReal.continuous_ofReal.tendsto _).comp hB).liminf_eq.trans ?_
  have hlin : ∫⁻ x, ‖fderiv ℝ s x‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ x, ‖fderiv ℝ s x‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hDs (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hlin, div_one, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

end Density

end MeasureTheory.Measure
