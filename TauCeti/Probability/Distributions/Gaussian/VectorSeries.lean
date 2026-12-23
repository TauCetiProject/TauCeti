/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Probability.Distributions.Gaussian.Sum.Real

/-!
# Gaussian series with coefficients in a Hilbert space

Let `H` be a real Hilbert space and `vᵢ ∈ H` a countable family with
`∑ ‖vᵢ‖² < ∞`. Under the law of independent standard normal coordinates on `ι → ℝ`, the partial
sums of `∑ xᵢ vᵢ` are orthogonal series, so they converge in `L²` and, along a sequence of finite
sets of indices, almost surely. This gives one measurable map `Φ : (ι → ℝ) → H`, the sum of the
series.

The same map `Φ` then sums the series under every law of independent coordinates `N(dᵢ, wᵢ)` that
is absolutely continuous with respect to the standard one, and its law is determined by the limits
of the means and the variances of the partial sums. This presents several Gaussian measures on `H`
as images, under one map, of product measures on `ι → ℝ`.

## Main results

* `TauCeti.exists_measurable_ae_tendsto_sum_smul`: the map `Φ`.
* `ProbabilityTheory.IsGaussian.infinitePi_map_const_add_eq`: the Gaussian measure `ν` is the
  image of the law of independent coordinates `N(dᵢ, wᵢ)` under `x ↦ a + Φ x` when its mean is
  `a + ∑ dᵢ vᵢ` and its covariance is `∑ wᵢ vᵢ ⊗ vᵢ`, both in the weak sense.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {v : ι → H}

namespace TauCeti

/-- The second moments of independent standard normal coordinates. -/
private theorem integral_eval_mul_eval [DecidableEq ι] (i j : ι) :
    ∫ x, x i * x j ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = if i = j then 1 else 0 := by
  set γ := Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1
  have hmap (i : ι) : γ.map (fun x ↦ x i) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ i
  have hmean (i : ι) : ∫ x, x i ∂γ = 0 := by
    have h := integral_map (φ := fun x : ι → ℝ ↦ x i) (f := id) (μ := γ)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    simpa [hmap] using h.symm
  split_ifs with hij
  · subst hij
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [← hmap i, variance_map aemeasurable_id (measurable_pi_apply i).aemeasurable,
      variance_of_integral_eq_zero (measurable_pi_apply i).aemeasurable
        (by simpa using hmean i)] at h
    simpa [sq] using h
  · have hi : iIndepFun (fun i (x : ι → ℝ) ↦ x i) γ :=
      iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
    rw [IndepFun.integral_fun_mul_eq_mul_integral (hi.indepFun hij)
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
      hmean, zero_mul]

/-- **Gaussian series in a Hilbert space.** For a countable family `vᵢ` with `∑ ‖vᵢ‖² < ∞`, there
are a measurable map `Φ : (ι → ℝ) → H` and a sequence of finite sets of indices exhausting `ι`
along which the partial sums of `∑ xᵢ vᵢ` converge to `Φ x` for almost every `x`, under the law
of independent standard normal coordinates. -/
theorem exists_measurable_ae_tendsto_sum_smul [Countable ι] (hv : Summable fun i ↦ ‖v i‖ ^ 2) :
    ∃ Φ : (ι → ℝ) → H, Measurable Φ ∧ ∃ S : ℕ → Finset ι, Tendsto S atTop atTop ∧
      ∀ᵐ x ∂Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1,
        Tendsto (fun n ↦ ∑ i ∈ S n, x i • v i) atTop (𝓝 (Φ x)) := by
  classical
  set γ := Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1
  have hmap (i : ι) : γ.map (fun x ↦ x i) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ i
  have hcoord (i : ι) : MemLp (fun x : ι → ℝ ↦ x i) 2 γ := by
    have h := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    rw [← hmap i, ENNReal.coe_ofNat] at h
    exact h.comp_of_map (measurable_pi_apply i).aemeasurable
  have hterm (i : ι) : MemLp (fun x : ι → ℝ ↦ x i • v i) 2 γ :=
    (ContinuousLinearMap.toSpanSingleton ℝ (v i)).comp_memLp' (hcoord i)
  let f (i : ι) : Lp H 2 γ := (hterm i).toLp
  have hinner (i j : ι) : ⟪f i, f j⟫ = if i = j then ‖v i‖ ^ 2 else 0 := by
    have : ⟪f i, f j⟫ = ∫ x, x i * x j * ⟪v i, v j⟫ ∂γ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hterm i).coeFn_toLp, (hterm j).coeFn_toLp] with x hi hj
      rw [hi, hj, real_inner_smul_left, real_inner_smul_right, mul_assoc]
    rw [this, integral_mul_const, integral_eval_mul_eval]
    split_ifs with hij
    · rw [hij, one_mul, real_inner_self_eq_norm_sq]
    · rw [zero_mul]
  have hsum : Summable f := by
    refine (summable_iff_summable_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℝ)
      fun i j hij ↦ (hinner i j).trans (ite_eq_right hij)).2 (hv.congr fun i ↦ ?_)
    rw [← real_inner_self_eq_norm_sq (f i), hinner, ite_eq_left rfl]
  obtain ⟨g, hg⟩ := hsum
  obtain ⟨S, hS, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae'
  have hmeas : AEStronglyMeasurable g γ := Lp.aestronglyMeasurable g
  refine ⟨hmeas.mk g, hmeas.stronglyMeasurable_mk.measurable, S, hS, ?_⟩
  have hfin : ∀ᵐ x ∂γ, ∀ n, (∑ i ∈ S n, f i : Lp H 2 γ) x = ∑ i ∈ S n, f i x :=
    ae_all_iff.2 fun n ↦ Lp.coeFn_fun_finsetSum (S n) _
  filter_upwards [hlim, hfin, ae_all_iff.2 fun i ↦ (hterm i).coeFn_toLp, hmeas.ae_eq_mk]
    with x hx hxsum hxf hxg
  rw [← hxg]
  refine hx.congr fun n ↦ ?_
  rw [hxsum]
  exact Finset.sum_congr rfl fun i _ ↦ hxf i

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- The characteristic function at `h` of a translated partial sum `a + ∑ xᵢ vᵢ` over a finite set,
for independent coordinates `xᵢ` with laws `N(dᵢ, wᵢ)`. -/
private theorem integral_exp_inner_add_sum_smul (d : ι → ℝ) (w : ι → ℝ≥0) (v : ι → H) (F : Finset ι)
    (a h : H) :
    ∫ x, Complex.exp (⟪a + ∑ i ∈ F, x i • v i, h⟫ * Complex.I)
        ∂(Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)) =
      Complex.exp ((⟪h, a⟫ + ∑ i ∈ F, d i * ⟪h, v i⟫ : ℝ) * Complex.I -
        (∑ i ∈ F, w i * ⟪h, v i⟫ ^ 2 : ℝ) / 2) := by
  set ρ := Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)
  have hi : iIndepFun (fun i (x : ι → ℝ) ↦ x i) ρ :=
    iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id
  have hlaw (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal (d i) (w i)) ρ :=
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩
  have hs := (hi.restrict F).hasLaw_sum_mul_gaussianReal (fun i _ ↦ hlaw i)
    fun i ↦ ⟪h, v i⟫
  have hcf := congrArg (fun κ ↦ charFun κ 1) hs.map_eq
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hs.aemeasurable (by fun_prop)]
    at hcf
  have hexp (x : ι → ℝ) : Complex.exp (⟪a + ∑ i ∈ F, x i • v i, h⟫ * Complex.I) =
      Complex.exp (⟪h, a⟫ * Complex.I) *
        Complex.exp ((1 : ℝ) * (∑ i ∈ F, ⟪h, v i⟫ * x i : ℝ) * Complex.I) := by
    rw [← Complex.exp_add, real_inner_comm, inner_add_right, inner_sum]
    simp_rw [real_inner_smul_right, mul_comm (⟪h, v _⟫)]
    push_cast
    ring_nf
  simp_rw [hexp]
  rw [integral_const_mul, hcf, ← Complex.exp_add]
  congr 1
  simp_rw [mul_comm (d _)]
  push_cast
  simp only [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  ring

end TauCeti

namespace ProbabilityTheory.IsGaussian

variable [SecondCountableTopology H]

/-- **A Gaussian measure as the law of a random series.** Suppose that, for almost every `x` under
the law of independent coordinates `N(dᵢ, wᵢ)`, the partial sums of `∑ xᵢ vᵢ` over finite sets
`Sₙ` exhausting the indices converge to `Φ x`. If the Gaussian measure `ν` on `H` has mean `m`
with `⟪h, m - a⟫ = ∑ dᵢ ⟪h, vᵢ⟫` and covariance form with
`covarianceBilin ν h h = ∑ wᵢ ⟪h, vᵢ⟫²` for every `h`, then `ν` is the law of `a + Φ x`. -/
theorem infinitePi_map_const_add_eq (ν : Measure H) [IsGaussian ν] {d : ι → ℝ} {w : ι → ℝ≥0}
    {Φ : (ι → ℝ) → H} (hΦ : Measurable Φ) {S : ℕ → Finset ι} (hS : Tendsto S atTop atTop)
    (hlim : ∀ᵐ x ∂Measure.infinitePi fun i ↦ gaussianReal (d i) (w i),
      Tendsto (fun n ↦ ∑ i ∈ S n, x i • v i) atTop (𝓝 (Φ x))) (a : H)
    (hmean : ∀ h, HasSum (fun i ↦ d i * ⟪h, v i⟫) ⟪h, ∫ x, x ∂ν - a⟫)
    (hcov : ∀ h, HasSum (fun i ↦ w i * ⟪h, v i⟫ ^ 2) (covarianceBilin ν h h)) :
    (Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)).map (fun x ↦ a + Φ x) = ν := by
  set ρ := Measure.infinitePi fun i ↦ gaussianReal (d i) (w i)
  have : IsProbabilityMeasure (ρ.map fun x ↦ a + Φ x) :=
    (Measure.isProbabilityMeasure_map_iff (hΦ.const_add a).aemeasurable).2 inferInstance
  have hsm (n : ℕ) : Measurable fun x : ι → ℝ ↦ a + ∑ i ∈ S n, x i • v i :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const _).const_add a
  refine Measure.ext_of_charFun (funext fun h ↦ ?_)
  rw [charFun_eq' (μ := ν), charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  -- Both sides are the limit of the characteristic functions of the partial sums.
  refine tendsto_nhds_unique (f := fun n ↦
    ∫ x, Complex.exp (⟪a + ∑ i ∈ S n, x i • v i, h⟫ * Complex.I) ∂ρ) (l := atTop) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
      (fun n ↦ by have := hsm n; exact Measurable.aestronglyMeasurable (by fun_prop))
      (integrable_const 1) (fun n ↦ .of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le) ?_
    filter_upwards [hlim] with x hx
    exact ((Complex.continuous_exp.comp (by fun_prop : Continuous fun y : H ↦
      (⟪a + y, h⟫ : ℂ) * Complex.I)).tendsto (Φ x)).comp hx
  · simp_rw [ρ, TauCeti.integral_exp_inner_add_sum_smul]
    have h1 := ((hmean h).comp hS).const_add ⟪h, a⟫
    rw [← inner_add_right, add_sub_cancel] at h1
    have h2 := (hcov h).comp hS
    exact (Complex.continuous_exp.tendsto _).comp
      ((((Complex.continuous_ofReal.tendsto _).comp h1).mul_const Complex.I).sub
        (((Complex.continuous_ofReal.tendsto _).comp h2).div_const 2))

end ProbabilityTheory.IsGaussian
