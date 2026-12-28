/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.DeLaValleePoussin
import TauCeti.Probability.PointProcess.Poisson.Intensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation

/-!
# Exponential moments of Poisson integrals with essentially bounded integrands

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
`f : X → ℝ` be integrable and essentially bounded with respect to `Λ`. Then for every complex
`z` the random variable `exp (z ∫ f dN)` is integrable and

`𝔼 exp (z ∫ f dN) = exp (∫ (exp (z f) - 1) dΛ)`.

No σ-finiteness of `Λ` is needed. At `z = i u` this is the characteristic function and at real `z`
the moment-generating function of `∫ f dN`. The formula applies even when the support
of `f` has infinite intensity.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.complexMGF_sum_mul_toReal`: the complex
  moment-generating function of a real linear combination of counts on finitely many disjoint
  measurable sets of finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_cexp_mul_integral`: integrability of
  `exp (z ∫ f dN)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.complexMGF_integral`: the exponential formula.
* `TauCeti.Probability.IsPoissonRandomMeasure.mgf_integral`: its real form
  `𝔼 exp (θ ∫ f dN) = exp (∫ (exp (θ f) - 1) dΛ)`.

## Implementation notes

For a simple function the integral against `N ω` is a linear combination of independent Poisson
counts, whose transform is a product of Poisson transforms. As in
`IsPoissonRandomMeasure.integral_cexp_integral`, simple approximants of finite-measure support
can be dominated by `|f|`. The transform at twice the real part of the parameter controls the
second moments of the exponentials, allowing `TauCeti.tendsto_integral_of_integral_norm_sq_le`
to pass to the limit.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Theorem 3.9 (the nonnegative analogue, the Laplace functional) and Chapter 12.
-/

public section

open Function MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {N : Ω → Measure X} {Λ : Measure X}

/-- The complex moment-generating function of a real linear combination of the counts of a
Poisson random measure on finitely many disjoint measurable sets of finite intensity:
`𝔼 exp (z ∑ cᵢ N(Aᵢ)) = exp (∑ Λ(Aᵢ) (exp (z cᵢ) - 1))`. -/
theorem IsPoissonRandomMeasure.complexMGF_sum_mul_toReal (h : IsPoissonRandomMeasure P N Λ)
    {ι : Type*} {s : Finset ι} {A : ι → Set X} (hA : ∀ i ∈ s, MeasurableSet (A i))
    (hfin : ∀ i ∈ s, Λ (A i) < ∞) (hd : (s : Set ι).PairwiseDisjoint A) (c : ι → ℝ) (z : ℂ) :
    complexMGF (fun ω ↦ ∑ i ∈ s, c i * (N ω (A i)).toReal) P z =
      cexp (∑ i ∈ s, (Λ (A i)).toReal * (cexp (z * c i) - 1)) := by
  have hind : ProbabilityTheory.iIndepFun (fun (i : s) ω ↦ (N ω (A i)).toReal) P :=
    (h.iIndepFun_eval (A := fun i : s ↦ A i) (fun i ↦ hA i i.property)
      (fun i j hij ↦ hd i.property j.property (Subtype.coe_ne_coe.mpr hij))).comp
      (fun _ ↦ ENNReal.toReal) (fun _ ↦ ENNReal.measurable_toReal)
  have hfactor (i : s) : ∫ ω, cexp (z * c i * (N ω (A i)).toReal) ∂P =
      cexp ((Λ (A i)).toReal * (cexp (z * c i) - 1)) := by
    have := congrFun ((h.hasLaw_toReal (hA i i.property)
      (hfin i i.property)).complexMGF_map_cast_poissonMeasure) (z * c i)
    rwa [complexMGF, ENNReal.coe_toNNReal_eq_toReal] at this
  calc complexMGF (fun ω ↦ ∑ i ∈ s, c i * (N ω (A i)).toReal) P z
      = ∫ ω, ∏ i : s, cexp (z * c i * (N ω (A i)).toReal) ∂P := by
        rw [complexMGF]
        congr with ω
        rw [Finset.prod_coe_sort s (fun i ↦ cexp (z * c i * (N ω (A i)).toReal)),
          ← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
        simp only [Complex.ofReal_mul, mul_assoc]
    _ = ∏ i : s, ∫ ω, cexp (z * c i * (N ω (A i)).toReal) ∂P :=
        hind.integral_fun_prod_comp (f := fun (i : s) (y : ℝ) ↦ cexp (z * c i * y))
          (fun (i : s) ↦ ((Measure.measurable_coe (hA i i.property)).comp
            h.measurable).ennreal_toReal.aemeasurable) (fun i ↦ by fun_prop)
    _ = cexp (∑ i ∈ s, (Λ (A i)).toReal * (cexp (z * c i) - 1)) := by
        simp_rw [hfactor]
        rw [Complex.exp_sum, ← Finset.prod_coe_sort s]

/-- The finite-window formula for a simple function whose support has finite intensity. -/
private theorem complexMGF_integral_simpleFunc (h : IsPoissonRandomMeasure P N Λ)
    (s : SimpleFunc X ℝ) (hs : Λ (support s) < ∞) (z : ℂ) :
    complexMGF (fun ω ↦ ∫ x, s x ∂N ω) P z = cexp (∫ x, (cexp (z * s x) - 1) ∂Λ) := by
  classical
  set I : Finset ℝ := {v ∈ s.range | v ≠ 0}
  have hsub {v : ℝ} (hv : v ∈ I) : s ⁻¹' {v} ⊆ support s := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
    rw [mem_support, hx]
    exact (Finset.mem_filter.mp hv).2
  have hfinI (v : ℝ) (hv : v ∈ I) : Λ (s ⁻¹' {v}) < ∞ := (measure_mono (hsub hv)).trans_lt hs
  have hdI : (I : Set ℝ).PairwiseDisjoint (fun v ↦ s ⁻¹' {v}) := fun v _ w _ hvw ↦
    (Set.disjoint_singleton.mpr hvw).preimage s
  -- Almost surely the support has finite mass, and then `∫ s dN` is a combination of counts.
  have hcount : (fun ω ↦ ∫ x, s x ∂N ω) =ᵐ[P]
      fun ω ↦ ∑ v ∈ I, v * (N ω (s ⁻¹' {v})).toReal := by
    filter_upwards [h.ae_lt_top s.measurableSet_support hs] with ω hω
    rw [← SimpleFunc.integral_eq_integral s
      (SimpleFunc.integrable_iff_finMeasSupp.mpr (s.finMeasSupp_iff_support.mpr hω)),
      SimpleFunc.integral_eq_sum_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_eq_mul, measureReal_def, mul_comm]
  have hΛ : ∫ x, (cexp (z * s x) - 1) ∂Λ =
      ∑ v ∈ I, (Λ (s ⁻¹' {v})).toReal * (cexp (z * v) - 1) := by
    have hint : Integrable s Λ :=
      SimpleFunc.integrable_iff_finMeasSupp.mpr (s.finMeasSupp_iff_support.mpr hs)
    have hg : (fun v : ℝ ↦ cexp (z * v) - 1) 0 = 0 := by simp
    have hmap := SimpleFunc.integral_eq_integral (s.map fun v : ℝ ↦ cexp (z * v) - 1)
      (SimpleFunc.integrable_iff_finMeasSupp.mpr
        ((SimpleFunc.integrable_iff_finMeasSupp.mp hint).map hg))
    simp only [SimpleFunc.map_apply] at hmap
    rw [← hmap, SimpleFunc.map_integral s _ hint hg]
    refine (Finset.sum_filter_of_ne fun v _ hv ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun v _ ↦ by rw [Complex.real_smul, measureReal_def])
    rintro rfl
    simp at hv
  have hsum := h.complexMGF_sum_mul_toReal (fun v _ ↦ s.measurableSet_preimage _) hfinI hdI
    (fun v ↦ v) z
  rw [hΛ, ← hsum]
  simp only [complexMGF]
  exact integral_congr_ae (hcount.mono fun ω hω ↦ congrArg (fun y : ℝ ↦ cexp (z * y)) hω)

/-- The random variable `exp (z ∫ g dN)` is measurable for a measurable `g`. -/
theorem IsPoissonRandomMeasure.aestronglyMeasurable_cexp_mul_integral
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (z : ℂ) :
    AEStronglyMeasurable (fun ω ↦ cexp (z * ∫ x, g x ∂N ω)) P :=
  ((by fun_prop : Measurable fun y : ℝ ↦ cexp (z * y)).comp
    (hg.stronglyMeasurable.integral_kernel (κ := ⟨N, h.measurable⟩)).measurable
    ).aestronglyMeasurable

variable {f : X → ℝ} {C : ℝ}

/-- The complex moment-generating function of a Poisson integral of an essentially bounded
integrable function. Its support may have infinite intensity. -/
theorem IsPoissonRandomMeasure.complexMGF_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (z : ℂ) :
    complexMGF (fun ω ↦ ∫ x, f x ∂N ω) P z = cexp (∫ x, (cexp (z * f x) - 1) ∂Λ) := by
  have := h.isProbabilityMeasure
  obtain ⟨s, hs, hlim⟩ := hf.aefinStronglyMeasurable.exists_simpleFunc_norm_le
  let Y (k : ℕ) (ω : Ω) := ∫ x, s k x ∂N ω
  have heq (k : ℕ) (u : ℂ) : complexMGF (Y k) P u = cexp (∫ x, (cexp (u * s k x) - 1) ∂Λ) :=
    complexMGF_integral_simpleFunc h (s k) (hs k) u
  have hmgf (u : ℂ) : Tendsto (fun k ↦ complexMGF (Y k) P u) atTop
      (𝓝 (cexp (∫ x, (cexp (u * f x) - 1) ∂Λ))) := by
    simp_rw [heq]
    refine Tendsto.cexp (tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖u‖ * ‖f x‖ * Real.exp (‖u‖ * C)) (fun k ↦ ?_)
      ((hf.norm.const_mul _).mul_const _) (fun k ↦ ?_) ?_)
    · exact (by fun_prop : Continuous fun y : ℝ ↦ cexp (u * y) - 1
        ).comp_aestronglyMeasurable (s k).aestronglyMeasurable
    · filter_upwards [hlim, hC] with x hx hCx
      rw [Complex.exp_eq_exp_ℂ]
      refine (TauCeti.norm_exp_sub_one_le _).trans ((le_abs_self _).trans
        (abs_exp_sub_one_le_mul_exp ?_ ?_))
      · rw [abs_norm, norm_mul, norm_real]
        exact mul_le_mul_of_nonneg_left (hx.1 k) (norm_nonneg u)
      · rw [abs_norm, norm_mul, norm_real]
        exact mul_le_mul_of_nonneg_left ((hx.1 k).trans hCx) (norm_nonneg u)
    · exact hlim.mono fun x hx ↦
        ((((continuous_ofReal.tendsto _).const_mul u).cexp).sub_const 1).comp hx.2
  -- The squared modulus is a real exponential at twice the real part of z.
  have hsq (y : ℝ) : ‖cexp (z * y)‖ ^ 2 = Real.exp (2 * z.re * y) := by
    rw [norm_exp_mul_ofReal, sq, ← Real.exp_add, two_mul, add_mul]
  have h₂ (k : ℕ) : MemLp (fun ω ↦ cexp (z * Y k ω)) 2 P := by
    refine (memLp_two_iff_integrable_sq_norm
      (h.aestronglyMeasurable_cexp_mul_integral (s k).measurable z)).mpr ?_
    simp_rw [hsq]
    apply Integrable.of_integral_ne_zero
    rw [← mgf, ← Complex.ofReal_ne_zero, ← complexMGF_ofReal, heq]
    exact Complex.exp_ne_zero _
  obtain ⟨B, hB⟩ := (hmgf (2 * z.re : ℝ)).re.isBoundedUnder_le
  rw [eventually_map] at hB
  have hright := hmgf z
  unfold complexMGF at hright ⊢
  refine tendsto_nhds_unique (tendsto_integral_of_integral_norm_sq_le
    (.of_forall h₂) (B := B) ?_
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ (h₂ k).aestronglyMeasurable) ?_)) hright
  · filter_upwards [hB] with k hk
    rw [RCLike.re_eq_complex_re, re_complexMGF_ofReal, mgf] at hk
    simpa only [hsq] using hk
  · filter_upwards [h.ae_integrable hf, h.ae_ae_of_ae hlim] with ω hω hlimω
    exact ((continuous_ofReal.tendsto _).const_mul z).cexp.comp
      (tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
        (fun k ↦ (s k).aestronglyMeasurable) hω.norm (fun k ↦ hlimω.mono fun _ hx ↦ hx.1 k)
        (hlimω.mono fun _ hx ↦ hx.2))

/-- An essentially bounded integrable function gives a Poisson integral with integrable
complex exponential at every complex parameter. -/
theorem IsPoissonRandomMeasure.integrable_cexp_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (z : ℂ) :
    Integrable (fun ω ↦ cexp (z * ∫ x, f x ∂N ω)) P := by
  apply Integrable.of_integral_ne_zero
  rw [← complexMGF, h.complexMGF_integral hf hC]
  exact Complex.exp_ne_zero _

/-- The real moment-generating function of a Poisson integral of an essentially bounded
integrable function. -/
theorem IsPoissonRandomMeasure.mgf_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (θ : ℝ) :
    mgf (fun ω ↦ ∫ x, f x ∂N ω) P θ = Real.exp (∫ x, (Real.exp (θ * f x) - 1) ∂Λ) := by
  have hc := h.complexMGF_integral hf hC θ
  rw [complexMGF_ofReal] at hc
  apply Complex.ofReal_injective
  rw [hc, Complex.ofReal_exp, ← integral_complex_ofReal]
  congr 2 with x
  simp

/-- For an essentially bounded integrable `f`, the exponential `exp (θ ∫ f dN)` is integrable
for every real `θ`. -/
theorem IsPoissonRandomMeasure.integrable_exp_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Integrable f Λ) (hC : ∀ᵐ x ∂Λ, |f x| ≤ C) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ∫ x, f x ∂N ω)) P := by
  have := h.isProbabilityMeasure
  rw [← mgf_pos_iff, h.mgf_integral hf hC]
  exact Real.exp_pos _

end TauCeti.Probability
