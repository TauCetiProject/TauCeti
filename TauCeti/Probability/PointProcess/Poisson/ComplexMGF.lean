/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.ComplexMGF
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.StronglyMeasurable.DominatedApproximation

/-!
# Exponential moments of bounded integrals against a Poisson random measure

Let `N` be a Poisson random measure with intensity `Λ` on a measurable space `X`, and let
`f : X → ℝ` be measurable and bounded, with support of finite intensity. Then for every complex
`z` the random variable `exp (z ∫ f dN)` is integrable and

`𝔼 exp (z ∫ f dN) = exp (∫ (exp (z f) - 1) dΛ)`.

No σ-finiteness of `Λ` is needed. At `z = i u` this is the characteristic function and at real `z`
the moment-generating function of `∫ f dN`. This finite-window formula is the input for the
characteristic functional of a general integrand and for the second moment and the cumulants of
`∫ f dN`, which follow from it by truncation and limits.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.complexMGF_sum_mul_toReal`: the complex
  moment-generating function of a real linear combination of counts on finitely many disjoint
  measurable sets of finite intensity.
* `TauCeti.Probability.IsPoissonRandomMeasure.integrable_cexp_mul_integral`: integrability of
  `exp (z ∫ f dN)`.
* `TauCeti.Probability.IsPoissonRandomMeasure.complexMGF_integral`: the finite-window formula.
* `TauCeti.Probability.IsPoissonRandomMeasure.mgf_integral`: its real form
  `𝔼 exp (θ ∫ f dN) = exp (∫ (exp (θ f) - 1) dΛ)`.

## Implementation notes

For a simple function the integral against `N ω` is a linear combination of independent Poisson
counts, whose transform is a product of Poisson transforms. A bounded `f` is the pointwise limit
of simple functions with the same bound vanishing outside the support of `f`; both sides then
converge by dominated convergence, with the integrable bound `exp (|z| C N(S))` on the left, where
`S` is the support of `f`.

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

omit [MeasurableSpace X] in
/-- A real function bounded by `c` and vanishing outside `S` is bounded by the indicator of `S`
with value `c`. -/
private theorem norm_le_indicator_of_support_subset {g : X → ℝ} {S : Set X} {c : ℝ}
    (hg : ∀ x, |g x| ≤ c) (hgS : support g ⊆ S) (x : X) :
    ‖g x‖ ≤ S.indicator (fun _ ↦ c) x := by
  rw [← Set.indicator_eq_self.mpr hgS, norm_indicator_eq_indicator_norm]
  exact Set.indicator_le_indicator ((Real.norm_eq_abs _).trans_le (hg x))

/-- The modulus of `exp (z ∫ g dμ)` for `g` bounded by `c` and vanishing outside a set `S` of
finite measure is at most `exp (|z| c μ(S))`. -/
private theorem norm_cexp_mul_integral_le {μ : Measure X} {g : X → ℝ} {S : Set X}
    (hS : MeasurableSet S) (hμS : μ S < ∞) {c : ℝ} (hg : ∀ x, |g x| ≤ c)
    (hgS : support g ⊆ S) (z : ℂ) :
    ‖cexp (z * ∫ x, g x ∂μ)‖ ≤ Real.exp (‖z‖ * c * (μ S).toReal) := by
  have hle : ‖∫ x, g x ∂μ‖ ≤ c * (μ S).toReal := by
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff hS).mpr
      (integrableOn_const hμS.ne)) (Eventually.of_forall
        (norm_le_indicator_of_support_subset hg hgS))).trans_eq ?_
    rw [integral_indicator_const _ hS, smul_eq_mul, measureReal_def, mul_comm]
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_real, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg z)

/-- The random variable `exp (z ∫ g dN)` is measurable for a measurable `g`. -/
private theorem IsPoissonRandomMeasure.aestronglyMeasurable_cexp_mul_integral
    (h : IsPoissonRandomMeasure P N Λ) {g : X → ℝ} (hg : Measurable g) (z : ℂ) :
    AEStronglyMeasurable (fun ω ↦ cexp (z * ∫ x, g x ∂N ω)) P :=
  ((by fun_prop : Measurable fun y : ℝ ↦ cexp (z * y)).comp
    (hg.stronglyMeasurable.integral_kernel (κ := ⟨N, h.measurable⟩)).measurable
    ).aestronglyMeasurable

/-- If measurable functions `s k`, uniformly bounded and vanishing outside a measurable set `S`
of finite intensity, converge pointwise to `f`, then the complex moment-generating functions of
`∫ s k dN` converge to that of `∫ f dN`. -/
private theorem IsPoissonRandomMeasure.tendsto_complexMGF_integral
    (h : IsPoissonRandomMeasure P N Λ) {f : X → ℝ} {s : ℕ → X → ℝ}
    (hs : ∀ k, Measurable (s k)) {S : Set X} (hS : MeasurableSet S) (hΛS : Λ S < ∞) {c : ℝ}
    (hsc : ∀ k x, |s k x| ≤ c) (hsS : ∀ k, support (s k) ⊆ S)
    (hlim : ∀ x, Tendsto (fun k ↦ s k x) atTop (𝓝 (f x))) (z : ℂ) :
    Tendsto (fun k ↦ complexMGF (fun ω ↦ ∫ x, s k x ∂N ω) P z) atTop
      (𝓝 (complexMGF (fun ω ↦ ∫ x, f x ∂N ω) P z)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω ↦ Real.exp (‖z‖ * c * (N ω S).toReal))
    (fun k ↦ h.aestronglyMeasurable_cexp_mul_integral (hs k) z)
    ((h.hasLaw_toReal hS hΛS).integrable_exp_mul_map_cast_poissonMeasure (‖z‖ * c))
    (fun k ↦ ?_) ?_
  · filter_upwards [h.ae_lt_top hS hΛS] with ω hω
    exact norm_cexp_mul_integral_le hS hω (hsc k) (hsS k) z
  · -- Where `N(S)` is finite, `∫ s k dN → ∫ f dN` by dominated convergence against `N ω`.
    filter_upwards [h.ae_lt_top hS hΛS] with ω hω
    exact ((continuous_ofReal.tendsto _).const_mul z).cexp.comp
      (tendsto_integral_of_dominated_convergence (S.indicator fun _ ↦ c)
        (fun k ↦ (hs k).aestronglyMeasurable)
        ((integrable_indicator_iff hS).mpr (integrableOn_const hω.ne))
        (fun k ↦ Eventually.of_forall (norm_le_indicator_of_support_subset (hsc k) (hsS k)))
        (Eventually.of_forall hlim))

/-- If measurable functions `s k`, uniformly bounded and vanishing outside a measurable set `S`
of finite measure, converge pointwise to `f`, then `∫ (exp (z s k) - 1) dμ` converges to
`∫ (exp (z f) - 1) dμ`. -/
private theorem tendsto_integral_cexp_mul_sub_one {μ : Measure X} {f : X → ℝ} {s : ℕ → X → ℝ}
    (hs : ∀ k, Measurable (s k)) {S : Set X} (hS : MeasurableSet S) (hμS : μ S < ∞) {c : ℝ}
    (hsc : ∀ k x, |s k x| ≤ c) (hsS : ∀ k, support (s k) ⊆ S)
    (hlim : ∀ x, Tendsto (fun k ↦ s k x) atTop (𝓝 (f x))) (z : ℂ) :
    Tendsto (fun k ↦ ∫ x, (cexp (z * s k x) - 1) ∂μ) atTop
      (𝓝 (∫ x, (cexp (z * f x) - 1) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (S.indicator fun _ ↦ Real.exp (‖z‖ * c) + 1)
    (fun k ↦ by fun_prop (disch := exact hs k))
    ((integrable_indicator_iff hS).mpr (integrableOn_const hμS.ne))
    (fun k ↦ Eventually.of_forall fun x ↦ ?_)
    (Eventually.of_forall fun x ↦
      ((((continuous_ofReal.tendsto _).const_mul z).cexp).sub_const 1).comp (hlim x))
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_exp]
    gcongr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hsc k x) (norm_nonneg z)
  · simp [Set.indicator_of_notMem hx, notMem_support.mp fun h ↦ hx (hsS k h)]

variable {f : X → ℝ} {C : ℝ}

/-- For a measurable `f` bounded by `C` whose support has finite intensity, `exp (z ∫ f dN)` is
integrable for every complex `z`. -/
theorem IsPoissonRandomMeasure.integrable_cexp_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (hsupp : Λ (support f) < ∞) (z : ℂ) :
    Integrable (fun ω ↦ cexp (z * ∫ x, f x ∂N ω)) P := by
  have hS : MeasurableSet (support f) := measurableSet_support hf
  refine Integrable.mono'
    ((h.hasLaw_toReal hS hsupp).integrable_exp_mul_map_cast_poissonMeasure (‖z‖ * C))
    (h.aestronglyMeasurable_cexp_mul_integral hf z) ?_
  filter_upwards [h.ae_lt_top hS hsupp] with ω hω
  exact norm_cexp_mul_integral_le hS hω hC subset_rfl z

/-- **The finite-window formula.** For a Poisson random measure `N` with intensity `Λ` and a
measurable `f` bounded by `C` whose support has finite intensity, the complex moment-generating
function of `∫ f dN` is `z ↦ exp (∫ (exp (z f) - 1) dΛ)`. No σ-finiteness of `Λ` is needed. -/
theorem IsPoissonRandomMeasure.complexMGF_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (hsupp : Λ (support f) < ∞) (z : ℂ) :
    complexMGF (fun ω ↦ ∫ x, f x ∂N ω) P z = cexp (∫ x, (cexp (z * f x) - 1) ∂Λ) := by
  have hS : MeasurableSet (support f) := measurableSet_support hf
  obtain ⟨s, hnorm, hlim⟩ := hf.stronglyMeasurable.exists_simpleFunc_norm_le
  have hsC (k : ℕ) (x : X) : |s k x| ≤ C := by
    have := hnorm k x
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    exact this.trans (hC x)
  have hsS (k : ℕ) : support (s k) ⊆ support f := fun x hx hfx ↦
    hx (by simpa [hfx] using hnorm k x)
  have hk (k : ℕ) := complexMGF_integral_simpleFunc h (s k)
    ((measure_mono (hsS k)).trans_lt hsupp) z
  refine tendsto_nhds_unique (h.tendsto_complexMGF_integral (fun k ↦ (s k).measurable) hS hsupp
    hsC hsS hlim z) ?_
  simp_rw [hk]
  exact (continuous_exp.tendsto _).comp (tendsto_integral_cexp_mul_sub_one
    (fun k ↦ (s k).measurable) hS hsupp hsC hsS hlim z)

/-- **The finite-window formula, real form.** For a Poisson random measure `N` with intensity `Λ`
and a measurable `f` bounded by `C` whose support has finite intensity, the moment-generating
function of `∫ f dN` is `θ ↦ exp (∫ (exp (θ f) - 1) dΛ)`. -/
theorem IsPoissonRandomMeasure.mgf_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (hsupp : Λ (support f) < ∞) (θ : ℝ) :
    mgf (fun ω ↦ ∫ x, f x ∂N ω) P θ = Real.exp (∫ x, (Real.exp (θ * f x) - 1) ∂Λ) := by
  have hc := h.complexMGF_integral hf hC hsupp θ
  rw [complexMGF_ofReal] at hc
  apply Complex.ofReal_injective
  rw [hc, Complex.ofReal_exp, ← integral_complex_ofReal]
  congr 2 with x
  simp

/-- For a measurable `f` bounded by `C` whose support has finite intensity, `exp (θ ∫ f dN)` is
integrable for every real `θ`. -/
theorem IsPoissonRandomMeasure.integrable_exp_mul_integral (h : IsPoissonRandomMeasure P N Λ)
    (hf : Measurable f) (hC : ∀ x, |f x| ≤ C) (hsupp : Λ (support f) < ∞) (θ : ℝ) :
    Integrable (fun ω ↦ Real.exp (θ * ∫ x, f x ∂N ω)) P := by
  have := h.isProbabilityMeasure
  rw [← mgf_pos_iff, h.mgf_integral hf hC hsupp]
  exact Real.exp_pos _

end TauCeti.Probability
