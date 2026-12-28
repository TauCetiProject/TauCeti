/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Wiener
public import TauCeti.Probability.Malliavin.Isonormal
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Completion
import TauCeti.Probability.Malliavin.Exponential

/-!
# The Wiener integral is an isonormal process

For a real Brownian motion `B` the Wiener integrals `∫₀ᵀ f dB` are jointly Gaussian and centred, and
`E[∫₀ᵀ f dB · ∫₀ᵀ g dB] = ∫₀ᵀ f g`. So they form an isonormal process on `L²(0, T)`
(`ProbabilityTheory.IsPreBrownianReal.isIsonormal_wienerIntegral`), and the general theory of
isonormal processes applies to them. For example, the Wick exponential of `f` is the density
`exp (∫₀ᵀ f dB - ½ ∫₀ᵀ f²)` of the Cameron–Martin theorem.

The values `B_t`, `t ≤ T`, are the Wiener integrals of the indicators of `[0, t]`. So the random
variables known at time `T` are functionals of this isonormal process, and the exponentials of
linear combinations of the `B_t` are total among them.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.isIsonormal_wienerIntegral`: the Wiener integrals over
  `(0, T]` form an isonormal process on `L²(0, T)`.
* `ProbabilityTheory.IsPreBrownianReal.aestronglyMeasurable_isonormalSigma_wienerIntegral`: a random
  variable known at time `T` for the natural filtration of `B`, with values in a completely
  metrizable space, is, up to null sets, a functional of the Wiener integrals over `(0, T]`, and the
  integrals of step functions are enough.
* `ProbabilityTheory.IsPreBrownianReal.ae_eq_zero_of_forall_integral_mul_exp_sum_eq_zero`: a
  random variable `η` known at time `T` such that all products `η exp (∑ᵢ cᵢ B_{tᵢ})` with times
  `tᵢ ≤ T` are integrable with mean zero vanishes almost surely.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006, §1.1.
-/

public section

open MeasureTheory Set TauCeti TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {η : Ω → ℝ} {T : ℝ≥0}

/-- The Wiener integrals over `(0, T]` form an isonormal process on `L²(0, T)`. -/
theorem isIsonormal_wienerIntegral (hB : IsPreBrownianReal B P) (T : ℝ≥0) :
    TauCeti.IsIsonormal (fun f : Lp ℝ 2 (timeMeasure T) ↦ ⇑(hB.wienerIntegral T f)) P where
  measurable f := (Lp.stronglyMeasurable _).measurable
  isGaussianProcess := hB.isGaussianProcess_wienerIntegral T
  integral_eq_zero := hB.integral_wienerIntegral T
  integral_mul f g := by
    rw [← (hB.wienerIntegral T).inner_map_map, L2.inner_def]
    simp [mul_comm]

/-- A random variable known at time `T` for the natural filtration of `B`, with values in a
completely metrizable space, is, up to null sets, a functional of the Wiener integrals over
`(0, T]`. It is enough to know the integrals of a family `e` of integrands that contains the
indicators of the intervals `[0, t]`, `t ≤ T`; for the integrals of all `f` in `L²(0, T)` take
`e = id`. -/
theorem aestronglyMeasurable_isonormalSigma_wienerIntegral {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.IsCompletelyMetrizableSpace E] {η : Ω → E} (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t)) {ι : Type*} {e : ι → Lp ℝ 2 (timeMeasure T)}
    (he : ∀ t ≤ T, indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top _ _) 1 ∈ range e)
    (hη : AEStronglyMeasurable[Filtration.natural B hmeas T] η P) :
    AEStronglyMeasurable[isonormalSigma fun i ↦ ⇑(hB.wienerIntegral T (e i))] η P := by
  rw [← MeasureTheory.aestronglyMeasurable_eventuallyMeasurableSpace_iff]
  refine hη.mono (iSup₂_le fun t ht ↦ ?_)
  rw [← measurable_iff_comap_le]
  obtain ⟨i, hi⟩ := he t ht
  have h : ⇑(hB.wienerIntegral T (e i)) =ᵐ[P] B t := by
    simpa [hi, min_eq_left ht] using hB.coeFn_toL2 t
  exact (measurable_isonormalSigma _ i).eventuallyMeasurable_of_eventuallyEq h.symm

/-- **Exponentials of Brownian values are total.** Let `η` be a random variable that is, up to null
sets, known at time `T` for the natural filtration of `B`. If for every finite linear combination of
values of `B` at times up to `T` the product of `η` with its exponential is integrable and has mean
zero, then `η` vanishes almost surely. For a square integrable `η` the products are integrable by
`TauCeti.Probability.memLp_exp_sum_mul_gaussianReal`. -/
theorem ae_eq_zero_of_forall_integral_mul_exp_sum_eq_zero (hB : IsPreBrownianReal B P)
    (hmeas : ∀ t, StronglyMeasurable (B t))
    (hη : AEStronglyMeasurable[Filtration.natural B hmeas T] η P)
    (hint : ∀ (I : Finset (Iic T)) (c : Iic T → ℝ),
      Integrable (fun ω ↦ η ω * Real.exp (∑ i ∈ I, c i * B i ω)) P)
    (hzero : ∀ (I : Finset (Iic T)) (c : Iic T → ℝ),
      ∫ ω, η ω * Real.exp (∑ i ∈ I, c i * B i ω) ∂P = 0) :
    η =ᵐ[P] 0 := by
  -- On step functions the values of the isonormal process are these linear combinations.
  set K := Submodule.span ℝ (range fun t : Iic T ↦ indicatorConstLp (μ := timeMeasure T) 2
    (measurableSet_Iic (a := (t : ℝ≥0))) (measure_ne_top _ _) (1 : ℝ))
  have hK (f : K) : ∃ (I : Finset (Iic T)) (c : Iic T → ℝ),
      (fun ω ↦ η ω * Real.exp (∑ i ∈ I, c i * B i ω)) =ᵐ[P]
        fun ω ↦ η ω * Real.exp (hB.wienerIntegral T (K.subtypeₗᵢ f) ω) := by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 f.property
    refine ⟨c.support, c, ?_⟩
    filter_upwards [hB.coeFn_wienerIntegral_sum_smul_indicatorConstLp_Iic T c.support (↑) c]
      with ω hω
    simp only [min_eq_left (mem_Iic.1 (Subtype.prop _))] at hω
    rw [← hω, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, ← hc, Finsupp.sum]
  refine ((hB.isIsonormal_wienerIntegral T).comp_linearIsometry
    K.subtypeₗᵢ).ae_eq_zero_of_forall_integral_mul_exp_eq_zero ?_ (fun f ↦ ?_) fun f ↦ ?_
  · exact hB.aestronglyMeasurable_isonormalSigma_wienerIntegral hmeas
      (fun t ht ↦ ⟨⟨_, Submodule.subset_span ⟨⟨t, ht⟩, rfl⟩⟩, rfl⟩) hη
  · obtain ⟨I, c, h⟩ := hK f
    exact (hint I c).congr h
  · obtain ⟨I, c, h⟩ := hK f
    exact (integral_congr_ae h).symm.trans (hzero I c)

end ProbabilityTheory.IsPreBrownianReal
