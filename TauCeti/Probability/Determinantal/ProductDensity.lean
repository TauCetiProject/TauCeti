/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.PointProcess
public import TauCeti.Probability.RandomMeasure.FactorialMoment
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.MeasureTheory.Measure.PointMeasure.Factorial

/-!
# Determinantal point processes through their correlation functions

A determinantal point process is defined (`TauCeti.IsDeterminantal`) by its factorial count
moments on pairwise disjoint bounded windows, which are required to be the integrals of the kernel
determinants `det [K (xᵢ, xⱼ)]`. The classical definition instead asks that the correlation
functions with respect to `μ` be these determinants: for every `n`, the function
`x ↦ det [K (xᵢ, xⱼ)]`, through its real part, is an `n`th product density of the process
(`MeasureTheory.Measure.IsProductDensity`), that is, the `n`th factorial moment measure of the
process is `μⁿ` with this density.

This file shows that the two definitions agree on a σ-compact standard Borel R₁ space whose open
sets are measurable, for an almost everywhere positive semidefinite kernel and a σ-finite
reference measure; no integrability of the diagonal is needed. Product densities always give the
count form, since the factorial moment measure of a product of disjoint bounded windows is the
expected factorial count moment. Conversely, the count form determines the factorial moment
measure once the candidate density has finite integral over the boxes `Wₖⁿ` of an increasing
covering by bounded windows `Wₖ`. Take for `Wₖ` bounded windows of finite measure for `μ` with
density the positive part of `re (K x x)`: by Hadamard's inequality the integral over `Wₖⁿ` is at
most `(∫_{Wₖ} K x x dμ)ⁿ`, which is finite.

As a consequence, a determinantal point process satisfies the higher-order Campbell formula
`𝔼 ∑_{x₁, …, xₙ distinct} f (x₁, …, xₙ) = ∫ f(x) det [K (xᵢ, xⱼ)] dμⁿ(x)`, the sum over
`n`-tuples of distinct points being the integral against the `n`th factorial power of the
configuration.

## Main results

* `TauCeti.IsDeterminantal.of_isProductDensity`: a measurable point process whose correlation
  functions are the kernel determinants of a measurable kernel with almost everywhere nonnegative
  determinants is determinantal.
* `TauCeti.IsDeterminantal.isProductDensity`: the kernel determinants are product densities of a
  determinantal point process with an almost everywhere positive semidefinite kernel.
* `TauCeti.isDeterminantal_iff_isProductDensity`: agreement of the two definitions.
* `TauCeti.IsDeterminantal.lintegral_factorialMeasure`: the higher-order Campbell formula.

## References

* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS, 2009, (1.2.3), p. 8, and
  Definition 4.2.1, p. 48.
* F. Baccelli, B. Błaszczyszyn and M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria, 2020, Definition 5.1.1, p. 227.
-/

public section

noncomputable section

open MeasureTheory Set Function
open scoped ENNReal ComplexOrder

namespace TauCeti

variable {Ω S 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace Ω] [TopologicalSpace S] [MeasurableSpace S]
  [StandardBorelSpace S] [R1Space S] [SigmaCompactSpace S] [OpensMeasurableSpace S]
  {P : Measure Ω} {N : Ω → PointMeasure S} {K : S → S → 𝕜} {μ : Measure S}

/-- **Product densities give a determinantal point process.** A measurable point process whose
`n`th correlation function with respect to `μ` is the kernel determinant `det [K (xᵢ, xⱼ)]`,
through its real part, for every `n`, is determinantal with kernel `K`, provided `K` is measurable
and its kernel determinants are nonnegative almost everywhere. -/
theorem IsDeterminantal.of_isProductDensity (hN : Measurable N) (hKm : Measurable (uncurry K))
    (hdet : ∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
      0 ≤ ((Matrix.of K).submatrix x x).det)
    (hρ : ∀ n : ℕ, P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ n
      fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)) :
    IsDeterminantal P N K μ where
  measurable := hN
  measurable_kernel := hKm
  ae_det_nonneg := hdet
  lintegral_factorialCountMoment B c hB hBc hd := by
    -- Counts of windows with compact closure are finite, so the factorial moment measure of the
    -- box `∏ᵢ B (c i)` is the expected factorial count moment.
    have hfin (j) : ∀ᵐ ω ∂P, (N ω : Measure S) (B j) ≠ ∞ :=
      .of_forall fun ω ↦ ((measure_mono subset_closure).trans_lt (hBc j).measure_lt_top).ne
    rw [← Measure.factorialMomentMeasure_pi_eq_lintegral_factorialCountMoment hN.aemeasurable hB
      hfin hd c, (hρ _).factorialMomentMeasure_apply (.univ_pi fun i ↦ hB (c i))]

/-- **The correlation functions of a determinantal point process.** For a determinantal point
process with an almost everywhere positive semidefinite kernel `K` and a σ-finite reference
measure `μ`, the kernel determinant `det [K (xᵢ, xⱼ)]`, through its real part, is an `n`th product
density with respect to `μ` for every `n`: the `n`th factorial moment measure of the process is
`μⁿ` with this density. -/
theorem IsDeterminantal.isProductDensity [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) (n : ℕ) :
    P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ n
      fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) := by
  -- Truncate to the windows `W k = closure (compactCovering S k) ∩ spanningSets ν k`, where `ν`
  -- has the positive part of the real part of the diagonal of `K` as density: they have compact
  -- closure, and the diagonal has finite integral over each of them.
  set ν := μ.withDensity fun x ↦ ENNReal.ofReal (RCLike.re (K x x))
  set W : ℕ → Set S := fun k ↦ closure (compactCovering S k) ∩ spanningSets ν k
  have hmono : Monotone fun k ↦ closure (compactCovering S k) :=
    (monotone_closure S).comp (compactCovering_subset S)
  refine (Measure.isProductDensity_iff_factorialCountMoment h.measurable.aemeasurable μ n
      (RCLike.continuous_re.measurable.comp
        (measurable_det_submatrix h.measurable_kernel)).ennreal_ofReal
      (fun k ↦ isClosed_closure.measurableSet.inter (measurableSet_spanningSets ν k))
      (fun k ↦ (isCompact_compactCovering S k).closure.closure_of_subset inter_subset_left)
      (hmono.inter (monotone_spanningSets ν))
      (by rw [iUnion_inter_of_monotone hmono (monotone_spanningSets ν),
        iUnion_closure_compactCovering, iUnion_spanningSets, inter_univ]) fun k ↦ ?_).2
    fun m B c hB hd ↦ h.lintegral_factorialCountMoment B c (fun j ↦ (hB j).1)
      (fun j ↦ (hB j).2) hd
  -- Hadamard's inequality bounds the integral over `(W k)ⁿ` by `(∫_{W k} K x x dμ)ⁿ = ν(W k)ⁿ`.
  calc _ ≤ ∏ _i : Fin n, ∫⁻ x in W k, ENNReal.ofReal (RCLike.re (K x x)) ∂μ :=
        hK.setLIntegral_ofReal_re_det_le_prod h.measurable_kernel _
    _ < ∞ := ENNReal.prod_lt_top fun _ _ ↦ by
        rw [← withDensity_apply _ (isClosed_closure.measurableSet.inter
          (measurableSet_spanningSets ν k))]
        exact (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top ν k)

/-- **Agreement with correlation functions** (HKPV (1.2.3)). For an almost everywhere positive
semidefinite kernel `K` and a σ-finite reference measure `μ`, a point process is determinantal with
kernel `K` exactly when the process and the kernel are measurable, the kernel determinants are
nonnegative almost everywhere, and for every `n` the kernel determinant `det [K (xᵢ, xⱼ)]`,
through its real part, is an `n`th product density of the process with respect to `μ`. -/
theorem isDeterminantal_iff_isProductDensity [SigmaFinite μ] (hK : IsAEPSDKernel K μ) :
    IsDeterminantal P N K μ ↔
      Measurable N ∧ Measurable (uncurry K) ∧
        (∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ μ),
          0 ≤ ((Matrix.of K).submatrix x x).det) ∧
        ∀ n : ℕ, P.IsProductDensity (fun ω ↦ (N ω : Measure S)) μ n
          fun x ↦ ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det) :=
  ⟨fun h ↦ ⟨h.measurable, h.measurable_kernel, h.ae_det_nonneg, h.isProductDensity hK⟩,
    fun ⟨hN, hKm, hdet, hρ⟩ ↦ .of_isProductDensity hN hKm hdet hρ⟩

/-- **Higher-order Campbell formula for determinantal point processes.** For a determinantal
point process with an almost everywhere positive semidefinite kernel `K` and a σ-finite reference
measure `μ`, and `f : (Fin n → S) → ℝ≥0∞` almost everywhere measurable for `μⁿ`, the expected
integral of `f` against the `n`th factorial power of the configuration, which is the sum of `f`
over the `n`-tuples of distinct points, is `∫ f(x) det [K (xᵢ, xⱼ)] dμⁿ(x)`, the determinant
entering through its real part. -/
theorem IsDeterminantal.lintegral_factorialMeasure [SigmaFinite μ] (h : IsDeterminantal P N K μ)
    (hK : IsAEPSDKernel K μ) {n : ℕ}
    {f : (Fin n → S) → ℝ≥0∞} (hf : AEMeasurable f (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫⁻ ω, ∫⁻ x, f x ∂(N ω : Measure S).factorialMeasure n ∂P =
      ∫⁻ x, f x * ENNReal.ofReal (RCLike.re ((Matrix.of K).submatrix x x).det)
        ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  have hρ := h.isProductDensity hK n
  -- The factorial moment measure has a density with respect to `μⁿ`, so `f` is almost everywhere
  -- measurable for it.
  hρ.lintegral_factorialMeasure
    ((PointMeasure.measurable_factorialMeasure n).comp h.measurable).aemeasurable
    (hρ.factorialMomentMeasure_eq ▸ hf.mono_ac (withDensity_absolutelyContinuous _ _))

end TauCeti
