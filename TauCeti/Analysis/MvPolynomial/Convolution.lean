/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
import TauCeti.Analysis.Calculus.Taylor.Polynomial

/-!
# Convolution with a polynomial

The convolution of an integrable function `g` of compact support with a polynomial function `q` of
degree at most `m` on `EuclideanSpace ℝ ι` is a polynomial function of degree at most `m`, for any
measure. Taylor's formula at `-t` gives `q (x - t) = ∑_{k ≤ m} (k!)⁻¹ Dᵏq(-t)(x, …, x)`, which is
then integrated against `g t`.

## Main results

* `HasCompactSupport.convolution_mem_polynomialsDegLE`: the convolution of an integrable function of
  compact support with a polynomial function of degree at most `m` is a polynomial function of
  degree at most `m`.
-/

public section

open ContinuousLinearMap MeasureTheory TauCeti
open scoped Convolution ContDiff Nat

variable {ι : Type*}

/-- **Convolution with a polynomial.** If `g` is integrable with compact support and `q` is a
polynomial function of degree at most `m`, then `x ↦ ∫ g t * q (x - t)` is a polynomial function of
degree at most `m`. -/
theorem HasCompactSupport.convolution_mem_polynomialsDegLE [Finite ι]
    {μ : Measure (EuclideanSpace ℝ ι)} {g q : EuclideanSpace ℝ ι → ℝ} {m : ℕ}
    (hgc : HasCompactSupport g) (hg : Integrable g μ) (hq : q ∈ polynomialsDegLE ι m) :
    (g ⋆[lsmul ℝ ℝ, μ] q) ∈ polynomialsDegLE ι m := by
  have := Fintype.ofFinite ι
  have hqs : ContDiff ℝ ω q := contDiff_of_mem_polynomialsDegLE hq
  -- A continuous function can be integrated against `g`.
  have hint {F : Type _} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {h : EuclideanSpace ℝ ι → F} (hh : Continuous h) : Integrable (fun t ↦ g t • h t) μ := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1
      (hg.integrableOn.smul_continuousOn hh.continuousOn hgc.isCompact)
    exact (Function.support_smul_subset_left g h).trans (subset_tsupport g)
  have hD (k : ℕ) : Integrable (fun t ↦ g t • iteratedFDeriv ℝ k q (-t)) μ :=
    hint ((hqs.continuous_iteratedFDeriv le_top).comp continuous_neg)
  let p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ ι) ℝ :=
    fun k ↦ (k ! : ℝ)⁻¹ • ∫ t, g t • iteratedFDeriv ℝ k q (-t) ∂μ
  suffices h : (g ⋆[lsmul ℝ ℝ, μ] q) = p.partialSum (m + 1) by
    rw [h]
    simpa using p.partialSum_mem_polynomialsDegLE (m + 1)
  ext x
  have htaylor (t : EuclideanSpace ℝ ι) : g t • q (x - t) =
      ∑ k ∈ Finset.range (m + 1),
        (k ! : ℝ)⁻¹ • (g t • iteratedFDeriv ℝ k q (-t)) fun _ ↦ x := by
    conv_lhs => rw [← taylorPolynomial_eq_of_mem_polynomialsDegLE hq (-t)]
    simp only [taylorPolynomial_apply, Finset.smul_sum, sub_neg_eq_add, sub_add_cancel,
      smul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  rw [convolution_lsmul, integral_congr_ae (.of_forall htaylor), integral_finsetSum]
  · simp only [FormalMultilinearSeries.partialSum, p, integral_smul,
      smul_apply, ContinuousMultilinearMap.integral_apply (hD _)]
  · intro k _
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ ι) ℝ
      fun _ ↦ x).integrable_comp (hD k)).smul (k ! : ℝ)⁻¹
