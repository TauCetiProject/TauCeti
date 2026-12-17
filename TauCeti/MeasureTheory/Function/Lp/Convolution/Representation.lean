/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Convolution.L1Approximation
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Sequential
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.CocompactMap

/-!
# Representing translation-invariant scalar L¹ operators by measures

Every bounded translation-invariant scalar `L¹` operator on a finite-dimensional real normed
space agrees, on integrable continuous functions vanishing at infinity, with convolution by a
single finite scalar measure. The measure has regular variation at most the operator norm.
The measure and its variation bound are chosen before the test function.

Apply the operator to a contractive approximate identity, extract a common weak-* subsequence,
and identify its pointwise convolution limit with its strong `L¹` limit. Scalars may be real or
complex. This gives a measure representation on a dense class without requiring point values
of the operator on arbitrary `L¹` equivalence classes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.3.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal Convolution Topology ZeroAtInfty

namespace ContinuousLinearMap

variable {E 𝕜 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A bounded translation-invariant scalar `L¹` operator is convolution by one finite scalar
measure on every integrable continuous input vanishing at infinity. Its total variation is
at most the operator norm. -/
theorem exists_vectorMeasure_convolution_eq
    (T : Lp 𝕜 1 μ →L[𝕜] Lp 𝕜 1 μ)
    (hT : ∀ a f, T (μ.translateLp 1 a f) = μ.translateLp 1 a (T f)) :
    ∃ ν : VectorMeasure E 𝕜, ν.variation.Regular ∧ ν.variation.real Set.univ ≤ ‖T‖ ∧
      ∀ (f : C₀(E, 𝕜)) (hf : Integrable f μ),
        (T (hf.toL1 f) : E → 𝕜) =ᵐ[μ]
          fun x ↦ ∫ᵛ y, f (x - y) ∂[ContinuousLinearMap.mul ℝ 𝕜; ν] := by
  obtain ⟨k, hk, hconv, -⟩ := T.exists_addConvolutionL_approximation hT
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  obtain ⟨ν, s, hν, hbound, hs, hlim⟩ :=
    VectorMeasure.exists_subseq_tendsto_integral_mul_of_integral_norm_le
      (fun n ↦ (k (ε n) : E → 𝕜)) (fun n ↦ L1.integrable_coeFn _)
      (fun n ↦ by simpa only [← L1.norm_eq_integral_norm] using hk (ε n))
  refine ⟨ν, hν, hbound, fun f hf ↦ ?_⟩
  have hstrong := ((hconv (hf.toL1 f)).comp hε).comp hs.tendsto_atTop
  obtain ⟨r, hr, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hstrong).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Lp.addConvolutionL μ 1 (k (ε (s (r n)))) (hf.toL1 f) x =
        ((k (ε (s (r n))) : E → 𝕜) ⋆[mul ℝ 𝕜, μ] (f : E → 𝕜)) x := by
    apply ae_all_iff.mpr
    intro n
    have heq := Lp.coeFn_addConvolutionL_toL1_toLp
      (L1.integrable_coeFn (k (ε (s (r n))))) (memLp_one_iff_integrable.mpr hf)
    filter_upwards [heq] with x hx
    simpa only [Lp.toLp_coeFn, Integrable.toL1, convolution_def,
      lsmul_apply, smul_eq_mul, mul_apply'] using hx
  filter_upwards [hae, hrep] with x hx hxr
  have hpoint := hlim (f.comp (Homeomorph.subLeft x).toCocompactMap)
  have hpoint' : Tendsto (fun n ↦
      ((k (ε (s n)) : E → 𝕜) ⋆[mul ℝ 𝕜, μ] (f : E → 𝕜)) x) atTop
      (𝓝 (∫ᵛ y, f (x - y) ∂[mul ℝ 𝕜; ν])) := by
    simpa only [ZeroAtInftyContinuousMap.coe_comp_to_continuous_fun,
      Homeomorph.toCocompactMap_toFun, Homeomorph.coe_subLeft, Function.comp_apply,
      convolution_def, mul_apply', mul_comm] using hpoint
  exact tendsto_nhds_unique (hx.congr hxr) (hpoint'.comp hr.tendsto_atTop)

end ContinuousLinearMap
