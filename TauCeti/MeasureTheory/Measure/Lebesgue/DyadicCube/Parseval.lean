/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Average
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Differentiation
import TauCeti.Probability.Martingale.Difference.Parseval

/-!
# Parseval's identity for dyadic differences

Let `D_k f = E_k f - E_{k+1} f` be the dyadic differences (`TauCeti.dyadicDifference`) of a function
`f` on `ℝⁿ = ι → ℝ` with values in a real inner product space `E`, where `E_k f` is the average of
`f` over the dyadic cube of side `2 ^ k` containing the point. This file sums the squares of their
`L²` norms:

* `MeasureTheory.MemLp.tsum_eLpNorm_dyadicDifference_sq`: in positive dimension and for complete
  `E`, `∑ₖ ‖D_k f‖₂² = ‖f‖₂²` for every `f ∈ L²`;
* `TauCeti.tsum_eLpNorm_dyadicDifference_sq_le`: `∑ₖ ‖D_k f‖₂² ≤ ‖f‖₂²` for every function `f`, in
  every dimension and without completeness;
* `TauCeti.tsum_setLIntegral_eNorm_dyadicDifference_sq_le`: Bessel's inequality on a cube `Q` of
  level `K`, for the differences `D_k f` with `k < K`.

The averages `E_{-n} f` form a martingale on a cover for the dyadic filtration, so the identity is
Parseval's identity for martingale differences
(`TauCeti.eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq`). For `f ∈ L²`, complete `E` and
positive dimension, the averages converge in `L²` to `f` over small cubes and to `0` over large
cubes (`MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub`,
`MeasureTheory.MemLp.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §3.1, §3.3 (convergence) and §3.5.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Parseval's identity for dyadic differences.** In positive dimension, the squared `L²` norms of
the dyadic differences `D_k f` of a square integrable function `f` on `ℝⁿ`, with values in a
complete real inner product space, sum to the squared `L²` norm of `f`. -/
theorem _root_.MeasureTheory.MemLp.tsum_eLpNorm_dyadicDifference_sq [Nonempty ι] [CompleteSpace E]
    {f : (ι → ℝ) → E} (hf : MemLp f 2 volume) :
    ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 = eLpNorm f 2 volume ^ 2 := by
  have hf' := hf.locallyIntegrable one_le_two
  have h := eLpNorm_sq_eq_eLpNorm_sq_add_tsum_eLpNorm_sub_sq ℝ (l := 0)
    (fun j ↦ (hf'.martingaleOnCover_shiftedDyadicFiltration 0).isRelativeCondExp
      (by omega : j - 1 ≤ j))
    (fun j ↦ (isRelativeCondExp_shiftedDyadicFiltration 0 hf' j).memLp one_le_two hf)
    (by simpa only [sub_zero] using
      hf.tendsto_eLpNorm_setAverage_shiftedDyadicCube_atBot_zero ENNReal.one_lt_two (by simp) 0)
    (hf.tendsto_eLpNorm_setAverage_shiftedDyadicCube_sub one_le_two (by simp) 0)
  rw [eLpNorm_zero, zero_pow two_ne_zero, zero_add] at h
  rw [h, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  congr 2
  ext x
  simp only [Equiv.neg_apply, Pi.sub_apply, dyadicDifference_def, dyadicExpectation_def,
    shiftedDyadicIndex_zero, shiftedDyadicCube_zero, neg_sub', sub_neg_eq_add]

/-- **Bessel's inequality for dyadic differences.** For every function `f` on `ℝⁿ` with values in a
real inner product space, complete or not, the squared `L²` norms of the dyadic differences `D_k f`
sum to at most the squared `L²` norm of `f`. The dimension may be `0`. If `f` is not almost
everywhere strongly measurable, the right side is `∞`. -/
theorem tsum_eLpNorm_dyadicDifference_sq_le (f : (ι → ℝ) → E) :
    ∑' k : ℤ, eLpNorm (dyadicDifference k f) 2 volume ^ 2 ≤ eLpNorm f 2 volume ^ 2 := by
  by_cases hf : MemLp f 2 volume
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt, top_le_iff] at hf
    simp [hf]
  by_cases hD : ∀ k : ℤ, dyadicDifference k f = 0
  · simp [hD]
  -- Averages in an incomplete space are `0` by definition.
  have : CompleteSpace E := by
    by_contra hE
    exact hD fun k ↦ by
      ext x
      simp [dyadicDifference_def, dyadicExpectation_def, setAverage_eq,
        integral_of_not_completeSpace hE]
  -- In dimension `0` the only dyadic cube is the whole space.
  have : Nonempty ι := by
    by_contra hι
    have := not_nonempty_iff.1 hι
    exact hD fun k ↦ by ext x; simp
  exact hf.tsum_eLpNorm_dyadicDifference_sq.le

/-- **Bessel's inequality on a dyadic cube.** For `f` almost everywhere strongly measurable on the
cube `Q = dyadicCube K m`, the squared `L²(Q)` norms of the differences `D_k f` with `k < K` sum to
at most `∫⁻ x in Q, ‖f x‖ₑ ^ 2`. -/
theorem tsum_setLIntegral_eNorm_dyadicDifference_sq_le (K : ℤ) (m : ι → ℤ) {f : (ι → ℝ) → E}
    (hf : AEStronglyMeasurable f (volume.restrict (dyadicCube K m))) :
    ∑' k : Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2 ≤
      ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
  have hQ := measurableSet_dyadicCube K m
  set g := (dyadicCube K m).indicator f
  calc ∑' k : Iio K, ∫⁻ x in dyadicCube K m, ‖dyadicDifference k f x‖ₑ ^ 2
      ≤ ∑' k : Iio K, eLpNorm (dyadicDifference k g) 2 volume ^ 2 := by
        refine tsum_le_tsum fun k ↦ ?_
        rw [eLpNorm_two_sq_eq_lintegral
          (stronglyMeasurable_dyadicDifference k.val g).aestronglyMeasurable,
          setLIntegral_congr_fun hQ fun x hx ↦ by
            rw [← dyadicDifference_indicator_dyadicCube k.property hx f]]
        exact setLIntegral_le_lintegral _ _
    _ ≤ ∑' k : ℤ, eLpNorm (dyadicDifference k g) 2 volume ^ 2 :=
        tsum_comp_le_tsum_of_injective (f := fun k : Iio K ↦ (k : ℤ)) Subtype.val_injective
          fun k ↦ eLpNorm (dyadicDifference k g) 2 volume ^ 2
    _ ≤ eLpNorm g 2 volume ^ 2 := tsum_eLpNorm_dyadicDifference_sq_le g
    _ = ∫⁻ x in dyadicCube K m, ‖f x‖ₑ ^ 2 := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet,
          eLpNorm_two_sq_eq_lintegral hf]

end TauCeti
