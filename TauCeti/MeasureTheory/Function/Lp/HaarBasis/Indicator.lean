/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Projection

/-!
# Haar expansions of dyadic indicators

A vector supported on a dyadic cell and constant there has a finite Haar expansion.
Besides the mean, only the strict ancestors of the cell contribute. Each coefficient
is the vector scaled by the relative measure of the cell in its ancestor, with the
sign determined by the half containing the cell.

In particular, for a vector on the left half of the unit interval the mean is half
the vector. The root projection equals half the vector on the left and its negative
on the right. The finite reconstruction criterion applies also in Bochner L∞, where
ordered Haar sums need not converge in norm for general inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {m n : ℕ}

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The mean projection of a vector on a measurable set is constant with value
the measure of the set times the vector. -/
theorem haarProjection_zero_indicatorConstLp {s : Set I} (hs : MeasurableSet s) (z : E) :
    haarProjection 𝕜 E p 0 (indicatorConstLp p hs (measure_ne_top volume _) z) =ᵐ[volume]
      fun _ ↦ volume.real s • z := by
  refine (haarProjection_ae_eq _ _).trans ?_
  rw [haarCoeff_zero, integral_indicatorConstLp]
  simp

/-- The Haar projection at a split sends a vector on one child to opposite half-values
on the two children. In particular, the left-half indicator gives the root Haar
function times half the vector. -/
theorem haarProjection_indicatorConstLp_dyadicCell_two_mul_add (hn : 0 < n)
    {e : ℕ} (he : e < 2) (z : E) :
    haarProjection 𝕜 E p n (indicatorConstLp p (measurableSet_dyadicCell (2 * n + e))
      (measure_ne_top volume _) z) =ᵐ[volume]
        fun x ↦ haarFun n x • ((-1 : ℝ) ^ e • ((2⁻¹ : ℝ) • z)) := by
  refine (haarProjection_ae_eq _ _).trans ?_
  rw [haarCoeff_congr_ae indicatorConstLp_coeFn, haarCoeff_indicator_dyadicCell_two_mul_add hn he]

/-- The first `N` Haar projections recover a nonzero vector on cell `m > 0` exactly
when its parent has been split. For `m = 1` this just requires the mean. -/
theorem haarProjectionFamily_partialSum_range_indicatorConstLp_eq_self_iff
    (hm : 0 < m) {z : E} (hz : z ≠ 0) (N : ℕ) :
    let f := indicatorConstLp p (measurableSet_dyadicCell m) (measure_ne_top volume _) z
    (haarProjectionFamily 𝕜 E p).partialSum (Finset.range N) f = f ↔ m < 2 * N := by
  intro f
  have hrep : f =ᵐ[volume] (dyadicCell m).indicator fun _ ↦ z := indicatorConstLp_coeFn
  constructor
  · intro h
    by_contra! hle
    apply haarCoeff_indicator_dyadicCell_div_two_ne_zero hm hz
    have he := haarProjectionFamily_partialSum_ae_eq (𝕜 := 𝕜) (Finset.range N) f
    rw [h] at he
    rw [haarCoeff_congr_ae (hrep.symm.trans he),
      haarCoeff_sum (Finset.range N) (fun j x ↦ haarFun j x • haarCoeff f j)
        (fun j _ ↦ ((memLp_haarFun 1 j).integrable le_rfl).smul_const _)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj' : m / 2 ≠ j := by simp only [Finset.mem_range] at hj; omega
    rw [haarCoeff_haarFun_smul, ite_eq_right hj']
  · intro h
    have hN : 0 < N := by omega
    have hf := (Lp.memLp f).integrable Fact.out
    apply Lp.ext
    refine (haarProjectionFamily_partialSum_ae_eq _ _).trans
      ((sum_range_haarFun_smul_haarCoeff_ae_eq_condExp hf hN).trans ?_)
    exact condExp_of_aestronglyMeasurable' (dyadicFiltration.le N)
      ⟨_, stronglyMeasurable_const.indicator (measurableSet_dyadicFiltration_dyadicCell h), hrep⟩ hf

end TauCeti.unitInterval
