/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Random sums of indicator classes

Let `x i` be finitely many vectors of a normed space `E`, and let `z i` be independent
coefficients of law `ν`. The random sums of the classes `𝟙_{s i} x i` in `Lᵖ(μ; E)` depend
strongly on the position of the sets `s i`:

* if all `s i` are one set `s` of finite nonzero measure, then every random norm of the classes
  is `μ(s) ^ (1 / p)` times the random norm of the vectors
  (`MeasurableSet.lawNorm_indicatorConstLp`);
* if the `s i` are pairwise disjoint, then the `p`-th random norm is the scalar `p`-th moment of
  `ν` times the norm of the sum of the classes, so there is no cancellation between the vectors
  (`MeasureTheory.AEStronglyMeasurable.lawNorm_indicatorConstLp_of_pairwise_disjoint`).

Comparing the two is how translations of `Lᵖ(μ; E)` test type and cotype of `E`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 8.1.16, pp. 175–177.
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] {ν : Measure 𝕜}
  {E Ω ι : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype ι] {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The random norm of indicator classes `𝟙_s x i` of one set `s` of finite nonzero measure is
`μ(s) ^ (1 / p)` times the random norm of the vectors `x i`, at every moment `q`. -/
theorem _root_.MeasurableSet.lawNorm_indicatorConstLp {s : Set Ω} (hs : MeasurableSet s)
    (hμs₀ : μ s ≠ 0) (hμs : μ s ≠ ∞) (x : ι → E) :
    lawNorm ν q (fun i ↦ indicatorConstLp p hs hμs (x i)) =
      μ s ^ (1 / p.toReal) * lawNorm ν q x := by
  rw [lawNorm_def, lawNorm_def, ← eLpNorm_indicatorConstLp_comp' hs hμs₀ hμs]
  congr 1 with z : 1
  simp only [← indicatorConstLp_smul]
  exact (_root_.map_sum (indicatorConstLpₗ 𝕜 p hs hμs) (fun i ↦ z i • x i) Finset.univ).symm

/-- The `p`-th random norm in `Lᵖ(μ; E)` of indicator classes `𝟙_{s i} x i` of pairwise disjoint
sets of finite measure is the scalar `p`-th moment of the coefficient law times the norm of
`∑ i, 𝟙_{s i} x i`, for every `1 ≤ p ≤ ∞`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_indicatorConstLp_of_pairwise_disjoint
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) {s : ι → Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) (x : ι → E) :
    lawNorm ν p (fun i ↦ indicatorConstLp p (hs i) (hμs i) (x i)) =
      eLpNorm id p ν * ‖∑ i, indicatorConstLp p (hs i) (hμs i) (x i)‖ₑ := by
  set V := ∑ i, indicatorConstLp p (hs i) (hμs i) (x i) with hV
  have hcoord (i : ι) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ ↦ ν) :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  have hnorm : AEMeasurable (fun t : 𝕜 ↦ ‖t‖ₑ) ν := hν.eNorm
  -- Both sides are the `Lᵖ(μ)` seminorm of the function equal to `‖ξ x i‖_{Lᵖ(ν)}` on `s i`.
  have hmoment (i : ι) : eLpNorm (fun z : ι → 𝕜 ↦ 1 * ‖z i • x i‖ₑ) p (Measure.pi fun _ ↦ ν) =
      eLpNorm (fun t : 𝕜 ↦ ‖t‖ₑ * ‖x i‖ₑ) p ν := by
    simp only [one_mul, eNorm_smul]
    exact eLpNorm_comp_measurePreserving (hnorm.mul_const _).aestronglyMeasurable
      (measurePreserving_eval (fun _ : ι ↦ ν) i)
  calc
    _ = eLpNorm (fun z : ι → 𝕜 ↦ 1 * ‖∑ i, indicatorConstLp p (hs i) (hμs i) (z i • x i)‖ₑ) p
        (Measure.pi fun _ ↦ ν) := by
      rw [lawNorm_def]
      simp only [one_mul, indicatorConstLp_smul]
      exact (eLpNorm_eNorm _ (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (hcoord i).smul_const _)).symm
    _ = eLpNorm (fun t : 𝕜 ↦ ‖t‖ₑ * ‖V‖ₑ) p ν := by
      rw [eLpNorm_mul_eNorm_sum_indicatorConstLp hs hμs hd aemeasurable_const
        fun i ↦ (hcoord i).smul_const _, hV, eLpNorm_mul_eNorm_sum_indicatorConstLp hs hμs hd
        hnorm fun i ↦ aestronglyMeasurable_const]
      simp only [hmoment]
    _ = eLpNorm id p ν * ‖V‖ₑ := by
      rw [← hν.eLpNorm_smul_const V p, ← eLpNorm_eNorm _ (hν.smul_const V)]
      simp only [id, eNorm_smul]

end MeasureTheory.Measure
