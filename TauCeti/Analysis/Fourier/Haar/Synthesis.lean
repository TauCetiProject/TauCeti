/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.WhitneyCutoff
import TauCeti.Analysis.Fourier.LittlewoodPaley.Duality.Weighted
import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Synthesis of a Mihlin multiplier on one Whitney shape

Fix a coordinate in which the shape is separated from the origin. A randomized estimate
for the even Haar filters in this coordinate on the input space and a second one on the
dual of the output space control the sum of the multiplier pieces on the chosen cubes.
The cost beyond the two Haar estimates is `81 B C^d`, where `B` bounds the Mihlin symbol
and `C` bounds the line Hilbert transform on either fibre.

The power-one reciprocal estimate in `TauCeti.Analysis.Fourier.Haar.WhitneyCutoff`
leaves one inverse Haar factor on each output. Weighted Littlewood–Paley duality restores
the factor and sums the pieces. The duality pairing reflects the frequency variable,
which leaves these even filters unchanged. The estimate is uniform over finite sets of
scales, as needed to reconstruct the multiplier by summing over the Whitney shapes.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, proof of Theorem 5.5.10.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {d ι X Y : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : EuclideanSpace ℝ d → X →L[ℂ] Y} {p q : ℝ} {A B C D : ℝ≥0}
  {s : d → Fin 4} {j : d}

-- The inverse filter may be unbounded off the cube. Use the bounded profile there
-- before taking the indicator, and cancel the filter only on the cube.
private theorem MihlinBound.integrable_and_smul_reciprocal_piece
    (hm : MihlinBound p m B) (hp : 1 ≤ p) (hj : s j = 0 ∨ s j = 3) (k : ℤ)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) :
    let w := fun ξ : EuclideanSpace ℝ d ↦
      𝓕 (fun t ↦ ((shiftCorrelation haarStep t : ℝ) : ℂ)) (ξ j / 2 ^ k / 2)
    let Q := WithLp.ofLp ⁻¹' dyadicCube k (dyadicWhitneyPosition s)
    let a := fun ξ ↦ (Q.indicator (fun η ↦ (w η)⁻¹ • m η) ξ) (g ξ)
    Integrable a ∧ (fun ξ ↦ w ξ • a ξ) = Q.indicator (fun ξ ↦ m ξ (g ξ)) := by
  intro w Q a
  let r := dyadicWhitneyProfile s j (fun t ↦
    (𝓕 (fun y ↦ ((shiftCorrelation haarStep y : ℝ) : ℂ)) (|t| / 2))⁻¹)
  have hr : MihlinBound p (fun ξ ↦ r ξ • ContinuousLinearMap.id ℂ Y) 9 :=
    mihlinBound_dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep hp hj
  have hc (ξ : EuclideanSpace ℝ d) (hξ : ξ ∈ Q) : r ξ * w ξ = 1 :=
    dyadicWhitneyProfile_inv_fourier_shiftCorrelation_haarStep_mul hj hξ
  have heq : a = Q.indicator (fun ξ ↦ r ξ • m ξ (g ξ)) := by
    funext ξ
    by_cases hξ : ξ ∈ Q
    · simp [a, hξ, eq_inv_of_mul_eq_one_left (hc ξ hξ)]
    · simp [a, hξ]
  rw [heq]
  constructor
  · have hi := hr.isFourierSymbol.integrable_apply (hm.isFourierSymbol.integrable_apply hg)
    exact hi.indicator ((measurableSet_dyadicCube k _).preimage
      (PiLp.continuous_ofLp 2 _).measurable)
  · funext ξ
    by_cases hξ : ξ ∈ Q
    · simp only [indicator_of_mem hξ, smul_smul, mul_comm (w ξ), hc ξ hξ, one_smul]
    · simp [hξ]

variable [CompleteSpace X] [CompleteSpace Y]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- **Mihlin synthesis on one Whitney shape.** Suppose the coordinate Haar filters at
the selected scales satisfy a joint phase estimate with constant `A` on the given input
and constant `D` on dual tests at the conjugate exponent. Then the sum of the multiplier
outputs on those cubes has bound `81 B C^d A D`. The bound `C` for the Hilbert transform
may be taken on either space. Repetitions of scales are allowed in both tests and the sum. -/
theorem MihlinBound.eLpNorm_sum_fourierInv_dyadicWhitney_le
    (hm : MihlinBound p m B) (hpq : p.HolderConjugate q)
    (hH : FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C ∨
      FourierMultiplierBound (.ofReal p)
        (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ Y) C)
    (hj : s j = 0 ∨ s j = 3) (k : ι → ℤ)
    {g : EuclideanSpace ℝ d → X} (hg : Integrable g) (hgp : MemLp (𝓕⁻ g) (.ofReal p) volume)
    (hA : eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
      𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ ((shiftCorrelation haarStep t : ℝ) : ℂ))
        (ξ j / 2 ^ k i / 2) • g ξ) z.1) (.ofReal p) (volume.prod (Measure.pi fun _ ↦ ν)) ≤
          A * eLpNorm (𝓕⁻ g) (.ofReal p) volume)
    (hD : ∀ v : EuclideanSpace ℝ d → StrongDual ℂ Y, Integrable v → Integrable (𝓕⁻ v) →
      MemLp (𝓕⁻ v) (.ofReal q) volume →
      eLpNorm (fun z : EuclideanSpace ℝ d × (ι → Circle) ↦ ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ ((shiftCorrelation haarStep t : ℝ) : ℂ))
          (ξ j / 2 ^ k i / 2) • v ξ) z.1) (.ofReal q) (volume.prod (Measure.pi fun _ ↦ ν)) ≤
            D * eLpNorm (𝓕⁻ v) (.ofReal q) volume) :
    eLpNorm (∑ i, 𝓕⁻ ((WithLp.ofLp ⁻¹' dyadicCube (k i) (dyadicWhitneyPosition s)).indicator
      (fun ξ ↦ m ξ (g ξ)))) (.ofReal p) volume ≤
        (81 * B * C ^ Fintype.card d * A * D : ℝ≥0) * eLpNorm (𝓕⁻ g) (.ofReal p) volume := by
  have hp := (Real.holderConjugate_iff.mp hpq).1.le
  let φ : ℝ → ℂ := fun t ↦ (shiftCorrelation haarStep t : ℝ)
  let w (i : ι) (ξ : EuclideanSpace ℝ d) := 𝓕 φ (ξ j / 2 ^ k i / 2)
  have hw (i : ι) : MemLp (w i) ∞ volume := by
    have hi : Integrable φ := (integrable_shiftCorrelation integrable_haarStep).ofReal
    have hu : Continuous (fun ξ : EuclideanSpace ℝ d ↦ ξ j / 2 ^ k i / 2) := by fun_prop
    exact memLp_top_of_bound (hi.continuous_fourier.comp hu).aestronglyMeasurable
      (∫ t, ‖φ t‖) (.of_forall fun _ ↦ Real.norm_fourier_le_integral_norm φ _)
  have heven (i : ι) (ξ : EuclideanSpace ℝ d) : w i (-ξ) = w i ξ := by
    simp only [w, PiLp.neg_apply, neg_div, φ]
    rw [← fourier_shiftCorrelation_haarStep_abs (-_), abs_neg,
      fourier_shiftCorrelation_haarStep_abs]
  have hi (i : ι) : Integrable (fun ξ ↦ w i ξ • g ξ) := hg.smul_of_top_right (hw i)
  have hfin := hA.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hgp.eLpNorm_lt_top)
  have hmem (i : ι) : MemLp (𝓕⁻ fun ξ ↦ w i ξ • g ξ) (.ofReal p) volume := by
    let e := Fintype.equivFin ι
    rw [eLpNorm_sum_circle_smul_prod_eq_eLpNorm_steinhausMoment e
      (fun i ↦ (hi i).continuous_fourierInv.aestronglyMeasurable)] at hfin
    simpa only [Equiv.symm_apply_apply] using memLp_of_eLpNorm_steinhausMoment_lt_top
      hp (by simpa using zero_lt_one.trans_le hp) (j := e i)
      (hi (e.symm (e i))).continuous_fourierInv.aestronglyMeasurable hfin
  have hm' : MihlinBound (ENNReal.ofReal p).toReal m B := by
    rwa [ENNReal.toReal_ofReal (zero_le_one.trans hp)]
  have hb := hm'.randomized_whitney_cutoff_inv_fourier_shiftCorrelation_haarStep_pow_le
    (ν := ν) hH (by simpa using hp) ENNReal.ofReal_ne_top 1 hj k (fun _ ↦ g) hi hmem
  simp only [pow_one] at hb
  have ha (i : ι) := hm.integrable_and_smul_reciprocal_piece hp hj (k i) hg
  have hs := eLpNorm_sum_fourierInv_smul_le_of_dual_prod_bound hpq hw (ν := ν) (C := D)
    (fun v hv hvi hvq ↦ by simp only [heven]; exact hD v hv hvi hvq)
    (fun i ↦ (ha i).1) (hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfin))
  simp only [w, φ, fun i ↦ (ha i).2] at hs
  have hrec := hb.trans (mul_le_mul_right hA _)
  refine hs.trans ((mul_le_mul_right hrec _).trans_eq ?_)
  push_cast
  ring

end TauCeti
