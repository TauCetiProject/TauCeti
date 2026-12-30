/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Interval.Basic
public import TauCeti.Analysis.Fourier.Multiplier.Randomized

/-!
# Randomized interval projections

A Hilbert multiplier bound controls finite randomized sums of interval projections with the
same constant, even when each summand has its own interval. Randomization uses independent
uniform phases, and the bound is on the full inverse Fourier core. The intervals may overlap
or be empty, and the exponent may be infinity.

This estimate permits integration of scalar derivatives against interval projections in
localized frequency multiplier estimates. Bounding each projection separately would introduce
a factor depending on the number of terms, which is absent here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Lemmas 5.3.21–5.3.23.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal FourierTransform

namespace TauCeti

variable {ι X : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {ν : Measure Circle} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {p : ℝ≥0∞} {C : ℝ≥0}

/-- A Hilbert multiplier bound controls randomized interval projections with the same
constant. Each term may use a different interval; no disjointness or order among the
intervals is required, and their endpoints are arbitrary. The estimate includes `p = ∞`. -/
theorem FourierMultiplierBound.randomized_intervalProjection_le
    (h : FourierMultiplierBound p
      (fun ξ ↦ rieszSymbol (1 : ℝ) ξ • ContinuousLinearMap.id ℂ X) C)
    (hp : 1 ≤ p) (a b : ι → ℝ)
    (g : ι → ℝ → X) (hg : ∀ i, Integrable (g i))
    (hgp : ∀ i, MemLp (𝓕⁻ (g i)) p volume) :
    eLpNorm (fun z : ℝ × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (a i) (b i) ξ (g i ξ)) z.1) p
      (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
      C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
        ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
        (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
  classical
  have hb (i : ι) : intervalProjectionSymbol X (a i) (b i) =
      intervalProjectionSymbol X (a i) (max (a i) (b i)) := by
    by_cases hab : a i ≤ b i
    · rw [max_eq_right hab]
    · rw [max_eq_left (le_of_not_ge hab),
        intervalProjectionSymbol_eq_zero (le_of_not_ge hab),
        intervalProjectionSymbol_eq_zero le_rfl]
  simp_rw [hb]
  let b' (i : ι) := max (a i) (b i)
  let F (t : ι → ℝ) (z : ℝ × (ι → Circle)) :=
    ∑ i, (z.2 i : ℂ) • 𝓕⁻ (fun ξ ↦ rieszSymbol (1 : ℝ) (ξ - t i) • g i ξ) z.1
  have hF (t : ι → ℝ) :
      eLpNorm (F t) p (volume.prod (Measure.pi fun _ : ι ↦ ν)) ≤
        C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) := by
    simpa only [F, sub_eq_add_neg, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply] using
      h.randomized_fourierInv_comp_add_le (ν := ν) (fun i ↦ -t i) g hg hgp
  have heq : (fun z : ℝ × (ι → Circle) ↦
      ∑ i, (z.2 i : ℂ) •
        𝓕⁻ (fun ξ ↦ intervalProjectionSymbol X (a i) (b' i) ξ (g i ξ)) z.1) =
        (Complex.I / 2) • (F a - F b') := by
    ext z
    dsimp only [b']
    simp only [fourierInv_intervalProjectionSymbol_eq_smul_sub (le_max_left _ _) (hg _),
      Pi.smul_apply, Pi.sub_apply, F, smul_sub, Finset.sum_sub_distrib,
      Finset.smul_sum, smul_comm _ (Complex.I / 2)]
  have hc : ‖Complex.I / 2‖ₑ = (2 : ℝ≥0∞)⁻¹ := by
    rw [eNorm_eq_nnNorm, nnNorm_div]
    norm_num
  rw [heq, eLpNorm_const_smul, hc]
  calc
    _ ≤ (2 : ℝ≥0∞)⁻¹ *
        (eLpNorm (F a) p (volume.prod (Measure.pi fun _ : ι ↦ ν)) +
          eLpNorm (F b') p (volume.prod (Measure.pi fun _ : ι ↦ ν))) :=
      mul_le_mul_right (eLpNorm_sub_le hp) _
    _ ≤ (2 : ℝ≥0∞)⁻¹ *
        (C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν)) +
        C * eLpNorm (fun z : ℝ × (ι → Circle) ↦
          ∑ i, (z.2 i : ℂ) • 𝓕⁻ (g i) z.1) p
          (volume.prod (Measure.pi fun _ : ι ↦ ν))) := by
      gcongr <;> exact hF _
    _ = _ := by
      rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

end TauCeti
