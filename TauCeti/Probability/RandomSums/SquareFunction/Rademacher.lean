/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Probability.Distributions.Rademacher.Moment
import TauCeti.Probability.RandomSums.SquareFunction

/-!
# Khintchine's lower inequality in `ℓ¹`

For finitely many vectors `xᵢ` in real `ℓ¹(α)`, over an arbitrary index type `α`, the sum over the
coordinates `k` of the Euclidean norms `(∑ᵢ xᵢ(k)²)^{1/2}` is at most `K` times the average of
`‖∑ᵢ εᵢ xᵢ‖` over the uniform sign cube, where `K = TauCeti.kahaneConst 1 2` is the constant of
Kahane's inequality between the first and the second Rademacher moments
(`TauCeti.tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm`). It is the square-function
estimate `TauCeti.squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul` in `L¹` of the counting
measure on each finite set of coordinates.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.3, pp. 28–29.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- **Khintchine's lower inequality in `ℓ¹`.** For finitely many `xᵢ ∈ ℓ¹(α)`, the sum over the
coordinates `k` of the Euclidean norms `(∑ᵢ xᵢ(k)²)^{1/2}` is at most `kahaneConst 1 2` times the
average of `‖∑ᵢ εᵢ xᵢ‖` over the uniform sign cube. -/
theorem tsum_ofReal_sqrt_sum_sq_le_kahaneConst_mul_eLpNorm {ι α : Type*} [Fintype ι]
    (x : ι → lp (fun _ : α ↦ ℝ) 1) :
    ∑' k, ENNReal.ofReal √(∑ i, x i k ^ 2) ≤
      kahaneConst 1 2 * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • x i) 1 (uniformOn Set.univ) := by
  classical
  -- It suffices to bound the sum over each finite set `t` of coordinates.
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t ↦ ?_
  let _ : MeasurableSpace t := ⊤
  -- The square function estimate in `L¹` of the counting measure on `t`, with Kahane's inequality
  -- between the first and the second moment as the scalar comparison.
  have h := squareFunctionNorm_le_mul_eLpNorm_eLpNorm_sum_smul (μ := Measure.count) (s := 1)
    (p := 1) (P := uniformOn (Set.univ : Set (ι → ℤˣ))) (ξ := fun i ε ↦ ((ε i : ℤ) : ℝ))
    (f := fun i (k : t) ↦ x i k) (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable)
    (fun _ ↦ StronglyMeasurable.of_discrete.aestronglyMeasurable) (a := kahaneConst 1 2)
    fun c ↦ by
      have hK := rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment one_pos c
      rw [rademacherSecondMoment_eq_norm_toLp_two (𝕜 := ℝ), EuclideanSpace.norm_eq] at hK
      have hmom := eLpNorm_sum_units_smul_eq_ofReal_rademacherMoment one_pos c
      rw [ENNReal.ofReal_one] at hmom
      calc ENNReal.ofReal √(∑ i, ‖c i‖ ^ 2)
          ≤ ENNReal.ofReal (kahaneConst 1 2 * rademacherMoment 1 c) :=
            ENNReal.ofReal_le_ofReal (by simpa using hK)
        _ = kahaneConst 1 2 * eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ((ε i : ℤ) : ℝ) • c i) (min 1 1)
              (uniformOn Set.univ) := by
            rw [ENNReal.ofReal_mul NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal, ← hmom, min_self]
            simp [Units.smul_def]
  -- The left side is the `L¹` norm for the counting measure on `t`.
  simp only [squareFunctionNorm_def, Real.norm_eq_abs, sq_abs] at h
  rw [eLpNorm_one_eq_lintegral_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable,
    lintegral_count, tsum_fintype] at h
  refine le_of_eq_of_le ?_ (h.trans (mul_le_mul_right ?_ _))
  · rw [← Finset.sum_coe_sort t]
    exact Finset.sum_congr rfl fun k _ ↦ (Real.eNorm_eq_ofReal (Real.sqrt_nonneg _)).symm
  -- On the right, the `L¹` norm on `t` is at most the `ℓ¹` norm.
  refine eLpNorm_mono_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable fun ε ↦ ?_
  rw [eNorm_eq_self, eLpNorm_one_eq_lintegral_eNorm
    StronglyMeasurable.of_discrete.aestronglyMeasurable, lintegral_count]
  calc ∑' k : t, ‖∑ i, ((ε i : ℤ) : ℝ) • x i k‖ₑ
      ≤ ∑' k, ‖(∑ i, ε i • x i) k‖ₑ := by
        refine le_of_eq_of_le ?_
          (tsum_comp_le_tsum_of_injective (Subtype.val_injective (p := (· ∈ t))) _)
        simp [Units.smul_def]
    _ = ‖∑ i, ε i • x i‖ₑ := by
        simpa using (lp.enorm_rpow_eq_tsum (by simp) (∑ i, ε i • x i)).symm

end TauCeti
