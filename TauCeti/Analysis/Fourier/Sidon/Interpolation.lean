/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Sidon.Basic
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Dual

import TauCeti.Analysis.Normed.Operator.Extend

/-!
# Sidon bounds and interpolation by measures

A continuous scalar family has a Sidon bound when the sum of the absolute values of its
coefficients is controlled by the uniform norm of each finite linear combination.
On a compact Hausdorff space this is equivalent to interpolating every family of values in
the closed unit disk by the moments of a regular complex measure with bounded total variation.
The interpolation criterion applies in particular to the integer characters of the circle.

This is the harmonic-analysis notion of a Sidon family, distinct from the additive-combinatorial
Sidon property. Coefficients are finitely supported on the selected index set, which may be
uncountable. The bound and the interpolation statement include the empty family and bound zero.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Definition 6.5.2 and the interpolation argument in the proof of Theorem 6.5.5.

The representation of continuous functionals by measures is supplied by
`MeasureTheory.VectorMeasure.regularSubmodule.dualEquiv`. The descent of the coefficient
functional through synthesis uses `LinearMap.exists_comp_eq_of_norm_le`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K]

variable [T2Space K] [MeasurableSpace K] [BorelSpace K]

/-- A Sidon family interpolates every closed-unit-disk-valued family by a regular complex
measure whose total variation is at most the Sidon bound. -/
theorem FamilySidonBound.exists_interpolating_measure {φ : ι → C(K, ℂ)} {Λ : Set ι}
    {C : ℝ≥0} (h : FamilySidonBound φ Λ C) (u : Λ → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ∃ μ : VectorMeasure K ℂ, μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧
      ∀ i : Λ, (∫ᵛ t, φ i t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i := by
  classical
  let L := Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i)
  let l := Finsupp.linearCombination ℂ u
  have hl (a : Λ →₀ ℂ) : ‖l a‖ ≤ (C : ℝ) * ‖L a‖ := by
    calc
      ‖l a‖ ≤ a.sum (fun _ z ↦ ‖z‖) := by
        simp only [l, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hu i))
      _ ≤ (C : ℝ) * ‖L a‖ := (familySidonBound_iff φ Λ C).1 h a
  obtain ⟨f, hf, hfC⟩ := l.exists_comp_eq_of_norm_le L C.coe_nonneg hl
  let μ := (VectorMeasure.regularSubmodule.dualEquiv K ℂ).symm f
  refine ⟨μ, (VectorMeasure.mem_regularSubmodule.1 μ.property), ?_, fun i ↦ ?_⟩
  · have hμ : μ.val.variation.real Set.univ ≤ C := by
      rw [← VectorMeasure.regularSubmodule.norm_def,
        (VectorMeasure.regularSubmodule.dualEquiv K ℂ).symm.norm_map]
      exact hfC
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).1 hμ
  · rw [VectorMeasure.regularSubmodule.integral_dualEquiv_symm]
    have hi := LinearMap.congr_fun hf (Finsupp.single i 1)
    simpa only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, L, l,
      Finsupp.linearCombination_single, one_smul] using hi

/-- On a compact Hausdorff space, a Sidon bound is equivalent to interpolation of all values
in the closed unit disk by regular complex measures of total variation at most that bound. -/
theorem familySidon_iff_interpolates (φ : ι → C(K, ℂ)) (Λ : Set ι) (C : ℝ≥0) :
    FamilySidonBound φ Λ C ↔ ∀ u : Λ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      ∃ μ : VectorMeasure K ℂ, μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧
        ∀ i : Λ, (∫ᵛ t, φ i t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i := by
  classical
  refine ⟨fun h ↦ h.exists_interpolating_measure,
    fun h ↦ (familySidonBound_iff φ Λ C).2 (fun a ↦ ?_)⟩
  choose u hu hau using fun i : Λ ↦ Complex.exists_norm_eq_mul_self (a i)
  obtain ⟨μ, -, hμ, hi⟩ := h u (fun i ↦ (hu i).le)
  have hsum : μ.integralContinuousMap (Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a) =
      ((a.sum (fun _ z ↦ ‖z‖) : ℝ) : ℂ) := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    simp only [map_smul, VectorMeasure.integralContinuousMap_apply, hi, smul_eq_mul]
    simp_rw [mul_comm (a _) (u _), ← hau]
    simp [Finsupp.sum]
  have hnorm : ‖μ.integralContinuousMap‖ ≤ C :=
    μ.norm_integralContinuousMap_le.trans
      ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).2 hμ)
  calc
    a.sum (fun _ z ↦ ‖z‖) = ‖μ.integralContinuousMap
        (Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a)‖ := by
      rw [hsum, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ (C : ℝ) * ‖Finsupp.linearCombination ℂ (fun i : Λ ↦ φ i) a‖ :=
      (μ.integralContinuousMap.le_opNorm _).trans (by gcongr)

/-- A set of integer frequencies has Sidon bound `C` exactly when every closed-disk datum
on it is interpolated by the character moments of a regular complex measure of variation at
most `C`. -/
theorem sidon_iff_interpolates (Λ : Set ℤ) (C : ℝ≥0) :
    SidonBound Λ C ↔ ∀ u : Λ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      ∃ μ : VectorMeasure (AddCircle (1 : ℝ)) ℂ,
        μ.variation.Regular ∧ μ.variation Set.univ ≤ C ∧ ∀ i : Λ,
          (∫ᵛ t, AddCircle.fourier i.val t ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = u i :=
  familySidon_iff_interpolates (AddCircle.fourier (T := 1)) Λ C

end TauCeti
