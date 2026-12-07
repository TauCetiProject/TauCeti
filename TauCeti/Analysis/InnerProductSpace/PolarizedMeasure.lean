/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Polarized complex measures of a family of measures

Let `H` be a complex vector space and `μ : H → Measure X` a family of finite measures indexed by
the vectors of `H`, such as the diagonal measures `B ↦ ⟪ξ, P(B) ξ⟫` of a projection-valued
measure, of a representation of `C(K, ℂ)`, or of a spectral family. Complex polarization gives,
for every pair of vectors, the complex measure

`μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))`

(`TauCeti.polarizedMeasure`), each `μ_v` regarded as a complex measure with constant density `1`.
This file collects what holds for every such family:

* the polarization formula for the values (`TauCeti.polarizedMeasure_apply`);
* the variation of `μ_(ψ,ξ)` is dominated by the average of the four measures in the formula
  (`TauCeti.variation_polarizedMeasure_le`);
* if `μ_(c v) = μ_v` for `|c| = 1`, swapping the vectors conjugates the values
  (`TauCeti.polarizedMeasure_swap_apply`);
* if `H` is an inner product space and `μ_v` has total mass `‖v‖²`, the total variation is at most
  `‖ψ‖² + ‖ξ‖²` (`TauCeti.variation_real_univ_polarizedMeasure_le_add`), and at most
  `2 ‖ψ‖ ‖ξ‖` when moreover `μ_(ψ,ξ)` is sesquilinear in the scalars
  (`TauCeti.variation_polarizedMeasure_univ_le`).

## Provenance

The four-term formula was adapted, for `TauCeti.ProjValMeasure.polarizedComplexMeasure`, from the
maintained Kitware DKPS formalization (AIQ-Kitware, Apache-2.0):
https://github.com/AIQ-Kitware/aiq-dkps-formalization
(`ForTauCeti/Analysis/InnerProductSpace/BorelCalculus/Polarization.lean`). The variation bounds
and the conjugate symmetry were first proved for
`TauCeti.StarAlgHom.representationPolarizedMeasure`.
-/

public section

open Complex MeasureTheory MeasureTheory.VectorMeasure Set
open scoped ENNReal NNReal

namespace TauCeti

section Module

variable {X H : Type*} [MeasurableSpace X] [AddCommGroup H] [Module ℂ H] (μ : H → Measure X)

/-- The **polarized complex measure** `μ_(ψ,ξ) = ¼ (μ_(ξ+ψ) + i μ_(ξ+iψ) - μ_(ξ-ψ) - i μ_(ξ-iψ))`
of a family of measures `μ` indexed by the vectors of a complex vector space, each `μ_v` regarded
as a complex measure with constant density `1`. -/
noncomputable def polarizedMeasure (ψ ξ : H) : ComplexMeasure X :=
  (1 / 4 : ℂ) •
    ((μ (ξ + ψ)).withDensityᵥ (fun _ ↦ (1 : ℂ)) + I • (μ (ξ + I • ψ)).withDensityᵥ (fun _ ↦ 1) -
      (μ (ξ - ψ)).withDensityᵥ (fun _ ↦ 1) - I • (μ (ξ - I • ψ)).withDensityᵥ (fun _ ↦ 1))

/-- The polarized measure is the four-term polarization of the measures `μ_v`, each regarded as a
complex measure with constant density `1`. -/
theorem polarizedMeasure_def (ψ ξ : H) :
    polarizedMeasure μ ψ ξ = (1 / 4 : ℂ) •
      ((μ (ξ + ψ)).withDensityᵥ (fun _ ↦ (1 : ℂ)) + I • (μ (ξ + I • ψ)).withDensityᵥ (fun _ ↦ 1) -
        (μ (ξ - ψ)).withDensityᵥ (fun _ ↦ 1) - I • (μ (ξ - I • ψ)).withDensityᵥ (fun _ ↦ 1)) :=
  (rfl)

variable [∀ v, IsFiniteMeasure (μ v)]

/-- The values of the polarized measure, by the polarization formula. -/
theorem polarizedMeasure_apply (ψ ξ : H) {B : Set X} (hB : MeasurableSet B) :
    polarizedMeasure μ ψ ξ B =
      (1 / 4 : ℂ) * ((μ (ξ + ψ)).real B + I * (μ (ξ + I • ψ)).real B - (μ (ξ - ψ)).real B -
        I * (μ (ξ - I • ψ)).real B) := by
  simp [polarizedMeasure, withDensityᵥ_one_apply hB]

/-- The variation of the polarized measure is dominated by the average of the four measures in
the polarization formula. -/
theorem variation_polarizedMeasure_le (ψ ξ : H) :
    (polarizedMeasure μ ψ ξ).variation ≤
      (4⁻¹ : ℝ≥0) • (μ (ξ + ψ) + μ (ξ + I • ψ) + μ (ξ - ψ) + μ (ξ - I • ψ)) := by
  have h4 : ‖(1 / 4 : ℂ)‖₊ = 4⁻¹ := by
    ext
    simp
  rw [polarizedMeasure, variation_smul, h4]
  gcongr
  grw [variation_sub_le, variation_sub_le, variation_add_le]
  simp [variation_smul]

/-- **Conjugate symmetry.** If `μ_(c v) = μ_v` for every unimodular scalar `c`, exchanging the two
vectors conjugates the values of the polarized measure. -/
theorem polarizedMeasure_swap_apply (hμ : ∀ (c : ℂ) v, ‖c‖ = 1 → μ (c • v) = μ v) (ψ ξ : H)
    (B : Set X) : polarizedMeasure μ ξ ψ B = starRingEnd ℂ (polarizedMeasure μ ψ ξ B) := by
  by_cases hB : MeasurableSet B
  swap
  · simp [VectorMeasure.not_measurable _ hB]
  have h₁ : ψ + I • ξ = I • (ξ - I • ψ) := by
    rw [smul_sub, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have h₂ : ψ - I • ξ = (-I) • (ξ + I • ψ) := by
    rw [smul_add, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_eq_neg_add]
  have h₃ : ψ - ξ = (-1 : ℂ) • (ξ - ψ) := by rw [neg_one_smul, neg_sub]
  rw [polarizedMeasure_apply μ _ _ hB, polarizedMeasure_apply μ _ _ hB, h₁, h₂, h₃, add_comm ψ ξ,
    hμ I _ (by simp), hμ (-I) _ (by simp), hμ (-1) _ (by simp)]
  simp only [map_mul, map_sub, _root_.map_add, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]
  ring

end Module

section InnerProductSpace

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (μ : H → Measure X) [∀ v, IsFiniteMeasure (μ v)]

/-- If each `μ_v` has total mass `‖v‖²`, the total variation of the polarized measure is at most
`‖ψ‖² + ‖ξ‖²`, the average of the masses `‖ξ + iᵏ ψ‖²` of the four measures in the polarization
formula. -/
theorem variation_real_univ_polarizedMeasure_le_add (hμ : ∀ v, (μ v).real univ = ‖v‖ ^ 2)
    (ψ ξ : H) : (polarizedMeasure μ ψ ξ).variation.real univ ≤ ‖ψ‖ ^ 2 + ‖ξ‖ ^ 2 := by
  refine (ENNReal.toReal_mono (measure_ne_top _ univ)
    (Measure.le_iff'.1 (variation_polarizedMeasure_le μ ψ ξ) univ)).trans_eq ?_
  have h1 := parallelogram_law_with_norm ℂ ξ ψ
  have h2 := parallelogram_law_with_norm ℂ ξ (I • ψ)
  rw [norm_smul, norm_I, one_mul] at h2
  rw [← measureReal_def, measureReal_nnreal_smul_apply, measureReal_add_apply,
    measureReal_add_apply, measureReal_add_apply]
  simp only [hμ, NNReal.coe_inv, NNReal.coe_ofNat]
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * h2

/-- If each `μ_v` has total mass `‖v‖²` and the polarized measures are conjugate-homogeneous in
the first vector and homogeneous in the second, the total variation of `μ_(ψ,ξ)` is at most
`2 ‖ψ‖ ‖ξ‖`. Rescaling `ψ` and `ξ` by reciprocal positive factors does not change `μ_(ψ,ξ)`, and
optimizes the bound `‖ψ‖² + ‖ξ‖²`. -/
theorem variation_polarizedMeasure_univ_le (hμ : ∀ v, (μ v).real univ = ‖v‖ ^ 2)
    (hl : ∀ (c : ℂ) ψ ξ, polarizedMeasure μ (c • ψ) ξ = star c • polarizedMeasure μ ψ ξ)
    (hr : ∀ (c : ℂ) ψ ξ, polarizedMeasure μ ψ (c • ξ) = c • polarizedMeasure μ ψ ξ) (ψ ξ : H) :
    (polarizedMeasure μ ψ ξ).variation univ ≤ ENNReal.ofReal (2 * ‖ψ‖ * ‖ξ‖) := by
  rcases eq_or_ne ψ 0 with rfl | hψ
  · have h0 : polarizedMeasure μ 0 ξ = 0 := by
      rw [← zero_smul ℂ (0 : H), hl]
      ext B
      simp
    simp [h0]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have h0 : polarizedMeasure μ ψ 0 = 0 := by
      rw [← zero_smul ℂ (0 : H), hr]
      ext B
      simp
    simp [h0]
  set t := Real.sqrt (‖ξ‖ / ‖ψ‖)
  have ht : 0 < t := Real.sqrt_pos.2 (by positivity)
  have ht2 : t ^ 2 = ‖ξ‖ / ‖ψ‖ := Real.sq_sqrt (by positivity)
  have hscale : polarizedMeasure μ ψ ξ =
      polarizedMeasure μ ((t : ℂ) • ψ) (((t⁻¹ : ℝ) : ℂ) • ξ) := by
    rw [hl, hr, smul_smul]
    simp [ht.ne']
  rw [← ofReal_measureReal, hscale]
  refine ENNReal.ofReal_le_ofReal
    ((variation_real_univ_polarizedMeasure_le_add μ hμ _ _).trans_eq ?_)
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, abs_inv, mul_pow,
    inv_pow, ht2]
  field_simp
  ring

end InnerProductSpace

end TauCeti
