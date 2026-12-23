/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.CircularUnitary.Eigenangles
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

/-!
# Checks for Weyl's integration formula on `U(n)`

Sanity checks for Weyl's integration formula and for the eigenvalues of a Haar unitary matrix:

* at `n = 1` the formula says that a Haar unitary `1 × 1` matrix is `(e^{iθ})` with `θ` uniform on
  `[0, 2π)`;
* at `n = 2` the density is `(8π²)⁻¹ |e^{iθ₁} - e^{iθ₂}|²`;
* the empty set contains no eigenvalue, with probability one, by the Toeplitz formula for gap
  probabilities;
* the mean number of eigenangles in a window `B` is `n / (2π)` times its length.
-/

public section

open MeasureTheory Matrix Complex Finset
open scoped ENNReal

namespace TauCeti.Probability.WeylIntegrationExamples

/-- Every function on `U(1)` is a class function, and Weyl's formula says that the eigenangle is
uniform on `[0, 2π)`. -/
example {f : unitaryGroup (Fin 1) ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U, f U ∂haarProb (unitaryGroup (Fin 1) ℂ) =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ico 0 (2 * Real.pi), f (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp θ) := by
  have hcomm (U V : unitaryGroup (Fin 1) ℂ) : V * U = U * V :=
    (Commute.of_map (f := Unitary.toUnits) Unitary.toUnits_injective
      (GeneralLinearGroup.commute_of_subsingleton (Unitary.toUnits V) (Unitary.toUnits U))).eq
  have h (θ : Fin 1 → ℝ) : (fun j ↦ Circle.exp (θ j)) = fun _ ↦ Circle.exp (θ default) :=
    funext fun j ↦ by rw [Unique.eq_default j]
  have hp : MeasurePreserving (fun θ : Fin 1 → ℝ ↦ θ default)
      (Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)))
      (volume.restrict (Set.Ico 0 (2 * Real.pi))) := by
    have h := measurePreserving_funUnique (volume.restrict (Set.Ico 0 (2 * Real.pi))) (Fin 1)
    simp only [MeasurableEquiv.funUnique_apply] at h
    -- The two product measures differ only in the `Fintype` instance on `Fin 1`.
    convert h
  have hfm : Measurable fun θ : ℝ ↦ f (unitaryTorusHom (Fin 1) fun _ ↦ Circle.exp θ) :=
    hf.comp (Continuous.measurable (by fun_prop))
  rw [lintegral_haarProb_unitaryGroup_of_conjInvariant hf.aemeasurable
      fun U V ↦ by rw [hcomm U V, mul_inv_cancel_right],
    ← hp.lintegral_comp hfm]
  simp [h]

/-- At `n = 2` the eigenangle density is `(8π²)⁻¹ |e^{iθ₁} - e^{iθ₂}|²`. -/
example {f : unitaryGroup (Fin 2) ℂ → ℂ} (hf : Continuous f)
    (hfc : ∀ U V, f (V * U * V⁻¹) = f U) :
    ∫ U, f U ∂haarProb (unitaryGroup (Fin 2) ℂ) =
      (8 * Real.pi ^ 2)⁻¹ • ∫ θ, ‖exp (θ 1 * I) - exp (θ 0 * I)‖ ^ 2 •
          f (unitaryTorusHom (Fin 2) fun j ↦ Circle.exp (θ j))
        ∂Measure.pi fun _ ↦ volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hc : ((2 * Real.pi) ^ 2 * (Nat.factorial 2 : ℕ))⁻¹ = (8 * Real.pi ^ 2)⁻¹ := by
    norm_num [Nat.factorial]
    ring
  rw [integral_haarProb_unitaryGroup_of_conjInvariant hf.aestronglyMeasurable hfc, hc]
  simp only [Fin.prod_univ_two, Fin.Ioi_zero_eq_map, h1, prod_empty, mul_one]
  simp

/-- The empty set contains no eigenvalue of a Haar unitary matrix, with probability one. -/
example (n : ℕ) : (haarProb (unitaryGroup (Fin n) ℂ)).real
    {U | Disjoint (spectrum ℂ (U : Matrix (Fin n) (Fin n) ℂ)) ∅} = 1 := by
  rw [measureReal_haarProb_disjoint_spectrum n MeasurableSet.empty]
  have h : (Matrix.of fun _ _ ↦ 0 : Matrix (Fin n) (Fin n) ℂ) = 0 := Matrix.of_zero
  simp [h]

/-- The mean number of eigenangles of a Haar unitary matrix in a bounded window `B ⊆ [0, 2π)` is
`n / (2π)` times the length of `B`. -/
example (n : ℕ) {B : Set ℝ} (hB : MeasurableSet B) (hB' : B ⊆ Set.Ico 0 (2 * Real.pi)) :
    ∫⁻ U, ((U : Matrix (Fin n) (Fin n) ℂ).eigenanglePointMeasure.count B : ℝ≥0∞)
        ∂haarProb (unitaryGroup (Fin n) ℂ) =
      ENNReal.ofReal (n / (2 * Real.pi)) * volume B := by
  have hc : IsCompact (closure B) :=
    ((Metric.isBounded_Ico 0 (2 * Real.pi)).subset hB').isCompact_closure
  have hre : RCLike.re ((n : ℂ) / (2 * Real.pi)) = n / (2 * Real.pi) := by
    exact_mod_cast ofReal_re (n / (2 * Real.pi))
  rw [(isDeterminantal_eigenanglePointMeasure_haarProb n).lintegral_count hB hc]
  simp_rw [cueKernel_self, hre]
  rw [setLIntegral_const, Measure.restrict_apply hB, Set.inter_eq_left.2 hB']

end TauCeti.Probability.WeylIntegrationExamples
