/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.LexChamber
public import TauCeti.Probability.Determinantal.Ensemble
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.LexChamber

/-!
# Complex determinantal ensembles on the lexicographic chamber

The density of a labelled determinantal ensemble does not depend on the order of the particles. So
for an ensemble on `ℂ ^ n` with Lebesgue reference measure, the integral of a permutation-invariant
statistic is `n!` times the integral of the statistic against the density over the lexicographic
chamber `TauCeti.lexChamber n`, where the particles are listed in increasing lexicographic order.

## Main results

* `TauCeti.lintegral_determinantalEnsemble_eq_factorial_mul_setLIntegral_lexChamber`: integration
  of symmetric statistics over the chamber.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- **Symmetric statistics of a complex determinantal ensemble.** The integral of a
permutation-invariant function `F` against a determinantal ensemble on `ℂ ^ n` is `n!` times the
integral of `F` against the determinantal density over the lexicographic chamber. The function `F`
need not be measurable. -/
theorem lintegral_determinantalEnsemble_eq_factorial_mul_setLIntegral_lexChamber
    {φ : Fin n → ℂ → 𝕜} (hφ : ∀ k, AEMeasurable (φ k)) {F : (Fin n → ℂ) → ℝ≥0∞}
    (hF : ∀ (σ : Equiv.Perm (Fin n)) (z : Fin n → ℂ), F (z ∘ σ) = F z) :
    ∫⁻ z, F z ∂determinantalEnsemble volume φ =
      n.factorial * ∫⁻ z in lexChamber n, ENNReal.ofReal (determinantalDensity φ z) * F z := by
  rw [determinantalEnsemble_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (aemeasurable_determinantalDensity hφ).ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← volume_pi]
  exact lintegral_eq_factorial_mul_setLIntegral_lexChamber fun σ z ↦ by
    simp only [Pi.mul_apply, determinantalDensity_comp_perm, hF]

end TauCeti
