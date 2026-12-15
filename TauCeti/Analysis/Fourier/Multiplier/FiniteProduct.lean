/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Basic

/-!
# Finite products of scalar Fourier multipliers

The bound for a finite product of scalar symbols is the product of their bounds, on
arbitrary complex Banach fibres. This supplies tensor multiplier estimates by applying
the composition rule to the coordinate symbols, including the empty product.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {ι V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞}

/-- Finite products of scalar Fourier multiplier symbols have the product bound.
No restriction on the exponent is needed. -/
theorem fourierMultiplierBound_finsetProd {s : Finset ι} {m : ι → V → ℂ} {C : ι → ℝ≥0}
    (h : ∀ i ∈ s, FourierMultiplierBound p
      (fun ξ ↦ m i ξ • ContinuousLinearMap.id ℂ X) (C i)) :
    FourierMultiplierBound p
      (fun ξ ↦ (∏ i ∈ s, m i ξ) • ContinuousLinearMap.id ℂ X) (∏ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hnorm : ‖ContinuousLinearMap.id ℂ X‖₊ ≤ 1 := by
      exact_mod_cast (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X))
    simpa only [Finset.prod_empty, one_smul] using
      ((ContinuousLinearMap.id ℂ X).fourierMultiplierBound_const (V := V) (p := p)).mono
        hnorm
  | @insert i s hi ih =>
    have hs := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    have hb := (h i (Finset.mem_insert_self i s)).comp hs
    simpa only [Finset.prod_insert hi, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul,
      mul_comm] using hb

end TauCeti
