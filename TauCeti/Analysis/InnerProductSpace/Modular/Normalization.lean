/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Normalization of a bounded modular pair

For the sum `R` of the two real projections and the modulus `T` of their difference,
the identity `T² = R (2 - R)` becomes `V² = P (1 - P)` after halving both operators.
Density of the two ranges lets the regularized multiplier determine the modular group.

See Rieffel and van Daele, *A bounded operator approach to Tomita–Takesaki theory*, §3.
-/

open scoped ComplexOrder

/-- Normalize the two operators by a factor of one half. The half-modulus and its
square have dense range, and the square is the regularizer `P (1 - P)`. -/
public theorem IsSelfAdjoint.normalizedPair {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {R T : H →L[𝕜] H}
    (hr : IsSelfAdjoint R) (ht : 0 ≤ T) (hd : DenseRange T)
    (hs : ∀ v, T (T v) = R ((2 : 𝕜) • v - R v)) :
    let P := (2 : 𝕜)⁻¹ • R
    let V := (2 : 𝕜)⁻¹ • T
    IsSelfAdjoint P ∧ 0 ≤ V ∧ (∀ v, V (V v) = P (v - P v)) ∧
    DenseRange V ∧ DenseRange (fun v : H => P (v - P v)) := by
  intro P V
  have ha : IsSelfAdjoint ((2 : 𝕜)⁻¹) := by simp [IsSelfAdjoint]
  have sq (v : H) : V (V v) = P (v - P v) := by
    simp only [P, V, smul_apply]
    rw [map_smul, hs, two_smul, ← map_smul R]
    congr 2
    module
  have dense : DenseRange V := by
    apply hd.mono
    rintro _ ⟨w, rfl⟩
    refine ⟨w + w, ?_⟩
    unfold V
    rw [smul_apply]
    rw [map_add, ← two_smul 𝕜, inv_smul_smul₀ two_ne_zero]
  refine ⟨ha.smul hr, ?positive, sq, dense, ?_⟩
  case positive =>
    rw [ContinuousLinearMap.nonneg_iff_isPositive] at ht ⊢
    exact ht.smul_of_nonneg (by positivity)
  simp_rw [← sq]
  exact dense.comp dense V.continuous
