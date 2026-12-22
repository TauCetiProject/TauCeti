/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic

/-!
# Slash covariance for vector-valued weak forms

A vector-valued weak modular form has holomorphic components with at most exponential growth
at each cusp. Those two conditions are expressed by `IsWeakForm ⊥ k` for each component.
Covariance for a representation is expressed separately: the componentwise weight-`k` slash
by a group element agrees with multiplication by its representation matrix. The lemmas below
relate this slash identity to the pointwise transformation law and show its closure under
addition and scalar multiplication.
-/

public section

open Matrix ModularForm UpperHalfPlane
open scoped MatrixGroups Pointwise

namespace TauCeti.VectorValuedModularForm

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {γ : SL(2, ℤ)}
  {k r : ℤ} {F G : ℍ → ι → ℂ}

/-- The componentwise slash identity at a point is equivalent to the direct weight
transformation law at that point. -/
theorem slash_apply_eq_mulVec_iff (τ : ℍ) :
    (∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) ↔
      F (γ • τ) = denom γ τ ^ k • (A *ᵥ F τ) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [SL_slash_apply, _root_.zpow_neg, ← div_eq_mul_inv,
    div_eq_iff (zpow_ne_zero _ (denom_ne_zero γ τ)), Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The zero function satisfies the slash identity for every weight and matrix. -/
theorem zero_slash_eq_mulVec (τ : ℍ) (i : ι) :
    ((0 : ℍ → ℂ) ∣[k] γ) τ = (A *ᵥ (0 : ι → ℂ)) i := by
  simp only [SlashAction.zero_slash, Matrix.mulVec_zero, Pi.zero_apply]

/-- The componentwise slash identity for a fixed matrix is preserved by addition. -/
theorem add_slash_eq_mulVec (τ : ℍ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i)
    (hG : ∀ i, ((fun z ↦ G z i) ∣[k] γ) τ = (A *ᵥ G τ) i) (i : ι) :
    ((fun z ↦ F z i + G z i) ∣[k] γ) τ = (A *ᵥ (F τ + G τ)) i := by
  rw [show (fun z ↦ F z i + G z i) = (fun z ↦ F z i) + (fun z ↦ G z i) from rfl,
    SlashAction.add_slash, Matrix.mulVec_add, Pi.add_apply, Pi.add_apply, hF i, hG i]

/-- Multiplying by a scalar function invariant at `τ` under the weight-`r` slash by `γ`
preserves the componentwise matrix identity and adds `r` to the weight. -/
theorem smul_slash_eq_mulVec {s : ℍ → ℂ} (τ : ℍ) (hs : (s ∣[r] γ) τ = s τ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) (i : ι) :
    ((fun z ↦ s z • F z i) ∣[r + k] γ) τ = (A *ᵥ (s τ • F τ)) i := by
  rw [show (fun z ↦ s z • F z i) = s * (fun z ↦ F z i) from rfl, mul_slash_SL2,
    Pi.mul_apply, hs, hF i, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Constant scalar multiplication preserves the componentwise slash identity. -/
theorem const_smul_slash_eq_mulVec (c : ℂ) (τ : ℍ)
    (hF : ∀ i, ((fun z ↦ F z i) ∣[k] γ) τ = (A *ᵥ F τ) i) (i : ι) :
    ((fun z ↦ c • F z i) ∣[k] γ) τ = (A *ᵥ (c • F τ)) i := by
  simpa only [zero_add, Function.const_apply] using
    smul_slash_eq_mulVec τ (congrFun (is_invariant_const γ c) τ) hF i

end TauCeti.VectorValuedModularForm
