/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.VectorValued.Representation

/-!
# Holomorphic vector-valued modular forms

The interface records component holomorphy, modular covariance, and a uniform cusp bound.
-/

public section

open MatrixGroups ModularGroup UpperHalfPlane
open scoped Manifold MatrixGroups

namespace TauCeti

/-- The component functions of `F` are linearly independent over `ℂ`. -/
def HasIndependentComponents {d : ℕ} (F : ℍ → Fin d → ℂ) : Prop :=
  LinearIndependent ℂ fun j : Fin d ↦ fun τ : ℍ ↦ F τ j

/-- Component independence can be used through the underlying coordinate functions. -/
theorem hasIndependentComponents_iff {d : ℕ} (F : ℍ → Fin d → ℂ) :
    HasIndependentComponents F ↔
      LinearIndependent ℂ fun j : Fin d ↦ fun τ : ℍ ↦ F τ j := Iff.rfl

/-- A holomorphic vector-valued modular form of weight `k` for `ρ`: holomorphic components,
the weight-`k` automorphy law, and holomorphy at the cusp in the form of a uniform bound high in
the upper half-plane.  Exponential cusp growth alone (weak holomorphy) is not sufficient. -/
structure IsVectorValuedModularForm {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (k : ℤ) (F : ℍ → Fin d → ℂ) : Prop where
  component_mdifferentiable : ∀ j, MDiff fun τ ↦ F τ j
  map_smul : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
    F (γ • τ) = denom γ τ ^ k • ρ γ (F τ)
  isBoundedAtImInfty : IsBoundedAtImInfty F

/-- A uniform cusp bound is in particular an exponential cusp bound with zero rate. -/
theorem _root_.UpperHalfPlane.IsBoundedAtImInfty.exists_exponential_cusp_bound
    {α : Type*} [Norm α] {F : ℍ → α} (hF : IsBoundedAtImInfty F) :
    ∃ A C Y : ℝ, 0 ≤ C ∧
      ∀ τ : ℍ, Y ≤ τ.im → ‖F τ‖ ≤ C * Real.exp (A * τ.im) := by
  obtain ⟨M, Y, hM⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hF
  refine ⟨0, max M 0, Y, le_max_right M 0, fun τ hτ ↦ ?_⟩
  simpa using (hM τ hτ).trans (le_max_left M 0)

end TauCeti
