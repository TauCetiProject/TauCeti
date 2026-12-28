/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import TauCeti.Analysis.Complex.UpperHalfPlane.Growth
public import TauCeti.NumberTheory.ModularForms.VectorValued.Representation
import TauCeti.RepresentationTheory.FunLeft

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


/-- Forward translation covariance extends to every integral translation by subgroup closure. -/
theorem seed_T_zpow_smul {d : ℕ} (ρ : FullModularGroupRepresentation d)
    (seed : ℍ → Fin d → ℂ) (hT : ∀ τ, seed (T • τ) = ρ T (seed τ))
    (n : ℤ) (τ : ℍ) : seed (T ^ n • τ) = ρ (T ^ n) (seed τ) := by
  have hmem : T ∈ (ρ.funLeft ℍ).stabilizer seed := by
    rw [Representation.mem_stabilizer]
    funext z
    rw [Representation.funLeft_apply, ← hT, smul_inv_smul]
  have h := congrFun (Representation.mem_stabilizer.mp
    (((ρ.funLeft ℍ).stabilizer seed).zpow_mem hmem n)) (T ^ n • τ)
  simpa only [Representation.funLeft_apply, inv_smul_smul] using h.symm

end TauCeti
