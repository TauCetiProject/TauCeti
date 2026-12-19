/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Continuity
public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.RepresentationTheory.Continuous.ExteriorPower

/-!
# Exterior powers of jointly continuous representations

The exterior powers of a finite module with a jointly continuous action again carry
jointly continuous actions for the module topology. In particular the top exterior power
can be compared with the determinant representation when the rank is constant.

Joint continuity follows from `Representation.continuous_exteriorPower_apply` by the orbit
criterion `TauCeti.ContinuousRep.ofOrbit` for finite modules.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] (d : ℕ) [TopologicalSpace (⋀[A]^d M)] [IsModuleTopology A (⋀[A]^d M)]

/-- The action on the exterior power, taking each wedge to the wedge of the translates. -/
noncomputable def exteriorPower (ρ : ContinuousRep Γ A M) : ContinuousRep Γ A (⋀[A]^d M) :=
  have := IsModuleTopology.toContinuousAdd A (⋀[A]^d M)
  have := IsModuleTopology.toContinuousSMul A (⋀[A]^d M)
  ofOrbit (ρ.toRepresentation.exteriorPower d)
    (ρ.toRepresentation.continuous_exteriorPower_apply ρ.continuous_orbit d)

@[simp]
theorem toRepresentation_exteriorPower (ρ : ContinuousRep Γ A M) :
    (ρ.exteriorPower d).toRepresentation = ρ.toRepresentation.exteriorPower d := by
  simp [exteriorPower]

@[simp]
theorem exteriorPower_apply (ρ : ContinuousRep Γ A M) (g : Γ) :
    ρ.exteriorPower d g = _root_.exteriorPower.map d (ρ g) := by
  simp [exteriorPower]

/-- Exterior powers commute with restriction. -/
@[simp]
theorem res_exteriorPower {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ']
    (ρ : ContinuousRep Γ A M) (φ : Γ' →ₜ* Γ) :
    (ρ.exteriorPower d).res φ = (ρ.res φ).exteriorPower d :=
  ext fun _ _ ↦ by simp

end TauCeti.ContinuousRep
