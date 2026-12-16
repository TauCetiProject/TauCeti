/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Operations
public import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.Topology.Algebra.Module.Multilinear.ModuleTopology

/-!
# Exterior powers of jointly continuous representations

The exterior powers of a finite module with a jointly continuous action again carry
jointly continuous actions for the module topology. In particular the top exterior power
can be compared with the determinant representation when the rank is constant.

As in `Representation.continuous_exteriorPower_apply`, it suffices to check orbits of wedges.
Here `IsModuleTopology.continuous_multilinearMap` applies over any topological commutative ring.
-/

public section

namespace TauCeti.ContinuousRep

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [IsModuleTopology A M]
  [Module.Finite A M] (d : ℕ) [TopologicalSpace (⋀[A]^d M)] [IsModuleTopology A (⋀[A]^d M)]

/-- The action on the exterior power, taking each wedge to the wedge of the translates. -/
noncomputable def exteriorPower (ρ : ContinuousRep Γ A M) : ContinuousRep Γ A (⋀[A]^d M) where
  toRepresentation := ρ.toRepresentation.exteriorPower d
  continuous_action := by
    have := IsModuleTopology.toContinuousAdd A (⋀[A]^d M)
    have := IsModuleTopology.toContinuousSMul A (⋀[A]^d M)
    refine (IsModuleTopology.continuous_linearMap_apply_iff
      (ρ.toRepresentation.exteriorPower d)).2 fun x ↦ ?_
    induction _root_.exteriorPower.mem_span_ιMulti x using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      simp only [Representation.exteriorPower_apply_ιMulti, coe_toRepresentation]
      exact (IsModuleTopology.continuous_multilinearMap
        (_root_.exteriorPower.ιMulti A d (M := M)).toMultilinearMap).comp
          (continuous_pi fun i ↦ ρ.continuous_orbit (v i))
    | zero => simpa only [map_zero] using continuous_const
    | add x y _ _ hx hy => simp only [map_add]; exact hx.add hy
    | smul c x _ hx => simp only [map_smul]; exact hx.const_smul c

@[simp]
theorem toRepresentation_exteriorPower (ρ : ContinuousRep Γ A M) :
    (ρ.exteriorPower d).toRepresentation = ρ.toRepresentation.exteriorPower d :=
  (rfl)

@[simp]
theorem exteriorPower_apply (ρ : ContinuousRep Γ A M) (g : Γ) :
    ρ.exteriorPower d g = _root_.exteriorPower.map d (ρ g) :=
  ρ.toRepresentation.exteriorPower_apply d g

/-- Exterior powers commute with restriction. -/
@[simp]
theorem res_exteriorPower {Γ' : Type*} [Monoid Γ'] [TopologicalSpace Γ']
    (ρ : ContinuousRep Γ A M) (φ : Γ' →ₜ* Γ) :
    (ρ.exteriorPower d).res φ = (ρ.res φ).exteriorPower d :=
  ext fun _ _ ↦ by simp

end TauCeti.ContinuousRep
