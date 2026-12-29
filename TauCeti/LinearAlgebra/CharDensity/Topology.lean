/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CharDensity.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The topology of a line of twisted densities

The densities twisted by a character `χ` of the determinant carry the topology of pointwise
convergence on tuples. In top degree, evaluation on any basis is a continuous linear equivalence
with ℝ. Thus this topology is the rank-one vector-space topology, independently of the evaluation
basis. The coefficient change between two bases is multiplication by the character of their
determinant. These coordinates are suitable as local models of the density and half-density line
bundles.

The construction adapts Li Xuanji’s implementation of densities in Tau Ceti PR #22145.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 16,
  Densities.
-/

public section

namespace TauCeti.CharDensity

open Topology

variable {χ : ℝ →*₀ ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The intrinsic pointwise topology on twisted densities. -/
instance : TopologicalSpace (CharDensity χ V m) :=
  TopologicalSpace.induced (DFunLike.coe : CharDensity χ V m → (Fin m → V) → ℝ) inferInstance

/-- The inclusion of twisted densities into functions on tuples is a topological embedding. -/
theorem isEmbedding_coe :
    IsEmbedding (DFunLike.coe : CharDensity χ V m → (Fin m → V) → ℝ) :=
  DFunLike.coe_injective.isEmbedding_induced

instance : T2Space (CharDensity χ V m) := isEmbedding_coe.t2Space

instance : IsTopologicalAddGroup (CharDensity χ V m) :=
  isTopologicalAddGroup_induced
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ : CharDensity χ V m →+ ((Fin m → V) → ℝ))

instance : ContinuousSMul ℝ (CharDensity χ V m) :=
  ContinuousSMul.induced
    ({ toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      CharDensity χ V m →ₗ[ℝ] ((Fin m → V) → ℝ))

/-- Evaluation on a tuple is continuous. -/
@[fun_prop]
theorem continuous_eval (v : Fin m → V) : Continuous (fun μ : CharDensity χ V m ↦ μ v) :=
  (continuous_apply v).comp isEmbedding_coe.continuous

end TauCeti.CharDensity

namespace Module.Basis

open TauCeti

variable {χ : ℝ →*₀ ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Evaluation on any basis is a topological linear coordinate on the line of twisted densities. -/
noncomputable def charDensityContinuousLinearEquiv (b : Module.Basis (Fin m) ℝ V) (χ : ℝ →*₀ ℝ) :
    CharDensity χ V m ≃L[ℝ] ℝ :=
  haveI := (charDensityEquiv b χ).symm.finiteDimensional
  (charDensityEquiv b χ).toContinuousLinearEquiv

@[simp]
theorem charDensityContinuousLinearEquiv_apply (b : Module.Basis (Fin m) ℝ V)
    (μ : CharDensity χ V m) : charDensityContinuousLinearEquiv b χ μ = μ b :=
  charDensityEquiv_apply b μ

@[simp]
theorem charDensityContinuousLinearEquiv_symm_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    (charDensityContinuousLinearEquiv b χ).symm c = charDensity b χ c :=
  charDensityEquiv_symm_apply b c

/-- Constructing a twisted density with coefficient `c` in a fixed basis is continuous in `c`. -/
@[fun_prop]
theorem continuous_charDensity (b : Module.Basis (Fin m) ℝ V) (χ : ℝ →*₀ ℝ) :
    Continuous (charDensity b χ) :=
  (charDensityContinuousLinearEquiv b χ).symm.continuous.congr
    (charDensityContinuousLinearEquiv_symm_apply b)

/-- Continuity into the line of twisted densities can be checked in any single basis. -/
theorem continuous_iff_eval_basis {X : Type*} [TopologicalSpace X]
    (b : Module.Basis (Fin m) ℝ V) {f : X → CharDensity χ V m} :
    Continuous f ↔ Continuous (fun x ↦ f x b) := by
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_toHomeomorph,
    charDensityContinuousLinearEquiv_apply] using
    (charDensityContinuousLinearEquiv b χ).toHomeomorph.comp_continuous_iff (f := f) |>.symm

end Module.Basis
