/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.HalfDensity.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The topology of the half-density line

Half-densities carry the topology of pointwise convergence on tuples, as densities do
(`TauCeti.LinearAlgebra.Density.Topology`). In top degree, evaluation on any basis is a continuous
linear equivalence with `ℝ`, so this is the rank-one vector-space topology, independently of the
evaluation basis. These coordinates are the local models of the half-density line bundle.

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5.
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

namespace TauCeti.HalfDensity

open Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- The intrinsic pointwise topology on half-densities. -/
instance : TopologicalSpace (HalfDensity V m) :=
  TopologicalSpace.induced (DFunLike.coe : HalfDensity V m → (Fin m → V) → ℝ) inferInstance

/-- The inclusion of half-densities into functions on tuples is a topological embedding. -/
theorem isEmbedding_coe :
    IsEmbedding (DFunLike.coe : HalfDensity V m → (Fin m → V) → ℝ) :=
  DFunLike.coe_injective.isEmbedding_induced

instance : T2Space (HalfDensity V m) := isEmbedding_coe.t2Space

instance : IsTopologicalAddGroup (HalfDensity V m) :=
  isTopologicalAddGroup_induced
    (⟨⟨DFunLike.coe, rfl⟩, fun _ _ ↦ rfl⟩ : HalfDensity V m →+ ((Fin m → V) → ℝ))

instance : ContinuousSMul ℝ (HalfDensity V m) :=
  ContinuousSMul.induced
    ({ toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      HalfDensity V m →ₗ[ℝ] ((Fin m → V) → ℝ))

/-- Evaluation on a tuple is continuous. -/
@[fun_prop]
theorem continuous_eval (v : Fin m → V) : Continuous (fun μ : HalfDensity V m ↦ μ v) :=
  (continuous_apply v).comp isEmbedding_coe.continuous

end TauCeti.HalfDensity

namespace Module.Basis

open TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}

/-- Constructing a half-density with coefficient `c` in a fixed basis is continuous in `c`. -/
@[fun_prop]
theorem continuous_halfDensity (b : Module.Basis (Fin m) ℝ V) : Continuous (halfDensity b) := by
  apply continuous_induced_rng.2
  apply continuous_pi
  intro v
  simp only [Function.comp_def, halfDensity_apply]
  fun_prop

/-- Evaluation on any basis is a topological linear coordinate on the half-density line. -/
noncomputable def halfDensityContinuousLinearEquiv (b : Module.Basis (Fin m) ℝ V) :
    HalfDensity V m ≃L[ℝ] ℝ where
  toLinearEquiv := halfDensityEquiv b
  continuous_toFun := by
    convert HalfDensity.continuous_eval b using 1
    exact funext (halfDensityEquiv_apply b)
  continuous_invFun := by
    convert continuous_halfDensity b using 1
    exact funext (halfDensityEquiv_symm_apply b)

@[simp]
theorem halfDensityContinuousLinearEquiv_apply (b : Module.Basis (Fin m) ℝ V)
    (μ : HalfDensity V m) : halfDensityContinuousLinearEquiv b μ = μ b :=
  halfDensityEquiv_apply b μ

@[simp]
theorem halfDensityContinuousLinearEquiv_symm_apply (b : Module.Basis (Fin m) ℝ V) (c : ℝ) :
    (halfDensityContinuousLinearEquiv b).symm c = halfDensity b c :=
  halfDensityEquiv_symm_apply b c

end Module.Basis
