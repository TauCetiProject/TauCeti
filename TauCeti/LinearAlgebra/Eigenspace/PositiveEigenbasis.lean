/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.Algebra.Unipotent
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# Iterates in a positive eigenbasis

Each coordinate of an iterate scales by the corresponding power of the eigenvalue.
Convergence to zero is equivalent to vanishing of the coordinates with eigenvalue at
least one. For inverse iterates the threshold inequality reverses.
-/

public section

namespace Module.End

/-- Positive real diagonal coordinates for iteration of a linear map.
The same basis gives the contracting and expanding coordinates for the inverse. -/
structure PositiveEigenbasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (F : Module.End ℝ V) (ι : Type*) where
  /-- The coordinate basis. -/
  b : Module.Basis ι ℝ V
  /-- The scale of each coordinate. -/
  eigenvalue : ι → ℝ
  /-- The scale is positive. -/
  eigenvalue_pos : ∀ i, 0 < eigenvalue i
  /-- The action scales each basis vector. -/
  apply_basis : ∀ i, F (b i) = eigenvalue i • b i

end Module.End

open Module.End (PositiveEigenbasis)
open Filter
open scoped Topology

namespace Module.End.PositiveEigenbasis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
  {F : Module.End ℝ V}
  (C : PositiveEigenbasis F ι)

section

variable [Finite ι]

theorem iterate (x : V) (i : ι) (n : ℕ) :
    C.b.equivFun (F^[n] x) i = C.eigenvalue i ^ n * C.b.equivFun x i := by
  have h : Function.Semiconj (fun y ↦ C.b.equivFun y i) F (C.eigenvalue i * ·) := by
    intro y
    simp only [Module.Basis.equivFun_apply]
    exact C.b.repr_apply_eq_mul_of_apply_eq_smul C.b C.apply_basis y i
  exact (h.iterate_right n x).trans (mul_left_iterate_apply _ _)

section

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- The contracting vectors lie in the sum of the weight spaces of scales below one. -/
theorem tendsto_iff (x : V) :
    Tendsto (fun n ↦ F^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬C.eigenvalue i < 1 → C.b.equivFun x i = 0 := by
  rw [C.b.equivFunL.toHomeomorph.isEmbedding.tendsto_nhds_iff]
  simp only [ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_def]
  rw [map_zero, tendsto_pi_nhds]
  simp only [Pi.zero_apply, Module.Basis.equivFunL_apply, ← Module.Basis.equivFun_apply,
    C.iterate,
    TauCeti.tendsto_pow_mul_nhds_zero_iff,
    abs_of_pos (C.eigenvalue_pos _), not_lt]

end

/-- The inverse action has reciprocal scales. -/
noncomputable def reversed {F' : Module.End ℝ V} (hi : F * F' = 1) :
    PositiveEigenbasis F' ι where
  b := C.b
  eigenvalue i := (C.eigenvalue i)⁻¹
  eigenvalue_pos i := inv_pos.mpr (C.eigenvalue_pos i)
  apply_basis i := by
    have := Module.Finite.of_basis C.b
    have he := DFunLike.congr_fun (mul_eq_one_comm.mp hi) (C.b i)
    rw [mul_apply_eq_comp, one_apply_eq_self, C.apply_basis, map_smul] at he
    exact (eq_inv_smul_iff₀ (C.eigenvalue_pos i).ne').mpr he

@[simp] theorem reversed_b {F' : Module.End ℝ V} (hi : F * F' = 1) :
    (C.reversed hi).b = C.b := (rfl)

theorem reversed_equivFun {F' : Module.End ℝ V} (hi : F * F' = 1) :
    (C.reversed hi).b.equivFun = C.b.equivFun := (rfl)

@[simp] theorem reversed_eigenvalue {F' : Module.End ℝ V} (hi : F * F' = 1) (i : ι) :
    (C.reversed hi).eigenvalue i = (C.eigenvalue i)⁻¹ := (rfl)

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

/-- Inverse iterates tend to zero exactly when each coordinate with forward
eigenvalue at most one vanishes. -/
theorem tendsto_inv_iff {F' : Module.End ℝ V} (hi : F * F' = 1) (x : V) :
    Tendsto (fun n ↦ F'^[n] x) atTop (𝓝 0) ↔
      ∀ i, ¬1 < C.eigenvalue i → C.b.equivFun x i = 0 := by
  simpa only [reversed_equivFun, reversed_eigenvalue, inv_lt_one₀ (C.eigenvalue_pos _)] using
    (C.reversed hi).tendsto_iff x

end

variable {E G : Type*} [Ring E] [Algebra ℝ E] [Group G] {ρ : G →* Eˣ} {s : G}
  (A : PositiveEigenbasis (Units.conjLinear ℝ (ρ s)) ι) [Finite ι]

/-- Conjugation by the inverse element has reciprocal scales. -/
noncomputable def inverse :
    PositiveEigenbasis (Units.conjLinear ℝ (ρ s⁻¹)) ι :=
  A.reversed (by rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])

@[simp] theorem inverse_b : A.inverse.b = A.b := (rfl)

theorem inverse_equivFun : A.inverse.b.equivFun = A.b.equivFun := (rfl)

@[simp] theorem inverse_eigenvalue (i : ι) : A.inverse.eigenvalue i = (A.eigenvalue i)⁻¹ := (rfl)

end Module.End.PositiveEigenbasis
