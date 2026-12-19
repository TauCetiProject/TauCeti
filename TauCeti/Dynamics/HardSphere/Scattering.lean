/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Reflection

/-!
# Equal-mass hard-sphere scattering

The scattering map exchanges the normal components of two velocities and keeps
their tangential components. The normal points along the line of centers.

See Gallagher, Saint-Raymond and Texier, *From Newton to Boltzmann*, §§2.2 and 4.1.
-/

public section

open Function
open scoped InnerProductSpace

namespace TauCeti.HardSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The change of two velocities in an equal-mass collision with normal `ν`.
For a unit normal this is the elastic scattering map. -/
noncomputable def scatter (ν : E) : E × E →ₗ[ℝ] E × E :=
  Module.preReflection (ν, -ν) ((innerSL ℝ ν).toLinearMap.comp
    (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E))

/-- The post-collisional velocities, given by the normal impulse. -/
theorem scatter_apply (ν v w : E) :
    scatter ν (v, w) =
      (v - ⟪v - w, ν⟫_ℝ • ν, w + ⟪v - w, ν⟫_ℝ • ν) := by
  simp [scatter, Module.preReflection_apply, smul_neg, sub_neg_eq_add, real_inner_comm ν]

/-- Scattering depends continuously on the normal and the velocities jointly. -/
theorem continuous_scatter_uncurry : Continuous fun q : E × (E × E) ↦ scatter q.1 q.2 := by
  have h : (fun q : E × (E × E) ↦ scatter q.1 q.2) = fun q ↦
      (q.2.1 - ⟪q.2.1 - q.2.2, q.1⟫_ℝ • q.1, q.2.2 + ⟪q.2.1 - q.2.2, q.1⟫_ℝ • q.1) := by
    funext ⟨ν, v, w⟩
    exact scatter_apply ν v w
  rw [h]
  fun_prop

/-- Scattering along a continuously varying normal of continuously varying velocities is
continuous. -/
@[fun_prop]
theorem _root_.Continuous.scatter {α : Type*} [TopologicalSpace α] {f : α → E}
    {g : α → E × E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ scatter (f x) (g x) :=
  continuous_scatter_uncurry.comp (hf.prodMk hg)

/-- Reversing the line of centers gives the same scattering map. -/
@[simp]
theorem scatter_neg (ν : E) : scatter (-ν) = scatter ν := by
  apply LinearMap.ext
  rintro ⟨v, w⟩
  simp [scatter_apply, inner_neg_right]

/-- Scattering conserves the total momentum. -/
theorem scatter_add (ν : E) (p : E × E) :
    (scatter ν p).1 + (scatter ν p).2 = p.1 + p.2 := by
  obtain ⟨v, w⟩ := p
  rw [scatter_apply]
  dsimp only
  abel

/-- At grazing incidence both velocities are fixed. -/
theorem scatter_eq_self_of_inner_sub_eq_zero (ν : E) (p : E × E)
    (h : ⟪p.1 - p.2, ν⟫_ℝ = 0) : scatter ν p = p := by
  obtain ⟨v, w⟩ := p
  simp [scatter_apply, h]

/-- With zero normal no impulse is exchanged, so both velocities are fixed. -/
@[simp]
theorem scatter_zero : scatter (0 : E) = LinearMap.id :=
  LinearMap.ext fun p ↦ scatter_eq_self_of_inner_sub_eq_zero 0 p (inner_zero_right _)

/-- A pair of equal velocities is fixed. -/
@[simp]
theorem scatter_diag (ν v : E) : scatter ν (v, v) = (v, v) :=
  scatter_eq_self_of_inner_sub_eq_zero ν _ (by simp)

/-- A boost by a common velocity commutes with scattering. -/
theorem scatter_add_diag (ν : E) (p : E × E) (c : E) :
    scatter ν (p + (c, c)) = scatter ν p + (c, c) := by
  rw [map_add, scatter_diag]

/-- Exchanging the two particle labels commutes with scattering. -/
theorem scatter_swap (ν : E) (p : E × E) :
    scatter ν p.swap = (scatter ν p).swap := by
  obtain ⟨v, w⟩ := p
  simp only [Prod.swap_prod_mk, scatter_apply]
  have hdiff : w - v = -(v - w) := (neg_sub v w).symm
  rw [hdiff, inner_neg_left, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]

/-- A linear isometry of the ambient space intertwines the scattering maps. -/
theorem scatter_linearIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →ₗᵢ[ℝ] F) (ν : E) (p : E × E) :
    scatter (A ν) (A p.1, A p.2) =
      (A (scatter ν p).1, A (scatter ν p).2) := by
  obtain ⟨v, w⟩ := p
  have h : ⟪A v - A w, A ν⟫_ℝ = ⟪v - w, ν⟫_ℝ := by
    rw [← map_sub, A.inner_map_map]
  rw [scatter_apply, scatter_apply, h]
  simp only [map_sub, map_add, map_smul]

/-- For a unit normal the normal components of the two velocities are exchanged. -/
theorem scatter_inner (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    ⟪(scatter ν p).1, ν⟫_ℝ = ⟪p.2, ν⟫_ℝ ∧
      ⟪(scatter ν p).2, ν⟫_ℝ = ⟪p.1, ν⟫_ℝ := by
  obtain ⟨v, w⟩ := p
  have hνν : ⟪ν, ν⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  simp only [scatter_apply, inner_sub_left, inner_add_left, real_inner_smul_left, hνν, mul_one]
  constructor <;> ring

/-- Scattering reverses the normal relative velocity, interchanging incoming and outgoing pairs. -/
theorem scatter_inner_sub (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    ⟪(scatter ν p).1 - (scatter ν p).2, ν⟫_ℝ = -⟪p.1 - p.2, ν⟫_ℝ := by
  rw [inner_sub_left, (scatter_inner ν hν p).1, (scatter_inner ν hν p).2,
    inner_sub_left, neg_sub]

/-- For a unit normal scattering twice recovers the original velocities. -/
theorem scatter_involutive (ν : E) (hν : ‖ν‖ = 1) : Involutive (scatter ν) := by
  unfold scatter
  apply Module.involutive_preReflection
  simp [inner_add_right, hν]
  norm_num

/-- Twice applying scattering with a unit normal gives the original pair. -/
@[simp]
theorem scatter_scatter (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    scatter ν (scatter ν p) = p := scatter_involutive ν hν p

/-- The tangential components of both velocities are unchanged by a collision. -/
theorem scatter_tangential (ν : E) (hν : ‖ν‖ = 1) (p : E × E) :
    (scatter ν p).1 - ⟪(scatter ν p).1, ν⟫_ℝ • ν = p.1 - ⟪p.1, ν⟫_ℝ • ν ∧
      (scatter ν p).2 - ⟪(scatter ν p).2, ν⟫_ℝ • ν = p.2 - ⟪p.2, ν⟫_ℝ • ν := by
  rw [(scatter_inner ν hν p).1, (scatter_inner ν hν p).2]
  obtain ⟨v, w⟩ := p
  simp only [scatter_apply, inner_sub_left, sub_smul]
  constructor <;> abel

end TauCeti.HardSphere
