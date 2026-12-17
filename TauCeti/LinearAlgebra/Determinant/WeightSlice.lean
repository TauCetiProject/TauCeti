/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DiagonalAction

/-!
# Projection to a single weight

Keeping only the coordinates of a fixed weight preserves every
invariant subspace of a split linear action.
-/

public section

namespace LinearMap.DiagonalAction

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V} (C : DiagonalAction F ι)

/-- The coordinate projection to a single weight. -/
noncomputable def weightSlice (r : ℝ) : Module.End ℝ V :=
  C.e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.pi fun i ↦
    if C.scale i = r then (LinearMap.proj i).comp C.e.toLinearEquiv.toLinearMap
    else 0)

theorem weightSlice_apply (r : ℝ) (x : V) (i : ι) :
    C.e (C.weightSlice r x) i = if C.scale i = r then C.e x i else 0 := by
  simp [weightSlice]
  split <;> simp

theorem weightSlice_map (r : ℝ) (x : V) :
    C.weightSlice r (F x) = r • C.weightSlice r x := by
  apply C.e.injective
  ext i
  simp only [weightSlice_apply, map_smul, Pi.smul_apply, smul_eq_mul, C.diagonal]
  split <;> simp_all

theorem weightSlice_eq_of_weight {x : V} {r : ℝ}
    (hx : ∀ i, C.scale i ≠ r → C.e x i = 0) (q : ℝ) :
    C.weightSlice q x = if q = r then x else 0 := by
  apply C.e.injective
  ext i
  by_cases h : q = r
  · subst q
    by_cases h' : C.scale i = r <;> simp [weightSlice_apply, h', hx]
  · by_cases h' : C.scale i = r <;> simp [weightSlice_apply, h', h, Ne.symm h, hx]

theorem weightSlice_mem (hd : ∀ x ∈ D, F x ∈ D) (q : ℝ) {x : V} (hx : x ∈ D) :
    C.weightSlice q x ∈ D := by
  suffices D ≤ D.comap (C.weightSlice q) from this hx
  apply C.le_of_weight_vectors hd
  intro r y hy hz
  rw [Submodule.mem_comap, C.weightSlice_eq_of_weight hz]
  split
  · exact hy
  · exact D.zero_mem

end LinearMap.DiagonalAction
