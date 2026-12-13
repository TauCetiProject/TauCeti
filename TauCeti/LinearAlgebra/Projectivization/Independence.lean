/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Independence

/-!
# Independence of projective points under injective linear maps

A family of points `[v i]` of a projective space is independent exactly when the vectors `v i`
are linearly independent, whatever representatives are chosen
(`Projectivization.independent_mk_iff`). Consequently an injective linear map `f` preserves
and reflects independence of families of points (`Projectivization.independent_map_iff`): the
image family `[f (v i)]` is independent exactly when `[v i]` is. For instance, the general linear
group of a vector space preserves independence of points of its projective space.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {ι K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A family of points `[v i]` is independent exactly when the vectors `v i` are linearly
independent. -/
theorem independent_mk_iff {v : ι → V} (hv : ∀ i, v i ≠ 0) :
    Independent (fun i ↦ mk K (v i) (hv i)) ↔ LinearIndependent K v := by
  refine ⟨fun h ↦ ?_, Independent.mk v hv⟩
  rw [independent_iff] at h
  choose a ha using fun i ↦ exists_smul_eq_mk_rep K (v i) (hv i)
  have h' : LinearIndependent K (a • v) := by
    convert h using 1
    funext i
    exact ha i
  simpa using h'.units_smul a⁻¹

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- An injective linear map preserves and reflects independence of families of points of
projective spaces. -/
@[simp]
theorem independent_map_iff {f : V →ₗ[K] W} (hf : Function.Injective f) {x : ι → ℙ K V} :
    Independent (fun i ↦ (x i).map f hf) ↔ Independent x := by
  have hx : x = fun i ↦ mk K (x i).rep (x i).rep_ne_zero := funext fun i ↦ (mk_rep (x i)).symm
  have hfx : ∀ i, f (x i).rep ≠ 0 := fun i ↦ (map_ne_zero_iff f hf).2 (x i).rep_ne_zero
  rw [hx]
  simp only [map_mk]
  rw [independent_mk_iff hfx, independent_mk_iff fun i ↦ (x i).rep_ne_zero]
  exact f.linearIndependent_iff_of_injOn hf.injOn

end Projectivization
