/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.WeightSlice

/-!
# An equivariant linear retraction

Start with any retraction onto the invariant subspace. Keep only
the diagonal blocks for the weights of the split action. This gives
a retraction that commutes with the action.
-/

public section

namespace LinearMap.DiagonalAction

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {F : Module.End ℝ V} {D : Submodule ℝ V} (C : DiagonalAction F ι)

/-- Keep only the diagonal blocks relative to the weight decomposition. -/
noncomputable def diagonalBlocks (A : Module.End ℝ V) : Module.End ℝ V :=
  C.e.symm.toLinearEquiv.toLinearMap.comp (LinearMap.pi fun i ↦
    (LinearMap.proj i).comp (C.e.toLinearEquiv.toLinearMap.comp
      (A.comp (C.weightSlice (C.scale i)))))

theorem diagonalBlocks_apply (A : Module.End ℝ V) (x : V) (i : ι) :
    C.e (C.diagonalBlocks A x) i = C.e (A (C.weightSlice (C.scale i) x)) i := by
  simp [diagonalBlocks]

theorem diagonalBlocks_commute (A : Module.End ℝ V) (x : V) :
    C.diagonalBlocks A (F x) = F (C.diagonalBlocks A x) := by
  apply C.e.injective
  ext i
  rw [C.diagonalBlocks_apply, C.weightSlice_map, C.diagonal, C.diagonalBlocks_apply,
    map_smul, map_smul, Pi.smul_apply, smul_eq_mul]

theorem diagonalBlocks_mem (hd : ∀ x ∈ D, F x ∈ D) {A : Module.End ℝ V}
    (ha : ∀ x, A x ∈ D) (x : V) : C.diagonalBlocks A x ∈ D := by
  suffices (⊤ : Submodule ℝ V) ≤ D.comap (C.diagonalBlocks A) from this (Submodule.mem_top)
  apply C.le_of_weight_vectors (fun _ _ ↦ Submodule.mem_top)
  intro r y _ hy
  have he : C.diagonalBlocks A y = C.weightSlice r (A y) := by
    apply C.e.injective
    ext i
    rw [C.diagonalBlocks_apply, C.weightSlice_eq_of_weight hy, C.weightSlice_apply]
    split <;> simp
  rw [Submodule.mem_comap, he]
  exact C.weightSlice_mem hd r (ha y)

include C in
/-- Every invariant subspace of a split action admits an equivariant retraction. -/
theorem exists_equivariant_retraction (hd : ∀ x ∈ D, F x ∈ D) :
    ∃ π : V →ₗ[ℝ] D, π.comp D.subtype = LinearMap.id ∧
      ∀ x, (π (F x) : V) = F (π x) := by
  obtain ⟨q, hq⟩ := D.subtype.exists_leftInverse_of_injective D.ker_subtype
  let A := D.subtype.comp q
  have ha (x : V) : A x ∈ D := (q x).property
  have hid (x : V) (hx : x ∈ D) : A x = x :=
    congrArg Subtype.val (LinearMap.congr_fun hq (⟨x, hx⟩ : D))
  refine ⟨(C.diagonalBlocks A).codRestrict D (C.diagonalBlocks_mem hd ha), ?_,
    C.diagonalBlocks_commute A⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change C.diagonalBlocks A x.val = x.val
  apply C.e.injective
  ext i
  rw [C.diagonalBlocks_apply, hid _ (C.weightSlice_mem hd _ x.property), C.weightSlice_apply,
    ite_eq_left rfl]

end LinearMap.DiagonalAction
