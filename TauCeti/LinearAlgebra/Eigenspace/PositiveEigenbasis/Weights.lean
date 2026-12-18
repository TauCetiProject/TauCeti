/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis.Basic

/-!
# Weight spaces above a fixed subspace

Let the diagonal action fix a lower subspace `T` of `S` pointwise.
For a weight `r ≠ 1`, the part of `S` with the other weights contains `T`.
Its intersection with `T ⊔ C.part S (· = r)` is exactly `T`. A map preserving
the flag that commutes with the action modulo `T` preserves the two subspaces
in this intersection.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Module

namespace LinearMap.PositiveEigenbasis

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {A : End ℝ E} (C : PositiveEigenbasis A ι) {S T : Submodule ℝ E} {r : ℝ}

variable (ht : T ≤ S) (hf : ∀ v ∈ T, A v = v) (hr : r ≠ 1)

include ht hf hr

/-- A fixed subspace lies in the part away from a weight different from one. -/
theorem le_part_ne : T ≤ C.part S (· ≠ r) := by
  intro x hx
  rw [C.mem_part]
  refine ⟨ht hx, fun i hi ↦ ?_⟩
  exact C.coord_eq_zero_of_apply_eq_smul ((hf x hx).trans (one_smul ℝ x).symm) i
    ((not_not.mp hi).trans_ne hr)

/-- A fixed subspace is disjoint from the part of weight `r ≠ 1`. -/
theorem disjoint_part_eq : Disjoint T (C.part S (· = r)) :=
  Disjoint.mono_left (C.le_part_ne ht hf hr)
    (C.disjoint_part _ fun _ h ↦ h)

/-- The sum and the part with the other weights intersect in the fixed subspace. -/
theorem sup_part_inf_part_eq :
    (T ⊔ C.part S (· = r)) ⊓ C.part S (· ≠ r) = T := by
  have he := C.le_part_ne ht hf hr
  rw [sup_inf_assoc_of_le _ he,
    (C.disjoint_part S (p := (· = r)) (q := (· ≠ r)) fun _ hp hq ↦ hq hp).eq_bot,
    sup_bot_eq]

variable {u : End ℝ E} (hu : ∀ v ∈ S, u v ∈ S) (hut : ∀ v ∈ T, u v ∈ T)
  (hcomm : ∀ v ∈ S, A (u v) - u (A v) ∈ T)

include hu hut hcomm in
/-- A map that commutes modulo `T` and preserves the flag preserves the sum. -/
theorem apply_mem_sup_part :
    ∀ v ∈ T ⊔ C.part S (· = r), u v ∈ T ⊔ C.part S (· = r) := by
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (hut _ hx))
  rw [C.mem_part] at hy
  have h := hcomm y hy.1
  rw [C.apply_eq_smul_of_coord_eq_zero hy.2, map_smul] at h
  let z := (1 - r)⁻¹ • (A (u y) - r • u y)
  have hz : z ∈ T := T.smul_mem _ h
  refine Submodule.mem_sup.mpr ⟨z, hz, u y - z,
    C.mem_part.mpr ⟨S.sub_mem (hu _ hy.1) (ht hz), ?_⟩,
    add_sub_cancel _ _⟩
  apply C.coord_eq_zero_of_apply_eq_smul
  have he : (1 - r) • z = A (u y) - r • u y :=
    smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm hr)) _
  rw [sub_smul, one_smul] at he
  rw [map_sub, hf z hz, smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mpr he.symm

include hu hcomm in
/-- Commutation modulo the fixed subspace preserves the other weight spaces together. -/
theorem apply_mem_part_ne (hs : ∀ v ∈ S, A v ∈ S) :
    ∀ v ∈ C.part S (· ≠ r), u v ∈ C.part S (· ≠ r) := by
  suffices C.part S (· ≠ r) ≤ (C.part S (· ≠ r)).comap u from fun _ hv ↦ this hv
  apply C.le_of_weight_vectors (C.part_invariant hs _)
  intro a x hx hxa
  rw [Submodule.mem_comap]
  have hm := (C.mem_part.mp hx).1
  by_cases ha : a = r
  · subst a
    have he := Submodule.disjoint_def.mp
      (C.disjoint_part S (p := (· ≠ r)) (q := (· = r)) fun _ hn ↦ hn)
      x hx (C.mem_part.mpr ⟨hm, hxa⟩)
    rw [he, map_zero]
    exact Submodule.zero_mem _
  refine C.mem_part.mpr ⟨hu x hm, fun i hi ↦ ?_⟩
  have h := (C.mem_part.mp (C.le_part_ne ht hf hr (hcomm x hm))).2 i hi
  rw [map_sub, Pi.sub_apply, C.diagonal, C.apply_eq_smul_of_coord_eq_zero hxa, map_smul, map_smul,
    Pi.smul_apply, smul_eq_mul, not_not.mp hi, sub_eq_zero] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm ha)

end LinearMap.PositiveEigenbasis
