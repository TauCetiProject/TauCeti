/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DiagonalAction

/-!
# Weight spaces on a quotient of an invariant flag

Let a split map act trivially on a lower subspace. Suppose a second map
commutes with it modulo the lower subspace. The inverse image of each
weight space in the quotient is invariant under the second map.
-/

public section

open Module

namespace LinearMap.DiagonalAction

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {A : End ℝ E} (C : DiagonalAction A ι) {S T : Submodule ℝ E} {r : ℝ}

theorem eq_smul_of_coordinates {x : E} (hx : ∀ i, C.scale i ≠ r → C.e x i = 0) :
    A x = r • x := by
  apply C.e.injective
  ext i
  rw [C.diagonal, map_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hi : C.scale i = r
  · rw [hi]
  · rw [hx i hi, mul_zero, mul_zero]

theorem coordinates_of_eq_smul {x : E} (hx : A x = r • x) :
    ∀ i, C.scale i ≠ r → C.e x i = 0 := by
  intro i hi
  have h := C.diagonal x i
  rw [hx, map_smul, Pi.smul_apply, smul_eq_mul] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm hi)

variable (ht : T ≤ S) (hf : ∀ v ∈ T, A v = v) (hr : r ≠ 1)

include ht hf hr

theorem fixed_le_other_weights : T ≤ C.part S (· ≠ r) := by
  intro x hx
  refine ⟨ht hx, fun i hi ↦ ?_⟩
  exact C.coordinates_of_eq_smul ((hf x hx).trans (one_smul ℝ x).symm) i
    ((not_not.mp hi).trans_ne hr)

theorem fixed_disjoint_weight : Disjoint T (C.part S (· = r)) :=
  Disjoint.mono_left (C.fixed_le_other_weights ht hf hr)
    (C.part_disjoint _ fun _ h ↦ h)

theorem inf_other_weights :
    (T ⊔ C.part S (· = r)) ⊓ C.part S (· ≠ r) = T := by
  have he := C.fixed_le_other_weights ht hf hr
  rw [sup_inf_assoc_of_le _ he,
    (C.part_disjoint S (p := (· = r)) (q := (· ≠ r)) fun _ hp hq ↦ hq hp).eq_bot,
    sup_bot_eq]

variable {u : End ℝ E} (hu : ∀ v ∈ S, u v ∈ S) (hut : ∀ v ∈ T, u v ∈ T)
  (hcomm : ∀ v ∈ S, A (u v) - u (A v) ∈ T)

include hu hut hcomm in
theorem preserves_lifted_weight :
    ∀ v ∈ T ⊔ C.part S (· = r), u v ∈ T ⊔ C.part S (· = r) := by
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (hut _ hx))
  have h := hcomm y hy.1
  rw [C.eq_smul_of_coordinates hy.2, map_smul] at h
  let z := (1 - r)⁻¹ • (A (u y) - r • u y)
  have hz : z ∈ T := T.smul_mem _ h
  refine Submodule.mem_sup.mpr ⟨z, hz, u y - z, ⟨S.sub_mem (hu _ hy.1) (ht hz), ?_⟩,
    add_sub_cancel _ _⟩
  apply C.coordinates_of_eq_smul
  have he : (1 - r) • z = A (u y) - r • u y :=
    smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm hr)) _
  rw [sub_smul, one_smul] at he
  rw [map_sub, hf z hz, smul_sub]
  exact sub_eq_sub_iff_sub_eq_sub.mpr he.symm

include hu hcomm in
theorem preserves_other_weights (hs : ∀ v ∈ S, A v ∈ S) :
    ∀ v ∈ C.part S (· ≠ r), u v ∈ C.part S (· ≠ r) := by
  suffices C.part S (· ≠ r) ≤ (C.part S (· ≠ r)).comap u from fun _ hv ↦ this hv
  apply C.le_of_weight_vectors (C.part_invariant hs _)
  intro a x hx hxa
  change u x ∈ C.part S (· ≠ r)
  by_cases ha : a = r
  · have he : x = 0 := by
      apply C.e.injective
      rw [map_zero]
      ext i
      by_cases hi : C.scale i = r
      · exact hx.2 i (not_not.mpr hi)
      · exact hxa i (ha ▸ hi)
    rw [he, map_zero]
    exact Submodule.zero_mem _
  refine ⟨hu x hx.1, fun i hi ↦ ?_⟩
  have h := (C.fixed_le_other_weights ht hf hr (hcomm x hx.1)).2 i hi
  rw [map_sub, Pi.sub_apply, C.diagonal, C.eq_smul_of_coordinates hxa, map_smul, map_smul,
    Pi.smul_apply, smul_eq_mul, not_not.mp hi, sub_eq_zero] at h
  exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm ha)

/-- A determinant of one on a lifted nonunit weight forces its absence. -/
theorem lifted_weight_eq_bot [FiniteDimensional ℝ E]
    (hs : ∀ v ∈ S, A v ∈ S) (hrp : 0 < r)
    (hd : ∀ v ∈ T ⊔ C.part S (· = r), A v ∈ T ⊔ C.part S (· = r))
    (he : LinearMap.det (A.restrict hd) = 1) :
    C.part S (· = r) = ⊥ := by
  have hat : ∀ v ∈ T, A v ∈ T := fun v hv ↦ (hf v hv).symm ▸ hv
  have ht' : A.restrict hat = 1 := LinearMap.ext fun v ↦ Subtype.ext (hf _ v.property)
  have hb := C.part_invariant hs (· = r)
  have hb' : A.restrict hb = r • (1 : End ℝ (C.part S (· = r))) :=
    LinearMap.ext fun v ↦ Subtype.ext (C.eq_smul_of_coordinates v.property.2)
  rw [det_restrict_eq_mul hat hb hd (C.fixed_disjoint_weight ht hf hr) rfl, ht', hb',
    LinearMap.det_smul, map_one, map_one, one_mul, mul_one] at he
  by_contra hne
  have : Nontrivial (C.part S (· = r)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  exact hr ((pow_eq_one_iff_of_nonneg hrp.le finrank_pos.ne').mp he)

end LinearMap.DiagonalAction
