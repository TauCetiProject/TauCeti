/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis.Basic
import TauCeti.LinearAlgebra.FixedSubmodule
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Weight spaces above a fixed subspace

Let the diagonal action fix a lower subspace `T` of `S` pointwise.
For a weight `r ≠ 1`, the part of `S` with the other weights contains `T`.
Its intersection with `T ⊔ A.eigenPart S (· = r)` is exactly `T`. A map preserving
the flag that commutes with the action modulo `T` preserves the two subspaces
in this intersection.

## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups
  over local fields on homogeneous spaces*, Invent. Math. 116 (1994), §10, pp. 386–387.
-/

public section

open Module

namespace Module.End

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {A : End K E} {S T : Submodule K E} {r : K}

variable (ht : T ≤ S) (hf : ∀ v ∈ T, A v = v) (hr : r ≠ 1)

include ht hf hr

/-- A fixed subspace lies in the part away from a weight different from one. -/
theorem le_eigenPart_of_forall_apply_eq : T ≤ A.eigenPart S (· ≠ r) := by
  intro x hx
  exact mem_eigenPart_of_mem_eigenspace (ht hx)
    (le_eigenspace_one_iff.mpr hf hx) hr.symm

omit ht in
/-- A fixed subspace is disjoint from the part of weight `r ≠ 1`. -/
theorem disjoint_inf_eigenspace_of_forall_apply_eq : Disjoint T (S ⊓ A.eigenspace r) :=
  (A.eigenspaces_iSupIndep.pairwiseDisjoint hr.symm).mono
    (le_eigenspace_one_iff.mpr hf) inf_le_right

/-- The sum and the part with the other weights intersect in the fixed subspace. -/
theorem sup_eigenPart_inf_eigenPart_eq :
    (T ⊔ A.eigenPart S (· = r)) ⊓ A.eigenPart S (· ≠ r) = T := by
  have he := le_eigenPart_of_forall_apply_eq ht hf hr
  rw [sup_inf_assoc_of_le _ he,
    (A.disjoint_eigenPart S (p := (· = r)) (q := (· ≠ r)) fun _ hp hq ↦ hq hp).eq_bot,
    sup_bot_eq]

variable {u : End K E} (hu : ∀ v ∈ S, u v ∈ S) (hut : ∀ v ∈ T, u v ∈ T)
  (hcomm : ∀ v ∈ S, A (u v) - u (A v) ∈ T)

include hu hut hcomm in
/-- A map that commutes modulo `T` and preserves the flag preserves the sum. -/
theorem apply_mem_sup_eigenPart :
    ∀ v ∈ T ⊔ A.eigenPart S (· = r), u v ∈ T ⊔ A.eigenPart S (· = r) := by
  intro v hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add]
  apply Submodule.add_mem _ (Submodule.mem_sup_left (hut _ hx))
  rw [eigenPart_eq_inf_eigenspace, Submodule.mem_inf] at hy
  have h := hcomm y hy.1
  rw [mem_eigenspace_iff.mp hy.2, map_smul] at h
  let z := (1 - r)⁻¹ • (A (u y) - r • u y)
  have hz : z ∈ T := T.smul_mem _ h
  rw [eigenPart_eq_inf_eigenspace]
  refine Submodule.mem_sup.mpr ⟨z, hz, u y - z,
    ⟨S.sub_mem (hu _ hy.1) (ht hz), mem_eigenspace_iff.mpr ?_⟩, add_sub_cancel _ _⟩
  have he : (1 - r) • z = A (u y) - r • u y :=
    smul_inv_smul₀ (sub_ne_zero.mpr (Ne.symm hr)) _
  rw [map_sub, hf z hz]
  linear_combination (norm := module) -he

include hu hcomm in
/-- Commutation modulo the fixed subspace preserves the other weight spaces together. -/
theorem apply_mem_eigenPart_of_commute_mod [FiniteDimensional K E]
    (h : (⨆ a : K, A.eigenspace a) = ⊤)
    (hs : ∀ v ∈ S, A v ∈ S) :
    ∀ v ∈ A.eigenPart S (· ≠ r), u v ∈ A.eigenPart S (· ≠ r) := by
  let W := A.eigenPart S (· ≠ r)
  have hw := eigenPart_mem_invtSubmodule hs (· ≠ r)
  suffices W ≤ W.comap u from fun _ hv ↦ this hv
  apply le_of_eigenvectors h hw
  intro a x hx he
  rw [Submodule.mem_comap]
  by_cases ha : a = r
  · rw [eq_zero_of_mem_eigenPart_of_mem_eigenspace hx he (not_not.mpr ha), map_zero]
    exact W.zero_mem
  have hxs := A.eigenPart_le S _ hx
  have hu' := hu x hxs
  have hc : A (u x) - a • u x ∈ W := by
    have hc := le_eigenPart_of_forall_apply_eq ht hf hr (hcomm x hxs)
    rwa [mem_eigenspace_iff.mp he, map_smul] at hc
  have hd := eigenPart_sup_eigenPart_eq h hs (p := (· = r)) (q := (· ≠ r)) (fun b ↦ eq_or_ne b r)
  rw [eigenPart_eq_inf_eigenspace] at hd
  obtain ⟨y, hy, z, hz, hu''⟩ := Submodule.mem_sup.mp (hd.ge hu')
  have hy' : (r - a) • y ∈ W := by
    have heq : (r - a) • y = (A (u x) - a • u x) - (A z - a • z) := by
      rw [← hu'', map_add, mem_eigenspace_iff.mp hy.2]
      module
    rw [heq]
    exact W.sub_mem hc (W.sub_mem (hw hz) (W.smul_mem a hz))
  rw [← hu'']
  exact W.add_mem ((W.smul_mem_iff (sub_ne_zero.mpr (Ne.symm ha))).mp hy') hz

end Module.End
