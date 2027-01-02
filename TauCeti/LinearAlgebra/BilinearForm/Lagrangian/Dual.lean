/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Restrict
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Dual.Annihilator

/-!
# Lagrangians and duality

For a perfect bilinear form `B`, a Lagrangian `L` and any complement `P` of it are dual to each
other through `B`: restricting `B` identifies `P` with the dual of `L`, and `L` with the dual of
`P`. Neither symmetry nor reflexivity of `B` is needed.

## Main results

* `LinearMap.BilinForm.IsLagrangian.isPerfectCompl_complement` and
  `LinearMap.BilinForm.IsLagrangian.isPerfectCompl_self`: `P` and `L` are perfectly complementary
  for `B`, in both orders.
* `LinearMap.BilinForm.IsLagrangian.bijective_compl₁₂_complement`: `P ≃ Dual L`.
* `LinearMap.BilinForm.IsLagrangian.bijective_compl₁₂_self`: `L ≃ Dual P`.
-/

public section

namespace LinearMap.BilinForm

open Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  [B.IsPerfPair] {L P : Submodule R M}

/-- The vectors pairing to zero with a Lagrangian from the left form the Lagrangian. -/
private theorem IsLagrangian.forall_apply_eq_zero_iff (hL : B.IsLagrangian L) (h : IsCompl L P)
    {m : M} : (∀ l ∈ L, B m l = 0) ↔ m ∈ L := by
  have : IsReflexive R M := .of_isPerfPair B
  refine ⟨fun hm ↦ (Submodule.dualAnnihilator_dualCoannihilator_eq_of_isCompl
    (bijective_dual_eval R M).injective h).le
    ((Submodule.mem_dualCoannihilator m).2 fun f hf ↦ ?_), fun hm l hl ↦ hL.apply_eq_zero hm hl⟩
  have hy : (LinearMap.flip B).toPerfPair.symm f ∈ L := hL.mem_iff.2 fun l hl ↦ by
    rw [apply_toPerfPair_flip]
    exact (Submodule.mem_dualAnnihilator _).1 hf l hl
  rw [← apply_toPerfPair_flip (p := B) f m]
  exact hm _ hy

/-- The left orthogonal of a Lagrangian, as the preimage of its dual annihilator. -/
private theorem IsLagrangian.map_dualAnnihilator_toPerfPair_symm (hL : B.IsLagrangian L)
    (h : IsCompl L P) :
    L.dualAnnihilator.map (B.toPerfPair.symm : Dual R M →ₗ[R] M) = L := by
  ext m
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator,
    ← hL.forall_apply_eq_zero_iff h]
  simp only [toLinearMap_toPerfPair]

/-- A complement `P` of a Lagrangian `L` of a perfect form is perfectly complementary to `L`. -/
theorem IsLagrangian.isPerfectCompl_complement (hL : B.IsLagrangian L) (h : IsCompl L P) :
    B.IsPerfectCompl P L where
  isCompl_left := by
    rw [hL.map_dualAnnihilator_toPerfPair_symm h]
    exact h.symm
  isCompl_right := by
    have hc := Submodule.isCompl_map (LinearMap.flip B).toPerfPair.symm
      (Submodule.isCompl_dualAnnihilator _ _ h)
    rwa [B.map_dualAnnihilator_flip_toPerfPair_symm L, hL.orthogonal_eq] at hc

/-- A Lagrangian `L` of a perfect form is perfectly complementary to any complement `P`. -/
theorem IsLagrangian.isPerfectCompl_self (hL : B.IsLagrangian L) (h : IsCompl L P) :
    B.IsPerfectCompl L P where
  isCompl_left := by
    have hc := Submodule.isCompl_map B.toPerfPair.symm (Submodule.isCompl_dualAnnihilator _ _ h)
    rwa [hL.map_dualAnnihilator_toPerfPair_symm h] at hc
  isCompl_right := by
    rw [B.map_dualAnnihilator_flip_toPerfPair_symm L, hL.orthogonal_eq]
    exact h.symm

/-- A perfect form identifies a complement of a Lagrangian with the dual of the Lagrangian. -/
theorem IsLagrangian.bijective_compl₁₂_complement (hL : B.IsLagrangian L) (h : IsCompl L P) :
    Function.Bijective (B.compl₁₂ P.subtype L.subtype) :=
  (IsPerfPair.restrict B P.subtype L.subtype P.injective_subtype L.injective_subtype (by
    rw [Submodule.range_subtype, Submodule.range_subtype]
    exact hL.isPerfectCompl_complement h)).bijective_left

/-- A perfect form identifies a Lagrangian with the dual of any of its complements. -/
theorem IsLagrangian.bijective_compl₁₂_self (hL : B.IsLagrangian L) (h : IsCompl L P) :
    Function.Bijective (B.compl₁₂ L.subtype P.subtype) :=
  (IsPerfPair.restrict B L.subtype P.subtype L.injective_subtype P.injective_subtype (by
    rw [Submodule.range_subtype, Submodule.range_subtype]
    exact hL.isPerfectCompl_self h)).bijective_left

end LinearMap.BilinForm
