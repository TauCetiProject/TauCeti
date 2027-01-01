/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Control.Reachable
public import Mathlib.Data.Matrix.Block
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Pi.Sum

/-!
# Controllability of a block matrix from its last coordinates

Let `x` be a square matrix indexed by `ι ⊕ κ`. Feeding inputs directly into the coordinates in `κ`,
that is using the input matrix `fromRows 0 1`, reaches the whole state space of `x` exactly when
feeding the upper right block `x.toBlocks₁₂` into the leading block `x.toBlocks₁₁` does
(`Matrix.isControllable_fromRows_zero_one_iff`). In particular the lower blocks of `x` play no role.

For `κ = Unit` the matrix `x` is its leading block bordered by one row and one column, and the
input is the last standard basis vector (`Matrix.isControllable_single_inr_iff`).
-/

public section

namespace Matrix

variable {R ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [CommRing R]

/-- A block matrix `x` is controllable from the coordinates of its second summand if and only if its
leading block is controllable from its upper right block: the pair `(x, fromRows 0 1)` is
controllable if and only if `(x.toBlocks₁₁, x.toBlocks₁₂)` is. -/
theorem isControllable_fromRows_zero_one_iff (x : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    IsControllable x (fromRows 0 (1 : Matrix κ κ R)) ↔
      IsControllable x.toBlocks₁₁ x.toBlocks₁₂ := by
  simp only [isControllable_iff]
  constructor <;> intro h
  · have hinl (v : ι ⊕ κ → R) : LinearMap.funLeft R R Sum.inl v = v ∘ Sum.inl := by
      ext i
      simp
    -- The vectors whose restriction to `ι` is reachable form an invariant submodule.
    have hle : reachableSubspace x (fromRows 0 (1 : Matrix κ κ R)) ≤
        (reachableSubspace x.toBlocks₁₁ x.toBlocks₁₂).comap (LinearMap.funLeft R R Sum.inl) := by
      refine reachableSubspace_le (fun v => ?_) fun v hv => ?_
      · rw [Submodule.mem_comap, hinl]
        simp [fromRows_mulVec]
      · rw [Submodule.mem_comap, hinl] at hv ⊢
        rw [mulVec_comp_inl]
        exact add_mem (mulVec_mem_reachableSubspace_of_mem hv) (mulVec_mem_reachableSubspace _)
    refine eq_top_iff.2 fun w _ => ?_
    have hw := hle (h ▸ Submodule.mem_top : Sum.elim w 0 ∈ reachableSubspace x _)
    rwa [Submodule.mem_comap, hinl, Sum.elim_comp_inl] at hw
  · set V := reachableSubspace x (fromRows 0 (1 : Matrix κ κ R))
    have hinr (c : κ → R) : Sum.elim (0 : ι → R) c ∈ V := by
      simpa [fromRows_mulVec] using
        mulVec_mem_reachableSubspace (A := x) (B := fromRows 0 (1 : Matrix κ κ R)) c
    have hadd (v : ι → R) (c : κ → R) :
        Sum.elim v c = Sum.elim v 0 + Sum.elim (0 : ι → R) c := by
      ext (i | i) <;> simp
    -- Extending by zero sends the reachable subspace of the leading block into `V`.
    let j : (ι → R) →ₗ[R] (ι ⊕ κ → R) :=
      (LinearEquiv.sumArrowLequivProdArrow ι κ R R).symm.toLinearMap ∘ₗ LinearMap.inl R _ _
    have hj (v : ι → R) : j v = Sum.elim v 0 := by simp [j]
    -- A vector of `V` may be cut off at its coordinates in `κ`.
    have hcut {v : ι ⊕ κ → R} (hv : v ∈ V) : Sum.elim (v ∘ Sum.inl) 0 ∈ V := by
      rw [← Sum.elim_comp_inl_inr v, hadd] at hv
      exact (Submodule.add_mem_iff_left _ (hinr _)).1 hv
    have hle : reachableSubspace x.toBlocks₁₁ x.toBlocks₁₂ ≤ V.comap j := by
      refine reachableSubspace_le (fun c => ?_) fun v hv => ?_
      · have h := hcut (mulVec_mem_reachableSubspace_of_mem (hinr c))
        rwa [mulVec_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
          ← hj, ← Submodule.mem_comap] at h
      · rw [Submodule.mem_comap, hj] at hv ⊢
        have h := hcut (mulVec_mem_reachableSubspace_of_mem hv)
        rwa [mulVec_comp_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero] at h
    refine eq_top_iff.2 fun v _ => ?_
    rw [← Sum.elim_comp_inl_inr v, hadd]
    have hv : v ∘ Sum.inl ∈ V.comap j := hle (h ▸ Submodule.mem_top)
    rw [Submodule.mem_comap, hj] at hv
    exact add_mem hv (hinr _)

/-- The last standard basis vector is a cyclic vector of a bordered matrix if and only if its upper
right column is a cyclic vector of the leading block: for a bordered matrix `x` with last basis
vector `e`, the pair `(x, e)` is controllable if and only if `(x.toBlocks₁₁, x.toBlocks₁₂)` is. -/
theorem isControllable_single_inr_iff (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) ↔
      IsControllable x.toBlocks₁₁ x.toBlocks₁₂ := by
  have he : replicateCol Unit (Pi.single (Sum.inr ()) 1) =
      fromRows (0 : Matrix ι Unit R) (1 : Matrix Unit Unit R) := by
    ext (i | i) j <;> simp
  rw [he, isControllable_fromRows_zero_one_iff]

end Matrix
