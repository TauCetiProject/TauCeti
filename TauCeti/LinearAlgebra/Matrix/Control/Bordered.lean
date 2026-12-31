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
# Controllability of a bordered matrix from its last basis vector

A square matrix `x` indexed by `ι ⊕ Unit` is its leading block `x.toBlocks₁₁` bordered by one row
and one column. Let `e = Pi.single (Sum.inr ()) 1` be the last standard basis vector. Feeding the
input `e` into the state matrix `x` reaches the whole state space exactly when feeding the upper
right column `x.toBlocks₁₂` into the leading block does
(`Matrix.isControllable_single_inr_iff`). In particular the last row of `x` plays no role.
-/

public section

namespace Matrix

variable {R ι : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The last standard basis vector is a cyclic vector of a bordered matrix if and only if its upper
right column is a cyclic vector of the leading block: for a bordered matrix `x` with last basis
vector `e`, the pair `(x, e)` is controllable if and only if `(x.toBlocks₁₁, x.toBlocks₁₂)` is. -/
theorem isControllable_single_inr_iff (x : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R) :
    IsControllable x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) ↔
      IsControllable x.toBlocks₁₁ x.toBlocks₁₂ := by
  simp only [isControllable_iff]
  constructor <;> intro h
  · have hinl (v : ι ⊕ Unit → R) : LinearMap.funLeft R R Sum.inl v = v ∘ Sum.inl := by
      ext i
      simp
    -- The vectors whose restriction to `ι` is reachable form an invariant submodule.
    have hle : reachableSubspace x (replicateCol Unit (Pi.single (Sum.inr ()) 1)) ≤
        (reachableSubspace x.toBlocks₁₁ x.toBlocks₁₂).comap (LinearMap.funLeft R R Sum.inl) := by
      refine reachableSubspace_le (fun v => ?_) fun v hv => ?_
      · rw [Submodule.mem_comap, hinl]
        convert Submodule.zero_mem _
        ext i
        simp [mulVec, dotProduct]
      · rw [Submodule.mem_comap, hinl] at hv ⊢
        rw [mulVec_comp_inl]
        exact add_mem (mulVec_mem_reachableSubspace_of_mem hv) (mulVec_mem_reachableSubspace _)
    refine eq_top_iff.2 fun w _ => ?_
    have hw := hle (h ▸ Submodule.mem_top : Sum.elim w 0 ∈ reachableSubspace x _)
    rwa [Submodule.mem_comap, hinl, Sum.elim_comp_inl] at hw
  · set V := reachableSubspace x (replicateCol Unit (Pi.single (Sum.inr ()) 1))
    have hinr (c : Unit → R) : Sum.elim (0 : ι → R) c ∈ V := by
      convert mulVec_mem_reachableSubspace (A := x)
        (B := replicateCol Unit (Pi.single (Sum.inr ()) 1)) c
      ext (i | i) <;> simp [mulVec, dotProduct]
    have hadd (v : ι → R) (c : Unit → R) :
        Sum.elim v c = Sum.elim v 0 + Sum.elim (0 : ι → R) c := by
      ext (i | i) <;> simp
    -- Extending by zero sends the reachable subspace of the leading block into `V`.
    let j : (ι → R) →ₗ[R] (ι ⊕ Unit → R) :=
      (LinearEquiv.sumArrowLequivProdArrow ι Unit R R).symm.toLinearMap ∘ₗ LinearMap.inl R _ _
    have hj (v : ι → R) : j v = Sum.elim v 0 := by simp [j]
    -- A vector of `V` may be cut off at its last coordinate.
    have hcut {v : ι ⊕ Unit → R} (hv : v ∈ V) : Sum.elim (v ∘ Sum.inl) 0 ∈ V := by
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

end Matrix
