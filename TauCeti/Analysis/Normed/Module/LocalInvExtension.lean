/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Extending local mutual inverses on bounded sets to a bijection

Given two maps `F, Finv : V → V` on a normed space over a nontrivially normed field and bounded
sets `s t : Set V` such that `F '' s` and `Finv '' t` are bounded, `Finv` is a left inverse of `F`
on `s`, and `F` is a left inverse of `Finv` on `t`, this file extends them to a global bijection
`Φ : V ≃ V` such that `Φ` agrees with `F` on `s` and `Φ.symm` agrees with `Finv` on `t`
(`Bornology.IsBounded.exists_equiv_extend_of_local_inv`).

## Main results

* `Bornology.IsBounded.exists_equiv_extend_of_local_inv`: extends local mutual inverses on bounded
  sets to a global equivalence of a normed space over a nontrivially normed field.
-/

public section

noncomputable section

open Metric Set

namespace Bornology.IsBounded

/-- Extend maps `F, Finv : V → V` that are inverse on bounded sets `s, t` with bounded images
`F '' s` and `Finv '' t` to a global bijection `Φ : V ≃ V` such that `Φ` agrees with `F` on `s`
and `Φ.symm` agrees with `Finv` on `t`. -/
theorem exists_equiv_extend_of_local_inv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {s t : Set V} {F Finv : V → V}
    (hs : Bornology.IsBounded s) (ht : Bornology.IsBounded t)
    (hF : Bornology.IsBounded (F '' s))
    (hFinv : Bornology.IsBounded (Finv '' t))
    (hleft : LeftInvOn Finv F s) (hright : LeftInvOn F Finv t) :
    ∃ Φ : V ≃ V, EqOn Φ F s ∧ EqOn Φ.symm Finv t := by
  by_cases hnt : Nontrivial V
  · classical
    have : Nontrivial V := hnt
    let D : Set V := s ∪ Finv '' t
    let R' : Set V := F '' s ∪ t
    obtain ⟨R, hDR⟩ := ((hs.union hFinv).union (hF.union ht)).subset_closedBall (0 : V)
    have hDsub : D ⊆ closedBall 0 R := subset_union_left.trans hDR
    have hRsub : R' ⊆ closedBall 0 R := subset_union_right.trans hDR
    have hleftD : LeftInvOn Finv F D := fun _ hx ↦
      hx.elim (fun h ↦ hleft h) (fun h ↦ hright.rightInvOn_image h)
    have hFD : F '' D = R' := by rw [image_union, hright.image_image]
    let eDR : D ≃ R' := (hFD ▸ hleftD.injOn.bijOn_image).equiv F
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm 𝕜 V R
    have hx_compl : (closedBall (0 : V) R)ᶜ ∈ nhds x :=
      isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hx)
    have hD_nhds : Dᶜ ∈ nhds x := Filter.mem_of_superset hx_compl (compl_subset_compl.2 hDsub)
    have hR_nhds : R'ᶜ ∈ nhds x := Filter.mem_of_superset hx_compl (compl_subset_compl.2 hRsub)
    obtain ⟨eC⟩ := Cardinal.eq.1
      ((cardinal_eq_of_mem_nhds 𝕜 hD_nhds).trans (cardinal_eq_of_mem_nhds 𝕜 hR_nhds).symm)
    obtain ⟨Φ, hΦ⟩ := (Equiv.Set.compl eDR).symm eC
    have hΦD : EqOn Φ F D := fun v hv ↦ by
      simpa only [eDR, Set.BijOn.equiv, Equiv.coe_ofBijective,
        Set.MapsTo.val_restrict_apply] using hΦ ⟨v, hv⟩
    refine ⟨Φ, hΦD.mono subset_union_left, fun w hw ↦ ?_⟩
    exact Φ.symm_apply_eq.2 ((hΦD (Or.inr ⟨w, hw, rfl⟩)).trans (hright hw)).symm
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hnt
    exact ⟨Equiv.refl V, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

end Bornology.IsBounded
