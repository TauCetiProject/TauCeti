/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Extending local mutual inverses on balls to a bijection

Given two maps `F, Finv : V → V` on a normed space over a nontrivially normed field that map
`ball 0 r_b` into `ball 0 R` and are mutually inverse on `ball 0 r_b`, this file extends them to a
global bijection `Φ : V ≃ V` such that `Φ` agrees with `F` on `ball 0 r_b` and `Φ.symm` agrees with
`Finv` on `ball 0 r_b` (`Set.MapsTo.exists_equiv_extend_of_local_inv`).

## Main results

* `Set.MapsTo.exists_equiv_extend_of_local_inv`: extends local mutual inverses on a norm ball to a
  global equivalence of a normed space over a nontrivially normed field.
-/

public section

noncomputable section

open Metric Set

namespace Set.MapsTo

/-- Extend local mutual inverses `F, Finv` mapping `ball 0 r_b` into `ball 0 R` to a global
bijection `Φ : V ≃ V` such that `Φ` agrees with `F` on `ball 0 r_b` and `Φ.symm` agrees with `Finv`
on `ball 0 r_b`. -/
theorem exists_equiv_extend_of_local_inv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    {r_b R : ℝ} {F Finv : V → V}
    (hF_maps : MapsTo F (ball 0 r_b) (ball 0 R))
    (hFinv_maps : MapsTo Finv (ball 0 r_b) (ball 0 R))
    (hleft : ∀ v ∈ ball (0 : V) r_b, Finv (F v) = v)
    (hright : ∀ w ∈ ball (0 : V) r_b, F (Finv w) = w) :
    ∃ Φ : V ≃ V, EqOn Φ F (ball 0 r_b) ∧ EqOn Φ.symm Finv (ball 0 r_b) := by
  by_cases hnt : Nontrivial V
  · classical
    have : Nontrivial V := hnt
    let B := ball (0 : V) r_b
    let D : Set V := B ∪ Finv '' B
    let R' : Set V := F '' B ∪ B
    have hDsub : D ⊆ ball 0 (max r_b R) := union_subset
      (ball_subset_ball (le_max_left ..))
      ((image_subset_iff.2 hFinv_maps).trans (ball_subset_ball (le_max_right ..)))
    have hRsub : R' ⊆ ball 0 (max r_b R) := union_subset
      ((image_subset_iff.2 hF_maps).trans (ball_subset_ball (le_max_right ..)))
      (ball_subset_ball (le_max_left ..))
    have hl : LeftInvOn Finv F B := hleft
    have hr : LeftInvOn F Finv B := hright
    have hleftD : LeftInvOn Finv F D := fun _ hx ↦
      hx.elim (fun h ↦ hl h) (fun h ↦ hr.rightInvOn_image h)
    have hFD : F '' D = R' := by rw [image_union, hr.image_image]
    let eDR : D ≃ R' := (hFD ▸ hleftD.injOn.bijOn_image).equiv F
    obtain ⟨x, hx⟩ := NormedSpace.exists_lt_norm 𝕜 V (max r_b R)
    have hx_compl : (closedBall (0 : V) (max r_b R))ᶜ ∈ nhds x :=
      isClosed_closedBall.isOpen_compl.mem_nhds
        (by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hx)
    have hD_nhds : Dᶜ ∈ nhds x :=
      Filter.mem_of_superset hx_compl (compl_subset_compl.2 (hDsub.trans ball_subset_closedBall))
    have hR_nhds : R'ᶜ ∈ nhds x :=
      Filter.mem_of_superset hx_compl (compl_subset_compl.2 (hRsub.trans ball_subset_closedBall))
    obtain ⟨eC⟩ := Cardinal.eq.1
      ((cardinal_eq_of_mem_nhds 𝕜 hD_nhds).trans (cardinal_eq_of_mem_nhds 𝕜 hR_nhds).symm)
    obtain ⟨Φ, hΦ⟩ := (Equiv.Set.compl eDR).symm eC
    have hΦD : EqOn Φ F D := fun v hv ↦ by
      simpa only [eDR, Set.BijOn.equiv, Equiv.coe_ofBijective,
        Set.MapsTo.val_restrict_apply] using hΦ ⟨v, hv⟩
    refine ⟨Φ, hΦD.mono subset_union_left, fun w hw ↦ ?_⟩
    exact Φ.symm_apply_eq.2 ((hΦD (Or.inr ⟨w, hw, rfl⟩)).trans (hright w hw)).symm
  · have : Subsingleton V := not_nontrivial_iff_subsingleton.1 hnt
    exact ⟨Equiv.refl V, fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

end Set.MapsTo
