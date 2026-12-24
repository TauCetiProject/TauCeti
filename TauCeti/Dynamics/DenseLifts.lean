/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Bases

/-!
# Lifts of dense orbits

A lift `g` in the acting group changes the base point from `x` to `g • x`.
The conjugated family acts at `x`. We test whether every tail is dense in the
orbit of a fixed subgroup. This test defines a Borel set for a closed subgroup
when the space has a countable basis and the filter at infinity is countably generated.
-/

public section

open Set Filter Topology MulAction

namespace TauCeti

variable {G X ι : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [Preorder ι]
  {u : ι → G} {H : Subgroup G} {x : X} {g : G}

/-- The lifts for which the conjugated flow has dense forward tails
in the given subgroup orbit. -/
@[expose] def denseLifts (u : ι → G) (H : Subgroup G) (x : X) : Set G :=
  {g | (∀ t, g⁻¹ * u t * g ∈ H) ∧
    orbit H x ⊆ omegaLimit atTop (fun t z ↦ (g⁻¹ * u t * g) • z) {x}}

/-- Conjugate a subgroup to move a dense trajectory from `g • x` back to `x`. -/
theorem mem_denseLifts_of_conjugate [ContinuousConstSMul G X]
    (hu : ∀ t, u t ∈ H)
    (hd : orbit H (g • x) ⊆ omegaLimit atTop (fun t z ↦ u t • z) {g • x}) :
    g ∈ denseLifts u (H.map (MulAut.conj g⁻¹).toMonoidHom) x := by
  constructor
  · intro t
    exact ⟨_, hu t, by simp⟩
  rintro _ ⟨b, rfl⟩
  obtain ⟨c, hc, he⟩ := b.property
  have hm := hd (mem_orbit (g • x) (⟨c, hc⟩ : H))
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hm ⊢
  have ht := hm.continuousAt_comp (continuous_const_smul g⁻¹).continuousAt
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at he
  simpa only [Subgroup.smul_def, ← he, mul_smul, Function.comp_def] using ht

variable [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology X]

/-- For a closed subgroup and a countably generated filter at infinity, the lifts
with dense forward tails form a Borel set. The family `u` need not be continuous. -/
theorem measurableSet_denseLifts [(atTop : Filter ι).IsCountablyGenerated]
    (u : ι → G) (hH : IsClosed (H : Set G)) (x : X) : MeasurableSet (denseLifts u H x) := by
  obtain ⟨b, hb, -, hb'⟩ := TopologicalSpace.exists_countable_basis X
  have : Countable b := countable_coe_iff.mpr hb
  obtain ⟨s, hs⟩ := (atTop : Filter ι).exists_antitone_basis
  let C := {g : G | ∀ t, g⁻¹ * u t * g ∈ H}
  have hc : IsClosed C := by
    unfold C
    rw [ofPred_forall]
    exact isClosed_iInter fun t ↦ hH.preimage ((continuous_inv.mul continuous_const).mul
      continuous_id)
  let S (p : ℕ × b) := {g : G | (orbit H x ∩ p.2.val).Nonempty →
    ∃ t ∈ s p.1, (g⁻¹ * u t * g) • x ∈ p.2.val}
  have hopen (p : ℕ × b) : IsOpen (S p) := by
    by_cases h : (orbit H x ∩ p.2.val).Nonempty
    · simp only [S, h, true_implies, ofPred_exists, ofPred_and]
      apply isOpen_iUnion
      intro t
      by_cases ht : t ∈ s p.1
      · simp only [ht, ofPred_true, univ_inter]
        exact (hb'.isOpen p.2.property).preimage
          (f := fun g : G ↦ (g⁻¹ * u t * g) • x) (by fun_prop)
      simp [ht]
    simp only [S, h, false_implies, ofPred_true, isOpen_univ]
  have he : denseLifts u H x = C ∩ ⋂ p, S p := by
    ext g
    rw [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hg, hd⟩
      refine ⟨hg, ?_⟩
      rintro ⟨n, W⟩ ⟨y, hy, hw⟩
      have hl := hd hy
      rw [mem_omegaLimit_singleton_iff_mapClusterPt, hb'.nhds_hasBasis.mapClusterPt_iff_frequently]
        at hl
      exact hs.toHasBasis.frequently_iff.mp (hl _ ⟨W.property, hw⟩) n trivial
    rintro ⟨hg, h⟩
    refine ⟨hg, ?_⟩
    intro y hy
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, hb'.nhds_hasBasis.mapClusterPt_iff_frequently]
    rintro W ⟨hw, hyw⟩
    exact hs.toHasBasis.frequently_iff.mpr fun n _ ↦ h (n, ⟨W, hw⟩) ⟨y, hy, hyw⟩
  rw [he]
  exact hc.measurableSet.inter (MeasurableSet.iInter fun p ↦ (hopen p).measurableSet)

end TauCeti
