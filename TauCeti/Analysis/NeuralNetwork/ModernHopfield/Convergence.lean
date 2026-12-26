/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.ModernHopfield.Basic
import Mathlib.Analysis.Convex.Topology
import TauCeti.Topology.MetricSpace.ClusterPt
import TauCeti.Topology.Connected.TotallyDisconnected

/-!
# Global convergence of the modern Hopfield network

For positive inverse temperature the drop in energy controls the squared step length.
Since the energy converges, the steps vanish. At inverse temperature zero the update is
constant, so the steps vanish after the first update. The convex hull of finitely many
patterns is compact even in an infinite-dimensional space, so Ostrowski's theorem applies
to the tail of the orbit. With no patterns the tail consists of zero alone.

## Main results

* `TauCeti.modernUpdate_iterate_clusterPts` proves convergence of the energies and vanishing
  of the steps. The cluster set is compact, connected and consists of fixed points at the
  limiting energy.
* `TauCeti.tendsto_modernUpdate_iterate_of_isTotallyDisconnected` gives convergence of the
  iterates when the fixed points at that energy form a totally disconnected set.
* `TauCeti.tendsto_modernUpdate_iterate` specializes this to finitely many such fixed points.

## References

* H. Ramsauer et al., *Hopfield Networks is All You Need*, ICLR 2021, arXiv:2008.02217v3,
  Theorem 2 and Theorem A2.
* A. M. Ostrowski, *Solution of Equations in Euclidean and Banach Spaces*, Academic Press, 1973.
-/

public section

noncomputable section

open Filter Topology Function

namespace TauCeti

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    (X : ι → E)

/-- The modern Hopfield update is continuous in the state at every inverse temperature. -/
@[fun_prop]
theorem continuous_modernUpdate (β : ℝ) : Continuous (modernUpdate X β) := by
  have hs : Continuous (softmax : (ι → ℝ) → ι → ℝ) := differentiable_softmax.continuous
  rw [funext (modernUpdate_def X β)]
  simp_rw [softWeight_eq_softmax]
  fun_prop

/-- The modern Hopfield energy is continuous in the state at every inverse temperature. -/
@[fun_prop]
theorem continuous_modernEnergy (β : ℝ) : Continuous (modernEnergy X β) := by
  have hs := (contDiff_softMaximum (ι := ι) (n := 0) β).continuous
  rw [funext (modernEnergy_def X β)]
  fun_prop

variable {β : ℝ}

/-- At positive inverse temperature the energies decrease to their infimum. -/
theorem tendsto_modernEnergy_iterate_ciInf (hβ : 0 < β) (ξ₀ : E) :
    Tendsto (fun t ↦ modernEnergy X β ((modernUpdate X β)^[t] ξ₀)) atTop
      (𝓝 (⨅ t : ℕ, modernEnergy X β ((modernUpdate X β)^[t] ξ₀))) := by
  refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun t ↦ ?_)
    ⟨0, Set.forall_mem_range.2 fun _ ↦ modernEnergy_nonneg X β _⟩
  rw [iterate_succ_apply']
  exact modernEnergy_modernUpdate_le X hβ _

private theorem energy_and_steps (hβ : 0 ≤ β) (ξ₀ : E) :
    ∃ Estar : ℝ,
      Tendsto (fun t ↦ modernEnergy X β ((modernUpdate X β)^[t] ξ₀)) atTop (𝓝 Estar) ∧
      Tendsto (fun t ↦ (modernUpdate X β)^[t + 1] ξ₀ - (modernUpdate X β)^[t] ξ₀) atTop
        (𝓝 0) := by
  rcases hβ.eq_or_lt with rfl | hβ
  · have hc (η : E) : modernUpdate X 0 η = modernUpdate X 0 ξ₀ := by
      simp only [modernUpdate_def, softWeight_eq_softmax, zero_smul]
    have ht (t : ℕ) : (modernUpdate X 0)^[t + 1] ξ₀ = modernUpdate X 0 ξ₀ := by
      rw [iterate_succ_apply', hc]
    refine ⟨modernEnergy X 0 (modernUpdate X 0 ξ₀), ?_, ?_⟩
    · apply (tendsto_add_atTop_iff_nat 1).1
      simp only [ht]
      exact tendsto_const_nhds
    · apply (tendsto_add_atTop_iff_nat 1).1
      simp only [ht, sub_self]
      exact tendsto_const_nhds
  have hE := tendsto_modernEnergy_iterate_ciInf X hβ ξ₀
  refine ⟨_, hE, ?_⟩
  have hd := (hE.sub (hE.comp (tendsto_add_atTop_nat 1))).mul_const 2
  rw [sub_self, zero_mul] at hd
  have hs := hd.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero_norm (fun t ↦ Real.le_sqrt_of_sq_le ?_) hs
  simp only [Function.comp_apply, iterate_succ_apply']
  linarith only [modernEnergy_modernUpdate_add_le X hβ ((modernUpdate X β)^[t] ξ₀)]

private theorem eventually_mem_compact_modernUpdate_iterate (β : ℝ) (ξ₀ : E) :
    ∃ K : Set E, IsCompact K ∧ ∀ᶠ t in atTop, (modernUpdate X β)^[t] ξ₀ ∈ K := by
  suffices ∃ K : Set E, IsCompact K ∧ ∀ ξ, modernUpdate X β ξ ∈ K by
    obtain ⟨K, hK, hf⟩ := this
    refine ⟨K, hK, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with t ht
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    rw [iterate_succ_apply']
    exact hf _
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨{0}, isCompact_singleton, modernUpdate_of_isEmpty X β⟩
  exact ⟨_, (Set.finite_range X).isCompact_convexHull ℝ, modernUpdate_mem_convexHull X β⟩

/-- **Global convergence of modern Hopfield energies.** The steps vanish and the cluster
points form a nonempty compact connected set of fixed points at the limiting energy. -/
theorem modernUpdate_iterate_clusterPts (hβ : 0 ≤ β) (ξ₀ : E) :
    ∃ Estar : ℝ,
      Tendsto (fun t ↦ modernEnergy X β ((modernUpdate X β)^[t] ξ₀)) atTop (𝓝 Estar) ∧
      Tendsto (fun t ↦ (modernUpdate X β)^[t + 1] ξ₀ - (modernUpdate X β)^[t] ξ₀) atTop
        (𝓝 0) ∧
      IsCompact {z | MapClusterPt z atTop fun t ↦ (modernUpdate X β)^[t] ξ₀} ∧
      IsConnected {z | MapClusterPt z atTop fun t ↦ (modernUpdate X β)^[t] ξ₀} ∧
      {z | MapClusterPt z atTop fun t ↦ (modernUpdate X β)^[t] ξ₀} ⊆
        {z | modernUpdate X β z = z ∧ modernEnergy X β z = Estar} := by
  obtain ⟨Estar, hE, hs⟩ := energy_and_steps X hβ ξ₀
  obtain ⟨K, hK, hu⟩ := eventually_mem_compact_modernUpdate_iterate X β ξ₀
  have hd := tendsto_zero_iff_norm_tendsto_zero.1 hs
  simp only [← dist_eq_norm] at hd
  refine ⟨Estar, hE, hs, hK.isCompact_setOf_mapClusterPt hu,
    hK.isConnected_setOf_mapClusterPt_atTop_of_tendsto_dist hu hd, fun z hz ↦ ?_⟩
  simp only [Set.mem_ofPred_eq] at hz
  refine ⟨hz.isFixedPt_of_tendsto_dist (continuous_modernUpdate X β).continuousAt ?_, ?_⟩
  · simpa only [iterate_succ_apply'] using hd
  · exact hE.mapClusterPt_iff_eq.mp
      (hz.continuousAt_comp (continuous_modernEnergy X β).continuousAt)

/-- If the fixed points at the limiting energy form a totally disconnected set, the
iterates converge to one of them. -/
theorem tendsto_modernUpdate_iterate_of_isTotallyDisconnected (hβ : 0 ≤ β) (ξ₀ : E)
    {Estar : ℝ}
    (hE : Tendsto (fun t ↦ modernEnergy X β ((modernUpdate X β)^[t] ξ₀)) atTop (𝓝 Estar))
    (hdisc : IsTotallyDisconnected {z | modernUpdate X β z = z ∧ modernEnergy X β z = Estar}) :
    ∃ z, modernUpdate X β z = z ∧ modernEnergy X β z = Estar ∧
      Tendsto (fun t ↦ (modernUpdate X β)^[t] ξ₀) atTop (𝓝 z) := by
  obtain ⟨_, hlim, hs, -, -, hsub⟩ := modernUpdate_iterate_clusterPts X hβ ξ₀
  obtain rfl := tendsto_nhds_unique hlim hE
  obtain ⟨K, hK, hu⟩ := eventually_mem_compact_modernUpdate_iterate X β ξ₀
  have hd := tendsto_zero_iff_norm_tendsto_zero.1 hs
  simp only [← dist_eq_norm] at hd
  obtain ⟨z, ⟨hz, he⟩, ht⟩ :=
    hK.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected_of_tendsto_dist
      hu hd hdisc hsub
  exact ⟨z, hz, he, ht⟩

/-- If only finitely many fixed points have the limiting energy, the iterates converge
to one of them. -/
theorem tendsto_modernUpdate_iterate (hβ : 0 ≤ β) (ξ₀ : E) {Estar : ℝ}
    (hE : Tendsto (fun t ↦ modernEnergy X β ((modernUpdate X β)^[t] ξ₀)) atTop (𝓝 Estar))
    (hfin : {z | modernUpdate X β z = z ∧ modernEnergy X β z = Estar}.Finite) :
    ∃ z, modernUpdate X β z = z ∧ modernEnergy X β z = Estar ∧
      Tendsto (fun t ↦ (modernUpdate X β)^[t] ξ₀) atTop (𝓝 z) :=
  tendsto_modernUpdate_iterate_of_isTotallyDisconnected X hβ ξ₀ hE
    hfin.isDiscrete.isTotallyDisconnected

end TauCeti
