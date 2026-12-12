/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Basic

/-!
# Restricting a GCD graph to two valuation classes

The new metadata at a prime records the exact valuations on the two shores.
This restriction is allowed even if no vertex survives.
-/

public section

open Finset
namespace DuffinSchaeffer.GCDGraph

variable (G : GCDGraph) {p : ℕ}

/-- Record a new prime by keeping vertices of the specified exact valuations
and all edges of the original graph between them. -/
@[expose] def restrictPow (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ) : GCDGraph where
  μ := G.μ
  V := G.Vpow p k
  W := G.Wpow p l
  E := G.E ∩ G.Vpow p k ×ˢ G.Wpow p l
  P := insert p G.P
  f := Function.update G.f p k
  g := Function.update G.g p l
  posV _ hv := G.posV _ (mem_filter.mp hv).1
  posW _ hw := G.posW _ (mem_filter.mp hw).1
  edges _ he := (mem_inter.mp he).2
  prime a ha := by
    rcases ha with rfl | ha
    · exact hp
    · exact G.prime a ha
  dvdV a ha v hv := by
    obtain ⟨hvv, he⟩ := mem_filter.mp hv
    rcases ha with rfl | ha
    · rw [Function.update_self, hp.pow_dvd_iff_le_factorization (G.posV _ hvv).ne', he]
    · rw [Function.update_of_ne (show a ≠ p from fun h ↦ hnew (h ▸ ha))]
      exact G.dvdV a ha v hvv
  dvdW a ha w hw := by
    obtain ⟨hww, he⟩ := mem_filter.mp hw
    rcases ha with rfl | ha
    · rw [Function.update_self, hp.pow_dvd_iff_le_factorization (G.posW _ hww).ne', he]
    · rw [Function.update_of_ne (show a ≠ p from fun h ↦ hnew (h ▸ ha))]
      exact G.dvdW a ha w hww
  gcd_eq a ha e he := by
    obtain ⟨he, h⟩ := mem_inter.mp he
    rcases ha with rfl | ha
    · obtain ⟨hv, hw⟩ := mem_product.mp h
      obtain ⟨hv, hv'⟩ := mem_filter.mp hv
      obtain ⟨hw, hw'⟩ := mem_filter.mp hw
      rw [Nat.factorization_gcd (G.posV _ hv).ne' (G.posW _ hw).ne',
        Function.update_self, Function.update_self]
      change min (e.1.factorization _) (e.2.factorization _) = _
      rw [hv', hw']
    · have hne : a ≠ p := fun h ↦ hnew (h ▸ ha)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact G.gcd_eq a ha e he
  exactV a ha h v hv := by
    obtain ⟨hv, he⟩ := mem_filter.mp hv
    rcases ha with rfl | ha
    · rwa [Function.update_self]
    · have hne : a ≠ p := fun h ↦ hnew (h ▸ ha)
      simp only [Function.update_of_ne hne] at h ⊢
      exact G.exactV a ha h v hv
  exactW a ha h w hw := by
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    rcases ha with rfl | ha
    · rwa [Function.update_self]
    · have hne : a ≠ p := fun h ↦ hnew (h ▸ ha)
      simp only [Function.update_of_ne hne] at h ⊢
      exact G.exactW a ha h w hw

variable (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ)

/-- Recording a new prime preserves the old metadata and gives a subgraph. -/
theorem restrictPow_isSubgraph : (G.restrictPow hp hnew k l).IsSubgraph G where
  weights := rfl
  left := filter_subset _ _
  right := filter_subset _ _
  edges := inter_subset_left
  primes := Set.subset_insert p G.P
  f_eq a ha := Function.update_of_ne (show a ≠ p from fun h ↦ hnew (h ▸ ha)) _ _
  g_eq a ha := Function.update_of_ne (show a ≠ p from fun h ↦ hnew (h ▸ ha)) _ _

/-- Restriction eliminates the recorded prime from the residual set. -/
theorem R_restrictPow : (G.restrictPow hp hnew k l).R ⊆ G.R.erase p := by
  intro a ha
  refine mem_erase.mpr ⟨?_, R_subset_of_isSubgraph (G.restrictPow_isSubgraph hp hnew k l) ha⟩
  rintro rfl
  exact (mem_R.mp ha).1 (Set.mem_insert _ _)

end DuffinSchaeffer.GCDGraph
