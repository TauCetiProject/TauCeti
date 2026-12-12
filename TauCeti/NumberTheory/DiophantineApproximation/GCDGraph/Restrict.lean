/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Basic
import TauCeti.Logic.Function.Update

/-!
# Restricting a GCD graph to two valuation classes

The new metadata at a prime records the exact valuations on the two shores.
This restriction is allowed even if no vertex survives. It retains every
original edge whose endpoints lie on the two selected shores.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Definition 6.5.
* PaperLib, `subGraphAt` and `subGraphAt_isSubgraph`.
-/

public section

open Finset
namespace TauCeti.GCDGraph

variable (G : GCDGraph) {p : ℕ}

private theorem updated_eq_old {S : Set ℕ} (hnew : p ∉ S) (u : ℕ → ℕ) (b : ℕ) :
    Set.EqOn (Function.update u p b) u S :=
  (Set.eqOn_update_of_notMem (f := u) hnew b).symm

/-- Record a fresh prime with exact vertex valuations `k` and `l` and retain all original
edges between the selected shores (Koukoulopoulos–Maynard, Definition 6.5). -/
noncomputable def restrictPow (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ) : GCDGraph where
  μ := G.μ
  V := G.Vpow p k
  W := G.Wpow p l
  E := G.E ∩ G.Vpow p k ×ˢ G.Wpow p l
  P := insert p G.P
  fOn := fun a ↦ Function.update G.f p k a.val
  gOn := fun a ↦ Function.update G.g p l a.val
  posV _ hv := G.posV _ (G.mem_Vpow.mp hv).1
  posW _ hw := G.posW _ (G.mem_Wpow.mp hw).1
  edges _ he := (mem_inter.mp he).2
  prime a ha := by
    rcases Set.mem_insert_iff.mp ha with rfl | ha
    · exact hp
    · exact G.prime a ha
  dvdV a ha v hv := by
    obtain ⟨hv, he⟩ := G.mem_Vpow.mp hv
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self, ← he] using Nat.ordProj_dvd v _
    · simpa only [updated_eq_old hnew G.f k hold, G.f_of_mem hold] using G.dvdV a hold v hv
  dvdW a ha w hw := by
    obtain ⟨hw, he⟩ := G.mem_Wpow.mp hw
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self, ← he] using Nat.ordProj_dvd w _
    · simpa only [updated_eq_old hnew G.g l hold, G.g_of_mem hold] using G.dvdW a hold w hw
  factorization_gcd_eq_min a ha e he := by
    obtain ⟨he, h⟩ := mem_inter.mp he
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · obtain ⟨hv, hw⟩ := mem_product.mp h
      obtain ⟨hv, hv'⟩ := G.mem_Vpow.mp hv
      obtain ⟨hw, hw'⟩ := G.mem_Wpow.mp hw
      simp only [Nat.factorization_gcd (G.posV _ hv).ne' (G.posW _ hw).ne',
        Finsupp.inf_apply, Function.update_self, hv', hw']
    · simpa only [updated_eq_old hnew G.f k hold, updated_eq_old hnew G.g l hold,
        G.f_of_mem hold, G.g_of_mem hold] using G.factorization_gcd_eq_min a hold e he
  exactV a ha h v hv := by
    obtain ⟨hv, he⟩ := G.mem_Vpow.mp hv
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self] using he
    · simp only [updated_eq_old hnew G.f k hold, updated_eq_old hnew G.g l hold,
        G.f_of_mem hold, G.g_of_mem hold] at h ⊢
      exact G.exactV a hold h v hv
  exactW a ha h w hw := by
    obtain ⟨hw, he⟩ := G.mem_Wpow.mp hw
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self] using he
    · simp only [updated_eq_old hnew G.f k hold, updated_eq_old hnew G.g l hold,
        G.f_of_mem hold, G.g_of_mem hold] at h ⊢
      exact G.exactW a hold h w hw

variable (hp : Nat.Prime p) (hnew : p ∉ G.P) (k l : ℕ)

/-- Vertex weights are inherited. -/
@[simp] theorem restrictPow_μ : (G.restrictPow hp hnew k l).μ = G.μ := (rfl)

/-- The left shore is the selected valuation class. -/
@[simp] theorem restrictPow_V : (G.restrictPow hp hnew k l).V = G.Vpow p k := (rfl)

/-- The right shore is the selected valuation class. -/
@[simp] theorem restrictPow_W : (G.restrictPow hp hnew k l).W = G.Wpow p l := (rfl)

/-- The edges are precisely the original edges between the selected shores. -/
@[simp] theorem restrictPow_E : (G.restrictPow hp hnew k l).E =
    G.E ∩ G.Vpow p k ×ˢ G.Wpow p l := (rfl)

/-- The recorded prime set gains precisely the new prime. -/
@[simp] theorem restrictPow_P : (G.restrictPow hp hnew k l).P = insert p G.P := (rfl)

/-- The left exponent at the newly recorded prime. -/
@[simp↓] theorem restrictPow_f_new : (G.restrictPow hp hnew k l).f p = k := by
  rw [(G.restrictPow hp hnew k l).f_of_mem (p := p) (by simp)]
  exact Function.update_self _ _ _

/-- Previously recorded primes keep their left exponents. -/
@[simp↓] theorem restrictPow_f_of_mem {a : ℕ} (ha : a ∈ G.P) :
    (G.restrictPow hp hnew k l).f a = G.f a := by
  rw [(G.restrictPow hp hnew k l).f_of_mem
    (Set.mem_insert_of_mem _ ha : a ∈ (G.restrictPow hp hnew k l).P)]
  exact updated_eq_old hnew G.f k ha

/-- The right exponent at the newly recorded prime. -/
@[simp↓] theorem restrictPow_g_new : (G.restrictPow hp hnew k l).g p = l := by
  rw [(G.restrictPow hp hnew k l).g_of_mem (p := p) (by simp)]
  exact Function.update_self _ _ _

/-- Previously recorded primes keep their right exponents. -/
@[simp↓] theorem restrictPow_g_of_mem {a : ℕ} (ha : a ∈ G.P) :
    (G.restrictPow hp hnew k l).g a = G.g a := by
  rw [(G.restrictPow hp hnew k l).g_of_mem
    (Set.mem_insert_of_mem _ ha : a ∈ (G.restrictPow hp hnew k l).P)]
  exact updated_eq_old hnew G.g l ha

/-- Recording a new prime preserves the old metadata and gives a subgraph. -/
theorem restrictPow_isSubgraph : (G.restrictPow hp hnew k l).IsSubgraph G where
  weights := (rfl)
  left := fun _ h ↦ (G.mem_Vpow.mp h).1
  right := fun _ h ↦ (G.mem_Wpow.mp h).1
  edges := inter_subset_left
  primes := Set.subset_insert p G.P
  f_eqOn _ ha := G.restrictPow_f_of_mem hp hnew k l ha
  g_eqOn _ ha := G.restrictPow_g_of_mem hp hnew k l ha

/-- Every subgraph with the specified shores and new metadata factors through the restriction.
The candidate may record additional primes or omit any edges between its vertices. -/
theorem isSubgraph_restrictPow {H : GCDGraph} (hHG : H.IsSubgraph G)
    (hV : H.V ⊆ G.Vpow p k) (hW : H.W ⊆ G.Wpow p l)
    (hpH : p ∈ H.P) (hfH : H.f p = k) (hgH : H.g p = l) :
    H.IsSubgraph (G.restrictPow hp hnew k l) where
  weights := hHG.weights
  left := hV
  right := hW
  edges _ he := by
    obtain ⟨hv, hw⟩ := mem_product.mp (H.edges he)
    exact mem_inter.mpr ⟨hHG.edges he, mem_product.mpr ⟨hV hv, hW hw⟩⟩
  primes a ha := by
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · exact hpH
    · exact hHG.primes hold
  f_eqOn a ha := by
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · exact hfH.trans (G.restrictPow_f_new hp hnew k l).symm
    · exact (hHG.f_eqOn hold).trans (G.restrictPow_f_of_mem hp hnew k l hold).symm
  g_eqOn a ha := by
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · exact hgH.trans (G.restrictPow_g_new hp hnew k l).symm
    · exact (hHG.g_eqOn hold).trans (G.restrictPow_g_of_mem hp hnew k l hold).symm

/-- Restricting the graph can only remove residual primes and always removes the new prime. -/
theorem R_restrictPow_subset_erase : (G.restrictPow hp hnew k l).R ⊆ G.R.erase p :=
  Finset.subset_erase.mpr ⟨R_subset_of_isSubgraph (G.restrictPow_isSubgraph hp hnew k l),
    fun ha ↦ (mem_R.mp ha).1 (by simp)⟩

end TauCeti.GCDGraph
