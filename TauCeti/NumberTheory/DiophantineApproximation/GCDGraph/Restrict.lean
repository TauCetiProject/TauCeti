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

private theorem update_f_eq_fOn (hnew : p ∉ G.P) (k : ℕ) {a : ℕ} (ha : a ∈ G.P) :
    Function.update G.f p k a = G.fOn ⟨a, ha⟩ :=
  ((Set.eqOn_update_of_notMem (f := G.f) hnew k).symm ha).trans (G.f_of_mem ha)

private theorem update_g_eq_gOn (hnew : p ∉ G.P) (l : ℕ) {a : ℕ} (ha : a ∈ G.P) :
    Function.update G.g p l a = G.gOn ⟨a, ha⟩ :=
  ((Set.eqOn_update_of_notMem (f := G.g) hnew l).symm ha).trans (G.g_of_mem ha)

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
    · simpa only [update_f_eq_fOn G hnew k hold] using G.dvdV a hold v hv
  dvdW a ha w hw := by
    obtain ⟨hw, he⟩ := G.mem_Wpow.mp hw
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self, ← he] using Nat.ordProj_dvd w _
    · simpa only [update_g_eq_gOn G hnew l hold] using G.dvdW a hold w hw
  factorization_gcd_eq_min a ha e he := by
    obtain ⟨he, h⟩ := mem_inter.mp he
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · obtain ⟨hv, hw⟩ := mem_product.mp h
      obtain ⟨hv, hv'⟩ := G.mem_Vpow.mp hv
      obtain ⟨hw, hw'⟩ := G.mem_Wpow.mp hw
      simp only [Nat.factorization_gcd (G.posV _ hv).ne' (G.posW _ hw).ne',
        Finsupp.inf_apply, Function.update_self, hv', hw']
    · simpa only [update_f_eq_fOn G hnew k hold, update_g_eq_gOn G hnew l hold] using
        G.factorization_gcd_eq_min a hold e he
  exactV a ha h v hv := by
    obtain ⟨hv, he⟩ := G.mem_Vpow.mp hv
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self] using he
    · simp only [update_f_eq_fOn G hnew k hold, update_g_eq_gOn G hnew l hold] at h ⊢
      exact G.exactV a hold h v hv
  exactW a ha h w hw := by
    obtain ⟨hw, he⟩ := G.mem_Wpow.mp hw
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · simpa only [Function.update_self] using he
    · simp only [update_f_eq_fOn G hnew k hold, update_g_eq_gOn G hnew l hold] at h ⊢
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

private theorem restrictPow_fOn (a : (G.restrictPow hp hnew k l).P) :
    (G.restrictPow hp hnew k l).fOn a = Function.update G.f p k a.val := rfl

private theorem restrictPow_gOn (a : (G.restrictPow hp hnew k l).P) :
    (G.restrictPow hp hnew k l).gOn a = Function.update G.g p l a.val := rfl

/-- The left exponent at the newly recorded prime. -/
@[simp↓] theorem restrictPow_f_new : (G.restrictPow hp hnew k l).f p = k := by
  rw [(G.restrictPow hp hnew k l).f_of_mem (p := p) (by simp), restrictPow_fOn,
    Function.update_self]

/-- Previously recorded primes keep their left exponents. -/
@[simp↓] theorem restrictPow_f_of_mem {a : ℕ} (ha : a ∈ G.P) :
    (G.restrictPow hp hnew k l).f a = G.f a := by
  have h : a ∈ (G.restrictPow hp hnew k l).P := by
    rw [restrictPow_P]
    exact Set.mem_insert_of_mem _ ha
  rw [(G.restrictPow hp hnew k l).f_of_mem h, restrictPow_fOn]
  exact (Set.eqOn_update_of_notMem (f := G.f) hnew k).symm ha

/-- The right exponent at the newly recorded prime. -/
@[simp↓] theorem restrictPow_g_new : (G.restrictPow hp hnew k l).g p = l := by
  rw [(G.restrictPow hp hnew k l).g_of_mem (p := p) (by simp), restrictPow_gOn,
    Function.update_self]

/-- Previously recorded primes keep their right exponents. -/
@[simp↓] theorem restrictPow_g_of_mem {a : ℕ} (ha : a ∈ G.P) :
    (G.restrictPow hp hnew k l).g a = G.g a := by
  have h : a ∈ (G.restrictPow hp hnew k l).P := by
    rw [restrictPow_P]
    exact Set.mem_insert_of_mem _ ha
  rw [(G.restrictPow hp hnew k l).g_of_mem h, restrictPow_gOn]
  exact (Set.eqOn_update_of_notMem (f := G.g) hnew l).symm ha

/-- Recording a new prime preserves the old metadata and gives a subgraph. -/
theorem restrictPow_isSubgraph : (G.restrictPow hp hnew k l).IsSubgraph G where
  weights := G.restrictPow_μ hp hnew k l
  left := by
    rw [restrictPow_V]
    exact fun _ h ↦ (G.mem_Vpow.mp h).1
  right := by
    rw [restrictPow_W]
    exact fun _ h ↦ (G.mem_Wpow.mp h).1
  edges := by rw [restrictPow_E]; exact inter_subset_left
  primes := by rw [restrictPow_P]; exact Set.subset_insert p G.P
  f_eqOn _ ha := G.restrictPow_f_of_mem hp hnew k l ha
  g_eqOn _ ha := G.restrictPow_g_of_mem hp hnew k l ha

/-- Each shore of the candidate subgraph need only be contained in its selected valuation
class. With the specified exponents at the new prime, the candidate factors through the
restriction, and may record additional primes or omit edges between its vertices. -/
theorem isSubgraph_restrictPow {H : GCDGraph} (hHG : H.IsSubgraph G)
    (hV : H.V ⊆ G.Vpow p k) (hW : H.W ⊆ G.Wpow p l)
    (hpH : p ∈ H.P) (hfH : H.f p = k) (hgH : H.g p = l) :
    H.IsSubgraph (G.restrictPow hp hnew k l) where
  weights := hHG.weights.trans (G.restrictPow_μ hp hnew k l).symm
  left := by rw [restrictPow_V]; exact hV
  right := by rw [restrictPow_W]; exact hW
  edges := by
    rw [restrictPow_E]
    exact Finset.subset_inter hHG.edges (H.edges.trans (Finset.product_subset_product hV hW))
  primes := by
    rw [restrictPow_P]
    exact Set.insert_subset hpH hHG.primes
  f_eqOn a ha := by
    rw [restrictPow_P] at ha
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · exact hfH.trans (G.restrictPow_f_new hp hnew k l).symm
    · exact (hHG.f_eqOn hold).trans (G.restrictPow_f_of_mem hp hnew k l hold).symm
  g_eqOn a ha := by
    rw [restrictPow_P] at ha
    rcases Set.mem_insert_iff.mp ha with rfl | hold
    · exact hgH.trans (G.restrictPow_g_new hp hnew k l).symm
    · exact (hHG.g_eqOn hold).trans (G.restrictPow_g_of_mem hp hnew k l hold).symm

/-- The restricted residual set is contained in the parent's residual set with `p` erased. -/
theorem R_restrictPow_subset_erase : (G.restrictPow hp hnew k l).R ⊆ G.R.erase p :=
  Finset.subset_erase.mpr ⟨R_subset_of_isSubgraph (G.restrictPow_isSubgraph hp hnew k l),
    fun ha ↦ (mem_R.mp ha).1 (by simp)⟩

end TauCeti.GCDGraph
