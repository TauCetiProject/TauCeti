/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Sequences

/-!
# Limits of first exits near a fixed point

Suppose a sequence tends to a fixed point and infinitely many of its forward orbits
leave a sequentially compact neighborhood. Take a smaller open neighborhood whose
image lies in the original one. The first exit times from the smaller neighborhood
tend to infinity. A subsequence of the exit points converges away from the fixed point.
-/

public section

open Filter Set
open scoped Topology

namespace Function.IsFixedPt

/-- Suppose `T` is continuous at a fixed point `a`. If infinitely many of the orbits
from `g n` leave a sequentially compact neighborhood `K` of `a`, then some subsequence
of late iterates converges to a point of `K` other than `a`. -/
theorem exists_subseq_tendsto_iterate_of_frequently_notMem
    {Y : Type*} [TopologicalSpace Y] {T : Y → Y} {a : Y} {g : ℕ → Y} {K : Set Y}
    (ha : IsFixedPt T a) (ht : ContinuousAt T a) (hg : Tendsto g atTop (𝓝 a))
    (hk : IsSeqCompact K) (haK : K ∈ 𝓝 a)
    (h : ∃ᶠ i in atTop, ∃ n : ℕ, T^[n] (g i) ∉ K) :
    ∃ (φ j : ℕ → ℕ) (w : Y), StrictMono φ ∧ Tendsto j atTop atTop ∧
      w ∈ K ∧ w ≠ a ∧ Tendsto (fun n ↦ T^[j n] (g (φ n))) atTop (𝓝 w) := by
  classical
  obtain ⟨ψ, hψ, hleave⟩ := extraction_of_frequently_atTop h
  let V := interior (K ∩ T ⁻¹' K)
  have hav : a ∈ V := mem_interior_iff_mem_nhds.mpr
    (inter_mem haK (ht.preimage_mem_nhds (ha.symm ▸ haK)))
  have hex (i : ℕ) : ∃ n : ℕ, T^[n] (g (ψ i)) ∉ V := by
    obtain ⟨n, hn⟩ := hleave i
    exact ⟨n, fun hx ↦ hn (interior_subset hx).1⟩
  let m (i : ℕ) := Nat.find (hex i)
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have he : ∀ᶠ i in atTop, ∀ j ∈ Finset.range b, T^[j] (g (ψ i)) ∈ V := by
      apply (Finset.range b).eventually_all.mpr
      intro j _
      have hj := (ht.iterate ha j).tendsto.comp (hg.comp hψ.tendsto_atTop)
      rw [Function.iterate_fixed ha j] at hj
      exact hj.eventually (eventually_mem_set.mpr (isOpen_interior.mem_nhds hav))
    filter_upwards [he] with i hi
    exact le_of_not_gt fun hn ↦ Nat.find_spec (hex i) (hi _ (Finset.mem_range.mpr hn))
  have hr : ∀ᶠ i in atTop, T^[m i] (g (ψ i)) ∈ K := by
    filter_upwards [hm.eventually (eventually_gt_atTop 0)] with i hi
    have hb : T^[m i - 1] (g (ψ i)) ∈ V :=
      of_not_not (Nat.find_min (hex i) (Nat.sub_lt hi one_pos))
    rw [← Nat.sub_add_cancel hi, Function.iterate_succ_apply']
    exact (interior_subset hb).2
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hk.subseq_of_frequently_in hr.frequently
  have hn : w ∈ Vᶜ := isOpen_interior.isClosed_compl.mem_of_tendsto hlim
    (.of_forall fun i ↦ Nat.find_spec (hex (φ i)))
  exact ⟨ψ ∘ φ, m ∘ φ, w, hψ.comp hφ, hm.comp hφ.tendsto_atTop, hw, fun e ↦ hn (e ▸ hav), hlim⟩

end Function.IsFixedPt
