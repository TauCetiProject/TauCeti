/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Topology.MetricSpace.Lipschitz.Finset

/-!
# Lipschitz domains defined by affine inequalities

A finite intersection of strict affine half-spaces in a
positive-dimensional real inner product space is a Lipschitz domain.
At each boundary point the active inequalities have a common inward direction,
obtained by pointing toward any interior point. Their graphs in this direction
have a Lipschitz maximum.

## References

* P. Grisvard, *Elliptic Problems in Nonsmooth Domains*, §1.2.1.
-/

public section

open Set Metric Filter Module
open scoped NNReal InnerProductSpace Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ι : Type*}

/-- A nonempty finite family of strict affine inequalities with a common increasing
direction defines an epigraph over the perpendicular hyperplane. -/
theorem exists_lipschitz_epigraph_of_affineMap {s : Finset ι} (hs : s.Nonempty)
    (f : ι → F →ᵃ[ℝ] ℝ) {ν : F}
    (hf : ∀ i ∈ s, 0 < (f i).linear ν) :
    ∃ (γ : F → ℝ) (G : ℝ≥0), LipschitzWith G γ ∧
      (∀ z (t : ℝ), γ (z + t • ν) = γ z) ∧
      ∀ z, (∀ i ∈ s, 0 < f i z) ↔ γ z < ⟪z, ν⟫_ℝ := by
  have hν : ν ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    intro h
    simpa [h] using hf i hi
  let g (i : ι) : F →ᵃ[ℝ] ℝ :=
    (innerSL ℝ ν).toLinearMap.toAffineMap - (‖ν‖ ^ 2 / (f i).linear ν) • f i
  have hg (i : ι) (z : F) : g i z =
      ⟪z, ν⟫_ℝ - (‖ν‖ ^ 2 / (f i).linear ν) * f i z := by
    simp [g, real_inner_comm ν z]
  choose C hC using fun i ↦ (g i).lipschitzWith_of_finiteDimensional
  refine ⟨fun z ↦ s.sup' hs (fun i ↦ g i z), s.sup C,
    LipschitzWith.finset_sup'_apply hs (fun i hi ↦ (hC i).weaken (Finset.le_sup hi)), ?_, ?_⟩
  · intro z t
    apply Finset.sup'_congr hs rfl
    intro i hi
    have hlin : (f i).linear ν ≠ 0 := (hf i hi).ne'
    have hmap : f i (z + t • ν) = t * (f i).linear ν + f i z := by
      rw [add_comm z, ← vadd_eq_add, AffineMap.map_vadd]
      simp
    simp only [hg, hmap, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  · intro z
    rw [Finset.sup'_lt_iff hs]
    refine forall₂_congr fun i hi ↦ ?_
    rw [hg, sub_lt_self_iff, mul_pos_iff_of_pos_left (div_pos (sq_pos_of_ne_zero
      (norm_ne_zero_iff.mpr hν)) (hf i hi))]

/-- A region in an (n + 1)-dimensional real inner product space defined by
finitely many strict affine inequalities is a Lipschitz domain. -/
theorem isLipschitzDomain_setOf_forall_affineMap_pos [Finite ι] {n : ℕ}
    (hF : finrank ℝ F = n + 1) (f : ι → F →ᵃ[ℝ] ℝ) :
    {z | ∀ i, 0 < f i z}.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) := by
  classical
  let := Fintype.ofFinite ι
  let Ω : Set F := {z | ∀ i, 0 < f i z}
  have hopen : IsOpen Ω := by
    have hΩ : Ω = ⋂ i, (f i) ⁻¹' Ioi 0 := by ext z; simp [Ω]
    rw [hΩ]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (f i).continuous_of_finiteDimensional
  apply isLipschitzDomain_of_forall_ball_inter_eq hF
  intro x hx
  rw [hopen.frontier_eq] at hx
  have hn : (closure Ω).Nonempty := ⟨x, hx.1⟩
  obtain ⟨y, hy⟩ := hn.of_closure
  have hxnonneg (i : ι) : 0 ≤ f i x :=
    (closure_minimal (fun z hz ↦ (hz i).le)
      (isClosed_Ici.preimage (f i).continuous_of_finiteDimensional)) hx.1
  let s := Finset.univ.filter fun i ↦ f i x = 0
  have hs : s.Nonempty := by
    by_contra! h
    apply hx.2
    intro i
    refine lt_of_le_of_ne (hxnonneg i) fun hi ↦ ?_
    have : i ∈ s := by simp [s, hi.symm]
    simp [h] at this
  have hν : y - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hx.2 (h ▸ hy)
  have hf (i : ι) (hi : i ∈ s) : 0 < (f i).linear (y - x) := by
    have hi' : f i x = 0 := (Finset.mem_filter.mp hi).2
    have he := (f i).linear_apply_vsub y x
    simp only [vsub_eq_sub, hi', sub_zero] at he
    rw [he]
    exact hy i
  obtain ⟨γ, G, hG, hγ, hgraph⟩ := exists_lipschitz_epigraph_of_affineMap hs f hf
  have hnear : ∀ᶠ z in 𝓝 x, ∀ i, i ∉ s → 0 < f i z := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ s
    · exact Eventually.of_forall fun _ h ↦ (h hi).elim
    · have hpos : 0 < f i x := lt_of_le_of_ne (hxnonneg i) fun he ↦ hi (by simp [s, he.symm])
      have hxmem : x ∈ (f i) ⁻¹' Ioi 0 := hpos
      have hnhood := (isOpen_Ioi.preimage (f i).continuous_of_finiteDimensional).mem_nhds hxmem
      filter_upwards [hnhood] with z hz using fun _ ↦ hz
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨y - x, γ, G, r, hν, hG, hγ, hr, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_ofPred_eq, and_congr_right_iff]
  intro hz
  rw [← hgraph]
  exact ⟨fun h i _ ↦ h i, fun h i ↦ if hi : i ∈ s then h i hi else hball hz i hi⟩

end TauCeti
