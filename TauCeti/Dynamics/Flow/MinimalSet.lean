/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit

/-!
# Minimal closed invariant sets

A *minimal set* of a family of maps `ϕ : τ → X → X` is a nonempty closed invariant set which
contains no smaller one. In this file it is expressed with Mathlib's `Minimal`, as
`Minimal (fun S ↦ IsClosed S ∧ S.Nonempty ∧ IsInvariant ϕ S) M`.

## Main results

* `IsCompact.exists_minimal_isInvariant`: a nonempty compact invariant set of a Hausdorff space
  contains a minimal set.
* `Flow.mapClusterPt_of_minimal`: every point of a compact minimal set of a flow is recurrent, that
  is, a cluster point of its own orbit along every nontrivial translation-invariant filter of times,
  such as `atTop` and `atBot` for a flow of `ℝ`.

## References

* G. D. Birkhoff, *Dynamical systems*, AMS Colloquium Publications 9, 1927, Chapter VII.
-/

public section

open Set Filter

/-- A nonempty compact set which is invariant under a family of self-maps of a Hausdorff space
contains a minimal nonempty closed invariant set. -/
theorem IsCompact.exists_minimal_isInvariant {τ X : Type*} [TopologicalSpace X] [T2Space X]
    {ϕ : τ → X → X} {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (hinv : IsInvariant ϕ K) :
    ∃ M ⊆ K, Minimal (fun S ↦ IsClosed S ∧ S.Nonempty ∧ IsInvariant ϕ S) M := by
  -- Zorn's lemma for the nonempty closed invariant subsets of `K`.
  have H : ∀ c ⊆ {S | S ⊆ K ∧ IsClosed S ∧ S.Nonempty ∧ IsInvariant ϕ S},
      IsChain (· ⊆ ·) c → c.Nonempty →
        ∃ lb ∈ {S | S ⊆ K ∧ IsClosed S ∧ S.Nonempty ∧ IsInvariant ϕ S}, ∀ S ∈ c, lb ⊆ S := by
    intro c hc hchain hcne
    have := hcne.to_subtype
    obtain ⟨S₀, hS₀⟩ := hcne
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hS₀).trans (hc hS₀).1,
      isClosed_sInter fun S hS ↦ (hc hS).2.1, ?_, fun t x hx S hS ↦ (hc hS).2.2.2 t (hx S hS)⟩,
      fun S hS ↦ sInter_subset_of_mem hS⟩
    exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (fun S hS T hT ↦ (hchain.total hS hT).elim (fun h ↦ ⟨S, hS, Subset.rfl, h⟩)
        fun h ↦ ⟨T, hT, h, Subset.rfl⟩) (fun S hS ↦ (hc hS).2.2.1)
      (fun S hS ↦ hK.of_isClosed_subset (hc hS).2.1 (hc hS).1) fun S hS ↦ (hc hS).2.1
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty _ H K ⟨Subset.rfl, hK.isClosed, hne, hinv⟩
  exact ⟨M, hMK, hM.prop.2, fun S hS hSM ↦ hM.le_of_le ⟨hSM.trans hMK, hS⟩ hSM⟩

/-- Every point of a compact minimal set of a flow is recurrent: it is a cluster point of its own
orbit, along every nontrivial filter of times which is invariant under translations. -/
theorem Flow.mapClusterPt_of_minimal {τ X : Type*} [AddMonoid τ] [TopologicalSpace τ]
    [TopologicalSpace X] {φ : Flow τ X} {f : Filter τ} [NeBot f]
    (hf : ∀ t, Tendsto (t + ·) f f) {M : Set X} (hMc : IsCompact M)
    (hM : Minimal (fun S ↦ IsClosed S ∧ S.Nonempty ∧ IsInvariant φ S) M) {p : X} (hp : p ∈ M) :
    MapClusterPt p f fun t ↦ φ t p := by
  rw [← mem_omegaLimit_singleton_iff_mapClusterPt]
  have hcl : closure (image2 φ univ {p}) ⊆ M := closure_minimal
    (by rintro _ ⟨t, -, _, rfl, rfl⟩; exact hM.prop.2.2 t hp) hM.prop.1
  refine hM.le_of_le ⟨isClosed_omegaLimit _ _ _, ?_, φ.isInvariant_omegaLimit _ _ hf⟩
    ((omegaLimit_subset_closure_image2 (f := f) φ {p} univ_mem).trans hcl) hp
  exact nonempty_omegaLimit_of_isCompact_absorbing _ _ _ hMc ⟨univ, univ_mem, hcl⟩
    (singleton_nonempty p)
