/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit

/-!
# Limit sets of a family of maps

Let `ϕ : τ → α → β` be a family of maps indexed by times and `f` a filter on the times. Mathlib's
`omegaLimit f ϕ s`, written `ω f ϕ s`, is the set of points approached by `ϕ t x`, `x ∈ s`, along
`f`. This file adds the basic facts about these limit sets that need no structure on the times: a
limit set lies in every closed set into which `s` is eventually carried, and so is compact when
that set is compact; the limit set of a convergent trajectory is its limit; and a limit set is the
intersection over a basis of the filter. The limit sets of a point of a flow over a general monoid
of times are in `TauCeti/Dynamics/Flow/OmegaLimit.lean`.

## Main results

* `TauCeti.omegaLimit_subset_of_isClosed_absorbing`: a limit set lies in every closed set into
  which the maps `ϕ t` eventually carry `s`.
* `TauCeti.isCompact_omegaLimit_of_isCompact_absorbing`: the limit set of a set eventually carried
  into a compact subset of a Hausdorff space is compact.
* `TauCeti.omegaLimit_singleton_eq_of_tendsto`: the limit set of a convergent trajectory along a
  nontrivial filter is its limit.
* `Filter.HasBasis.omegaLimit_eq`: a limit set is the intersection of the closures of the images of
  the sets of a basis of the filter.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3.
-/

public section

open Filter Set Topology
open scoped omegaLimit

namespace TauCeti

variable {τ α β : Type*} [TopologicalSpace β] {f : Filter τ} {ϕ : τ → α → β} {s : Set α}
  {c : Set β}

/-- The limit set of a set `s` that the maps `ϕ t` eventually carry into a closed set `c` lies in
`c`. -/
theorem omegaLimit_subset_of_isClosed_absorbing (hc : IsClosed c)
    (hs : ∀ᶠ t in f, MapsTo (ϕ t) s c) : ω f ϕ s ⊆ c :=
  (omegaLimit_subset_closure_image2 f ϕ s hs).trans
    (closure_minimal (image2_subset_iff.2 fun _ ht _ hx ↦ ht hx) hc)

/-- The limit set of a set `s` that the maps `ϕ t` eventually carry into a compact subset `c` of a
Hausdorff space is compact. It lies in `c` by `TauCeti.omegaLimit_subset_of_isClosed_absorbing`; it
is nonempty for a nontrivial filter and nonempty `s` by Mathlib's
`nonempty_omegaLimit_of_isCompact_absorbing`, and it attracts `s` by Mathlib's
`eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset`. -/
theorem isCompact_omegaLimit_of_isCompact_absorbing [T2Space β] (hc : IsCompact c)
    (hs : ∀ᶠ t in f, MapsTo (ϕ t) s c) : IsCompact (ω f ϕ s) :=
  hc.of_isClosed_subset (isClosed_omegaLimit f ϕ s)
    (omegaLimit_subset_of_isClosed_absorbing hc.isClosed hs)

/-- **The limit set of a convergent trajectory.** If `ϕ t x` converges to `p` along a nontrivial
filter in a Hausdorff space, the limit set of `x` is `{p}`. -/
theorem omegaLimit_singleton_eq_of_tendsto [T2Space β] [f.NeBot] {x : α} {p : β}
    (h : Tendsto (fun t ↦ ϕ t x) f (𝓝 p)) : ω f ϕ {x} = {p} := by
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mem_singleton_iff]
  exact ⟨fun hy ↦ eq_of_nhds_neBot (ClusterPt.mono hy h), fun hy ↦ hy ▸ h.mapClusterPt⟩

end TauCeti

namespace Filter.HasBasis

variable {τ α β : Type*} [TopologicalSpace β] {f : Filter τ} {ι : Sort*} {p : ι → Prop}
  {u : ι → Set τ}

/-- A limit set is the intersection, over the sets `u i` of a basis of the filter, of the closures
of the sets of points `ϕ t x` with `t ∈ u i` and `x ∈ s`. This refines Mathlib's
`omegaLimit_def`, in which the intersection runs over all sets of the filter. -/
theorem omegaLimit_eq (hf : f.HasBasis p u) (ϕ : τ → α → β) (s : Set α) :
    ω f ϕ s = ⋂ (i) (_ : p i), closure (image2 ϕ (u i) s) :=
  hf.biInter_mem fun _ _ h ↦ closure_mono (image2_subset_right h)

end Filter.HasBasis
