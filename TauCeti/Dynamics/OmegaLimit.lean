/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Ultrafilter
import TauCeti.Topology.Continuum

/-!
# Limit sets over a general monoid of times

Let `ϕ : τ → α → β` be a family of maps indexed by times and `f` a filter on the times. Mathlib's
`omegaLimit f ϕ s`, written `ω f ϕ s`, is the set of points approached by `ϕ t x`, `x ∈ s`, along
`f`. For a flow `ϕ : Flow τ α` of a topological additive monoid and a point `x`, the limit set
`ω f ϕ {x}` is the set of cluster points of the trajectory `t ↦ ϕ t x` along `f`; with `f = atTop`
it is the ω-limit set of `x`, and for a flow of a group with `f = atBot` it is the α-limit set.
This file develops the limit set of a point for a flow of an arbitrary topological additive
monoid, with two conditions on `f`, each assumed where it is needed:

* *translation invariance*, `∀ t, Tendsto (t + ·) f f`, under which Mathlib's
  `Flow.isInvariant_omegaLimit` makes limit sets invariant;
* *translation surjectivity*, `∀ t, f ≤ map (t + ·) f`: a set `A` of times belongs to `f` as soon
  as `t + s ∈ A` for `f`-eventually all `s`.

The filters `atTop` on `ℝ`, `ℤ`, `ℕ` and on the nonnegative reals, and `atBot` on `ℝ` and `ℤ`, are
fixed by every translation `(· + t)` of their monoid of times (Mathlib's `Filter.map_add_atTop_eq`
and `Filter.map_add_atTop_eq_nat`, Tau Ceti's `TauCeti.map_add_atBot_eq` and
`TauCeti.map_add_atTop_nonneg_eq`), and so satisfy both conditions. Mathlib's
`omegaLimit_omegaLimit` needs a commutative group of times; for a monoid of times the same statement
holds for every subset of a limit set (`Flow.omegaLimit_subset_of_subset_omegaLimit`).

The results are the compactness of the limit set of a trajectory that eventually lies in a compact
set, the fact that every time map carries such a limit set onto itself, the limit set and the fixed
point of a convergent trajectory, and the connectedness of the limit set when the filter has a
basis of preconnected sets of times, as `atTop` and `atBot` on `ℝ` do. These are the basic
properties of ω-limit sets used in the Poincaré–Bendixson theory of flows on surfaces, where the
limit set of a trajectory confined to a compact set is a nonempty compact connected set on which
the flow acts by surjections.

## Main results

* `TauCeti.omegaLimit_subset_of_isClosed_absorbing`: a limit set lies in every closed set into
  which the maps `ϕ t` eventually carry `s`.
* `TauCeti.isCompact_omegaLimit_of_isCompact_absorbing`: the limit set of a set eventually carried
  into a compact subset of a Hausdorff space is compact.
* `TauCeti.omegaLimit_singleton_eq_of_tendsto`: the limit set of a convergent trajectory along a
  nontrivial filter is its limit.
* `Filter.HasBasis.omegaLimit_eq`: a limit set is the intersection of the closures of the images of
  the sets of a basis of the filter.
* `Flow.omegaLimit_subset_of_subset_omegaLimit`: the limit set of a subset of a limit set lies in
  that limit set.
* `Flow.image_omegaLimit_eq_of_eventually_mem`: for a translation invariant and translation
  surjective filter, every time map carries the limit set of a trajectory that eventually lies in a
  compact set onto itself.
* `Flow.fixed_of_tendsto`: the limit of a convergent trajectory along a translation invariant
  nontrivial filter is a fixed point.
* `Flow.isConnected_omegaLimit_of_hasBasis`: for a nontrivial filter with a basis of preconnected
  sets of times, the limit set of a trajectory that eventually lies in a compact set is connected.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3, Lemmas 6.5, 6.6 and 6.7.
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
    ω f ϕ s = ⋂ (i) (_ : p i), closure (image2 ϕ (u i) s) := by
  refine Subset.antisymm
    (subset_iInter₂ fun i hi ↦ omegaLimit_subset_closure_image2 f ϕ s (hf.mem_of_mem hi))
    (subset_iInter₂ fun v hv ↦ ?_)
  obtain ⟨i, hi, hiv⟩ := hf.mem_iff.1 hv
  exact (iInter₂_subset i hi).trans (closure_mono (image2_subset_right hiv))

end Filter.HasBasis

namespace Flow

variable {τ : Type*} [TopologicalSpace τ] [AddMonoid τ] {α : Type*} [TopologicalSpace α]
  {ϕ : Flow τ α} {f : Filter τ} {x : α} {K : Set α}

/-- **Limit sets of subsets of a limit set.** For a translation invariant filter, the limit set of
any subset `A` of the limit set `ω f ϕ s` lies in `ω f ϕ s`; in particular so does the limit set of
each of its points. Mathlib's `Flow.omegaLimit_omegaLimit` is the case `A = ω f ϕ s` for a
commutative group of times. -/
theorem omegaLimit_subset_of_subset_omegaLimit (hf : ∀ t, Tendsto (t + ·) f f) {s A : Set α}
    (hA : A ⊆ ω f ϕ s) : ω f ϕ A ⊆ ω f ϕ s :=
  TauCeti.omegaLimit_subset_of_isClosed_absorbing (isClosed_omegaLimit f ϕ s)
    (Eventually.of_forall fun t ↦ (isInvariant_omegaLimit f ϕ s hf t).mono_left hA)

/-- **Time maps carry a limit set onto itself.** Let `f` be translation invariant and translation
surjective, and let the trajectory of `x` eventually lie in a compact subset of a Hausdorff space.
Then every time map `ϕ t` carries the limit set of `x` onto itself. For a commutative group of
times this also follows from Mathlib's `Flow.isInvariant_iff_image_eq`; the point is that it holds
for a monoid of times, such as the nonnegative reals of a semiflow or the natural numbers of the
iterates of a map. -/
theorem image_omegaLimit_eq_of_eventually_mem [T2Space α] (hK : IsCompact K)
    (hx : ∀ᶠ t in f, ϕ t x ∈ K) (hf : ∀ t, Tendsto (t + ·) f f)
    (hsurj : ∀ t, f ≤ map (t + ·) f) (t : τ) : ϕ t '' ω f ϕ {x} = ω f ϕ {x} := by
  refine Subset.antisymm (isInvariant_omegaLimit f ϕ {x} hf t).image_subset fun y hy ↦ ?_
  rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hy
  -- Since `f ≤ map (t + ·) f`, the point `y` is a cluster point of `s ↦ ϕ t (ϕ s x)`.
  have hy' : MapClusterPt y f fun s ↦ ϕ t (ϕ s x) := by
    simpa only [Function.comp_def, ϕ.map_add] using mapClusterPt_comp.2 (hy.mono (hsurj t))
  -- Along an ultrafilter witnessing this, the trajectory converges in `K`, to a limit point `z`.
  obtain ⟨U, hUf, hU⟩ := mapClusterPt_iff_ultrafilter.1 hy'
  obtain ⟨z, -, hz⟩ := hK.ultrafilter_le_nhds (U.map fun s ↦ ϕ s x)
    (by rw [Ultrafilter.coe_map]; exact le_principal_iff.2 (hUf hx))
  refine ⟨z, (mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x z).2
    (mapClusterPt_iff_ultrafilter.2 ⟨U, hUf, hz⟩), ?_⟩
  exact tendsto_nhds_unique (((ϕ.continuous_toFun t).tendsto z).comp hz) hU

/-- **The limit of a convergent trajectory is a fixed point.** If `ϕ t x` converges to `p` along a
nontrivial translation invariant filter in a Hausdorff space, then every time map fixes `p`. -/
theorem fixed_of_tendsto [T2Space α] [f.NeBot] (hf : ∀ t, Tendsto (t + ·) f f) {p : α}
    (h : Tendsto (fun t ↦ ϕ t x) f (𝓝 p)) (t : τ) : ϕ t p = p := by
  have hω := TauCeti.omegaLimit_singleton_eq_of_tendsto h
  simpa [hω] using isInvariant_omegaLimit f ϕ {x} hf t (hω ▸ mem_singleton p)

/-- **Connectedness of limit sets.** Let `f` be a nontrivial filter on the times with a basis of
preconnected sets, as `atTop` and `atBot` on `ℝ` have. If the trajectory of `x` eventually lies in
a compact subset of a Hausdorff space, its limit set is connected. -/
theorem isConnected_omegaLimit_of_hasBasis [T2Space α] [f.NeBot] (hK : IsCompact K)
    (hx : ∀ᶠ t in f, ϕ t x ∈ K) {ι : Type*} {p : ι → Prop} {u : ι → Set τ}
    (hf : f.HasBasis p u) (hu : ∀ i, p i → IsPreconnected (u i)) :
    IsConnected (ω f ϕ {x}) := by
  set E := {t | ϕ t x ∈ K}
  have hcl : ∀ v ⊆ E, closure ((fun t ↦ ϕ t x) '' v) ⊆ K := fun v hv ↦
    closure_minimal (image_subset_iff.2 hv) hK.isClosed
  refine ⟨nonempty_omegaLimit_of_isCompact_absorbing f ϕ {x} hK
    ⟨E, hx, by simpa only [image2_singleton_right] using hcl E Subset.rfl⟩ (singleton_nonempty x),
    ?_⟩
  -- Intersect over the basis sets inside `E`: a directed family of compact preconnected sets.
  have hf' : f.HasBasis (fun i ↦ p i ∧ u i ⊆ E) u := hf.restrict_subset hx
  have : Nonempty {i // p i ∧ u i ⊆ E} := let ⟨i, hi⟩ := hf'.ex_mem; ⟨⟨i, hi⟩⟩
  have hω : ω f ϕ {x} = ⋂ i : {i // p i ∧ u i ⊆ E}, closure ((fun t ↦ ϕ t x) '' u i) := by
    ext
    simp [hf'.omegaLimit_eq, image2_singleton_right]
  rw [hω]
  refine TauCeti.isPreconnected_iInter_of_directed (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_)
  · obtain ⟨k, hk, hkij⟩ :=
      hf'.mem_iff.1 (inter_mem (hf'.mem_of_mem i.property) (hf'.mem_of_mem j.property))
    exact ⟨⟨k, hk⟩, closure_mono (image_mono (hkij.trans inter_subset_left)),
      closure_mono (image_mono (hkij.trans inter_subset_right))⟩
  · exact hK.of_isClosed_subset isClosed_closure (hcl _ i.property.2)
  · exact ((hu _ i.property.1).image _ (continuous_id.flow ϕ continuous_const).continuousOn).closure

end Flow
