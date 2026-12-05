/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Topology.MapClusterPt

/-!
# ω-limit sets of flows and maximal invariant subsets

Let `ϕ` be a flow of an additive monoid `τ`, `f` a filter on `τ` invariant under translations
(such as `atTop` for `τ = ℝ`) and `P` a closed set. The ω-limit set with respect to `f` of any set
whose images under `ϕ t` lie in `P` for `f`-eventually all `t` is contained in the maximal
invariant subset `Inv(P) = {x | ∀ t, ϕ t x ∈ P}`
(`Flow.omegaLimit_subset_setOf_forall_apply_mem`). When `P` is compact and the space is
Hausdorff, Mathlib's ω-limit absorption theorem then shows that such a set is eventually carried
into every open neighbourhood of `Inv(P)` (`Flow.eventually_mapsTo_of_isCompact_of_isOpen`).

## Main results

* `TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto`: the ω-limit set of a convergent
  trajectory is the singleton of its limit.
* `TauCeti.isCompact_omegaLimit_of_eventually_mem`: the ω-limit set of a trajectory that is
  eventually in a compact subset `K` of a Hausdorff space is a compact subset of `K`, nonempty for a
  nontrivial filter, and the trajectory is eventually in each of its open neighbourhoods.
* `Flow.isFixedPt_of_tendsto_of_tendsto_add`: the limit of a convergent trajectory is fixed by
  each time map whose left translation tends to the time filter along itself.

`TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto` and
`Flow.isFixedPt_of_tendsto_of_tendsto_add` use the cluster-point characterizations in
`TauCeti.Topology.MapClusterPt`.

* `Flow.isConnected_omegaLimit_of_hasBasis`: the ω-limit set of an eventually compactly confined
  orbit in a Hausdorff space is connected along a nontrivial time filter with a preconnected basis.
* `Flow.image_omegaLimit_eq_of_eventually_mem`: a time map is onto the limit set of an eventually
  compactly confined orbit when translation by that time preserves the time filter.

* `Flow.isClosed_setOf_forall_apply_mem`: the maximal invariant subset of a closed set is closed.
* `Flow.isInvariant_setOf_forall_apply_mem`, `Flow.setOf_forall_apply_mem_subset`: the maximal
  invariant subset of `P` is invariant and contained in `P`.
* `Flow.omegaLimit_subset_setOf_forall_apply_mem`: ω-limit sets of sets eventually mapped into a
  closed set `P` lie in the maximal invariant subset of `P`.
* `Flow.eventually_mapsTo_of_isCompact_of_isOpen`: for compact `P`, such sets are eventually
  carried into every open neighbourhood of the maximal invariant subset of `P`.
-/

public section

open Filter Set Topology
open scoped omegaLimit

/-- If the trajectory of `x` converges to `p` along a nontrivial filter in a Hausdorff space,
its ω-limit set is exactly `{p}`. -/
theorem TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto {τ α β : Type*}
    [TopologicalSpace β] [T2Space β] (ϕ : τ → α → β) {f : Filter τ} [NeBot f] {x : α} {p : β}
    (h : Tendsto (fun t ↦ ϕ t x) f (𝓝 p)) : ω f ϕ {x} = {p} := by
  calc
    ω f ϕ {x} = {q | MapClusterPt q f (fun t ↦ ϕ t x)} :=
      Set.ext fun q ↦ mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x q
    _ = {p} := h.setOf_mapClusterPt_eq_singleton

/-- **ω-limit sets of eventually compact trajectories.** If `ϕ t x` lies in a compact subset `K`
of a Hausdorff space for `f`-eventually all `t`, then the ω-limit set of `x` is a compact subset
of `K`, nonempty when `f` is nontrivial, and the trajectory is eventually in every open set
containing it. See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Lemma 6.7, for
flows of vector fields. -/
theorem TauCeti.isCompact_omegaLimit_of_eventually_mem {τ α β : Type*} [TopologicalSpace β]
    [T2Space β] (ϕ : τ → α → β) (f : Filter τ) (x : α) {K : Set β} (hK : IsCompact K)
    (hx : ∀ᶠ t in f, ϕ t x ∈ K) :
    IsCompact (ω f ϕ {x}) ∧ ω f ϕ {x} ⊆ K ∧ (f.NeBot → (ω f ϕ {x}).Nonempty) ∧
      ∀ U : Set β, IsOpen U → ω f ϕ {x} ⊆ U → ∀ᶠ t in f, ϕ t x ∈ U := by
  have hL : ω f ϕ {x} ⊆ K := fun y hy ↦
    hK.isClosed.mem_of_mapClusterPt ((mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x y).mp hy) hx
  refine ⟨hK.of_isClosed_subset (isClosed_omegaLimit _ _ _) hL, hL, fun _ ↦ ?_, fun U hU hLU ↦ ?_⟩
  · obtain ⟨y, -, hy⟩ := hK.exists_mapClusterPt (u := fun t ↦ ϕ t x) (le_principal_iff.mpr hx)
    exact ⟨y, (mem_omegaLimit_singleton_iff_mapClusterPt f ϕ x y).mpr hy⟩
  · exact (eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset _ _ _ hK
      (hx.mono fun _ ht ↦ mapsTo_singleton.mpr ht) hU hLU).mono fun _ ht ↦ mapsTo_singleton.mp ht

namespace Flow

/-- If left translation by `t` preserves the time filter, then the time-`t` map takes the
limit set of an eventually compactly confined orbit in a Hausdorff space onto itself.
The two filter inequalities express preservation of the filter in each direction. -/
theorem image_omegaLimit_eq_of_eventually_mem {τ X : Type*} [TopologicalSpace τ]
    [AddZero τ] [TopologicalSpace X] [T2Space X] (φ : Flow τ X)
    {f : Filter τ} {x : X} {K : Set X} {t : τ} (hK : IsCompact K)
    (hx : ∀ᶠ s in f, φ s x ∈ K) (hinv : Tendsto (t + ·) f f) (hsurj : f ≤ map (t + ·) f) :
    φ t '' omegaLimit f φ {x} = omegaLimit f φ {x} := by
  let u : τ → X := fun s ↦ φ s x
  have hc := φ.continuous_toFun t
  have hcomp : φ t ∘ u = u ∘ (t + ·) := funext fun s ↦ (φ.map_add t s x).symm
  have htranslate (y : X) :
      MapClusterPt y f (φ t ∘ u) ↔ MapClusterPt y (map (t + ·) f) u := by
    rw [hcomp, mapClusterPt_comp]
  ext y
  rw [mem_omegaLimit_singleton_iff_mapClusterPt]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_omegaLimit_singleton_iff_mapClusterPt] at hz
    exact ((htranslate _).mp (hz.continuousAt_comp hc.continuousAt)).mono hinv
  · intro hy
    have hy' := (htranslate y).mpr (hy.mono hsurj)
    obtain ⟨z, _, hz, rfl⟩ := hK.exists_mapClusterPt_of_comp hx hc.continuousOn hy'
    exact ⟨z, (mem_omegaLimit_singleton_iff_mapClusterPt f φ x z).mpr hz, rfl⟩

/-- If the trajectory of `x` converges to `p` along the nontrivial filter `f` in a Hausdorff
space, then `p` is fixed by the time map at `t` whenever left translation by `t` tends to
`f` along `f`. -/
theorem isFixedPt_of_tendsto_of_tendsto_add {τ X : Type*}
    [TopologicalSpace τ] [AddZero τ] [TopologicalSpace X] [T2Space X]
    (ϕ : Flow τ X) {f : Filter τ} [NeBot f] {x p : X}
    (h : Tendsto (fun s ↦ ϕ s x) f (𝓝 p)) {t : τ} (ht : Tendsto (t + ·) f f) :
    Function.IsFixedPt (ϕ t) p := by
  have hc : ContinuousAt (ϕ t) p := (ϕ.continuous_toFun t).continuousAt
  have hshift : MapClusterPt (ϕ t p) f (fun s ↦ ϕ (t + s) x) := by
    simp only [ϕ.map_add]
    exact h.mapClusterPt.continuousAt_comp hc
  exact h.mapClusterPt_iff_eq.mp (hshift.of_comp ht)

/-- The `omegaLimit` of an orbit in a Hausdorff phase space is connected if the nontrivial time
filter has a preconnected basis and the orbit is eventually contained in a compact set.
For compactly confined forward orbits in Euclidean space, see Teschl,
*Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140,
2012, Lemma 6.6. -/
theorem isConnected_omegaLimit_of_hasBasis {τ X ι : Type*} [TopologicalSpace τ]
    [AddZero τ] [TopologicalSpace X] [T2Space X] (φ : Flow τ X) {f : Filter τ} [NeBot f]
    {p : ι → Prop} {s : ι → Set τ} {x : X} {K : Set X}
    (hb : f.HasBasis p s) (hp : ∀ i, p i → IsPreconnected (s i))
    (hK : IsCompact K) (h : ∀ᶠ t in f, φ t x ∈ K) :
    IsConnected (omegaLimit f φ {x}) := by
  have horbit : Continuous (fun t ↦ φ t x) := φ.continuous continuous_id continuous_const
  have heq : omegaLimit f φ {x} = {y | MapClusterPt y f fun t ↦ φ t x} := by
    ext y
    exact mem_omegaLimit_singleton_iff_mapClusterPt (f := f) (ϕ := φ) x y
  rw [heq]
  exact hb.isConnected_setOf_mapClusterPt hp (fun _ _ ↦ horbit.continuousOn) hK h

variable {τ : Type*} [TopologicalSpace τ] [AddMonoid τ] {α : Type*} [TopologicalSpace α]
  {ϕ : Flow τ α} {f : Filter τ} {P s : Set α}

/-- The maximal invariant subset `{x | ∀ t, ϕ t x ∈ P}` of a closed set `P` is closed. -/
theorem isClosed_setOf_forall_apply_mem (hP : IsClosed P) : IsClosed {x | ∀ t, ϕ t x ∈ P} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun t ↦ hP.preimage (ϕ.continuous_toFun t)

/-- The maximal invariant subset `{x | ∀ t, ϕ t x ∈ P}` of `P` is invariant under the flow. -/
theorem isInvariant_setOf_forall_apply_mem : IsInvariant ϕ {x | ∀ t, ϕ t x ∈ P} :=
  fun t x hx s ↦ by
    rw [← map_add]
    exact hx (s + t)

/-- The maximal invariant subset `{x | ∀ t, ϕ t x ∈ P}` of `P` is contained in `P`. -/
theorem setOf_forall_apply_mem_subset : {x | ∀ t, ϕ t x ∈ P} ⊆ P :=
  fun x hx ↦ by simpa using hx 0

/-- The ω-limit set, with respect to a translation-invariant filter `f`, of a set whose images
eventually lie in a closed set `P` is contained in the maximal invariant subset of `P`, the set of
points whose whole orbit lies in `P`. -/
theorem omegaLimit_subset_setOf_forall_apply_mem (hf : ∀ t, Tendsto (t + ·) f f)
    (hP : IsClosed P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) : ω f ϕ s ⊆ {x | ∀ t, ϕ t x ∈ P} := by
  have hω : ω f ϕ s ⊆ P :=
    (omegaLimit_subset_closure_image2 _ _ _ hs).trans
      (closure_minimal (image2_subset_iff.2 fun _ ht _ hx ↦ ht hx) hP)
  exact fun y hy t ↦ hω (isInvariant_omegaLimit f ϕ s hf t hy)

/-- **Attraction to the maximal invariant subset.** If `P` is compact in a Hausdorff space and `f`
is a translation-invariant filter, a set whose images eventually lie in `P` is eventually carried
by the flow into every open neighbourhood of the maximal invariant subset of `P`. -/
theorem eventually_mapsTo_of_isCompact_of_isOpen [T2Space α] (hf : ∀ t, Tendsto (t + ·) f f)
    (hP : IsCompact P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) {U : Set α} (hU : IsOpen U)
    (hPU : {x | ∀ t, ϕ t x ∈ P} ⊆ U) : ∀ᶠ t in f, MapsTo (ϕ t) s U :=
  eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset _ _ _ hP hs hU
    ((omegaLimit_subset_setOf_forall_apply_mem hf hP.isClosed hs).trans hPU)

end Flow
