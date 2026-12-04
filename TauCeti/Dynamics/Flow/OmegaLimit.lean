/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.OmegaLimit
public import TauCeti.Topology.MapClusterPt
import Mathlib.Topology.Ultrafilter
import TauCeti.Dynamics.OmegaLimit

/-!
# ω-limit sets of flows and maximal invariant subsets

Let `ϕ` be a flow of an additive monoid `τ`, `f` a filter on `τ` invariant under translations
(such as `atTop` for `τ = ℝ`) and `P` a closed set. The ω-limit set with respect to `f` of any set
whose images under `ϕ t` lie in `P` for `f`-eventually all `t` is contained in the maximal
invariant subset `Inv(P) = {x | ∀ t, ϕ t x ∈ P}`
(`Flow.omegaLimit_subset_setOf_forall_apply_mem`). When `P` is compact and the space is
Hausdorff, Mathlib's ω-limit absorption theorem then shows that such a set is eventually carried
into every open neighbourhood of `Inv(P)` (`Flow.eventually_mapsTo_of_isCompact_of_isOpen`).

For a point `x`, the limit set `ω f ϕ {x}` is the set of cluster points of the trajectory
`t ↦ ϕ t x` along `f`; with `f = atTop` it is the ω-limit set of `x`, and for a flow of a group with
`f = atBot` it is the α-limit set. The second part of the file develops the limit set of a point for
a flow of an arbitrary topological additive monoid, with two conditions on `f`, each assumed where
it is needed:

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

These results, with the compactness of limit sets in `TauCeti/Dynamics/OmegaLimit.lean`, are the
basic properties of ω-limit sets used in the Poincaré–Bendixson theory of flows on surfaces, where
the limit set of a trajectory confined to a compact set is a nonempty compact connected set on
which the flow acts by surjections.

## Main results

* `Flow.isFixedPt_of_tendsto_of_tendsto_add`: the limit of a convergent trajectory is fixed by
  each time map whose left translation tends to the time filter along itself. It uses the
  cluster-point characterizations in `TauCeti.Topology.MapClusterPt`; the limit set of a convergent
  trajectory, `TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto`, is in
  `TauCeti/Dynamics/OmegaLimit.lean`.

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
* `Flow.omegaLimit_subset_of_subset_omegaLimit`: the limit set of a subset of a limit set lies in
  that limit set.
* `Flow.image_omegaLimit_eq_of_eventually_mem`: for a translation invariant and translation
  surjective filter, every time map carries the limit set of a trajectory that eventually lies in a
  compact set onto itself.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.3, Lemmas 6.5, 6.6 and 6.7.
-/

public section

open Filter Set Topology
open scoped omegaLimit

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
  {ϕ : Flow τ α} {f : Filter τ} {P s : Set α} {x : α} {K : Set α}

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
    (hP : IsClosed P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) : ω f ϕ s ⊆ {x | ∀ t, ϕ t x ∈ P} :=
  fun _ hy t ↦ TauCeti.omegaLimit_subset_of_isClosed_absorbing hP hs
    (isInvariant_omegaLimit f ϕ s hf t hy)

/-- **Attraction to the maximal invariant subset.** If `P` is compact in a Hausdorff space and `f`
is a translation-invariant filter, a set whose images eventually lie in `P` is eventually carried
by the flow into every open neighbourhood of the maximal invariant subset of `P`. -/
theorem eventually_mapsTo_of_isCompact_of_isOpen [T2Space α] (hf : ∀ t, Tendsto (t + ·) f f)
    (hP : IsCompact P) (hs : ∀ᶠ t in f, MapsTo (ϕ t) s P) {U : Set α} (hU : IsOpen U)
    (hPU : {x | ∀ t, ϕ t x ∈ P} ⊆ U) : ∀ᶠ t in f, MapsTo (ϕ t) s U :=
  eventually_mapsTo_of_isCompact_absorbing_of_isOpen_of_omegaLimit_subset _ _ _ hP hs hU
    ((omegaLimit_subset_setOf_forall_apply_mem hf hP.isClosed hs).trans hPU)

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

end Flow
