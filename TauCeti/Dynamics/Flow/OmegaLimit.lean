/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.Algebra.Ring.Real
public import TauCeti.Topology.MapClusterPt
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Order.Filter.AtTopBot.Map
import TauCeti.Algebra.Order.Monoid.Submonoid
import TauCeti.Dynamics.OmegaLimit
import TauCeti.Dynamics.Flow.Basic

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
`TauCeti.map_add_atTop_nonneg_eq`), and so satisfy both conditions.
`Flow.omegaLimit_subset_of_subset_omegaLimit` allows the two limit sets in Mathlib's
`Flow.omegaLimit_omegaLimit` inclusion to use different time filters, even for a monoid of times.

These results, with the compactness of limit sets in `TauCeti/Dynamics/OmegaLimit.lean`, are the
basic properties of ω-limit sets used in the Poincaré–Bendixson theory of flows on surfaces, where
the limit set of a trajectory confined to a compact set is a nonempty compact connected set on
which the flow acts by surjections.

## Main results

* `Flow.isFixedPt_of_tendsto_of_tendsto_add`: the limit of a convergent trajectory is fixed by
  each time map whose left translation tends to the time filter along itself. It uses the
  cluster-point characterizations in `TauCeti.Topology.MapClusterPt`; the limit set of a convergent
  trajectory, `TauCeti.omegaLimit_singleton_eq_singleton_of_tendsto`, and the compactness of the
  limit set of an eventually compactly confined trajectory,
  `TauCeti.isCompact_omegaLimit_of_eventually_mem`, are in `TauCeti/Dynamics/OmegaLimit.lean`.

* `Flow.isConnected_omegaLimit_of_hasBasis`: the ω-limit set of an eventually compactly confined
  orbit in a Hausdorff space is connected along a nontrivial time filter with a preconnected basis.
* `Flow.image_omegaLimit_eq_of_eventually_mem`: a time map is onto the limit set of an eventually
  compactly confined orbit when translation by that time preserves the time filter.

* `Flow.isClosed_setOf_forall_apply_mem`: the maximal invariant subset of a closed set is closed.
* `Flow.isInvariant_setOf_forall_apply_mem`, `Flow.setOf_forall_apply_mem_subset`: the maximal
  invariant subset of `P` is invariant and contained in `P`.
* `Flow.setOf_forall_apply_mem_eq_biInter_image_neg`: the maximal invariant subset of a
  backward-invariant set is the intersection of its backward images over nonnegative times.
* `Flow.omegaLimit_subset_setOf_forall_apply_mem`: ω-limit sets of sets eventually mapped into a
  closed set `P` lie in the maximal invariant subset of `P`.
* `Flow.eventually_mapsTo_of_isCompact_of_isOpen`: for compact `P`, such sets are eventually
  carried into every open neighbourhood of the maximal invariant subset of `P`.
* `Flow.omegaLimit_subset_of_subset_omegaLimit`: the limit set of a subset of `ω f ϕ s` along any
  filter lies in `ω f ϕ s` if `f` is translation invariant.
* `Flow.omegaLimit_atBot_subset_omegaLimit_atTop_of_mem_omegaLimit`: if the time group has a
  left-translation-invariant preorder, the α-limit set of any point in the ω-limit set of `x`
  lies in the ω-limit set of `x`.
* `Flow.orbit_eq_of_apply_eq_self`: every point of the forward orbit of a point that returns to
  itself at a positive time has the same forward orbit.
* `Flow.isCompact_orbit_of_apply_eq_self`: the forward orbit of a point of a semiflow, a flow by
  the nonnegative reals, that returns to itself at a positive time is compact.
* `Flow.omegaLimit_subset_orbit_of_apply_eq`: if the forward orbit of `x` under a semiflow on a
  Hausdorff space passes through the same point at two different times, the ω-limit set of `x`
  lies in that orbit.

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

/-- The maximal invariant subset of a backward-invariant set is the intersection of its
backward images over all nonnegative times. -/
theorem setOf_forall_apply_mem_eq_biInter_image_neg
    {σ X : Type*} [TopologicalSpace σ] [TopologicalSpace X] [AddGroup σ]
    [Preorder σ] [AddRightMono σ] [IsDirectedOrder σ] (ϕ : Flow σ X) {W : Set X}
    (hW : IsForwardInvariant (fun t ↦ ϕ (-t)) W) :
    {x | ∀ t : σ, ϕ t x ∈ W} = ⋂ (t : σ) (_ : 0 ≤ t), ϕ (-t) '' W := by
  ext x
  simp only [mem_ofPred_eq, Flow.image_eq_preimage_symm, neg_neg, mem_iInter, mem_preimage]
  refine ⟨fun hx t _ ↦ hx t, fun hx s ↦ ?_⟩
  obtain ⟨t, ht, hst⟩ := exists_ge_ge (0 : σ) s
  exact ϕ.apply_mem_of_le_of_apply_mem hW hst (hx t ht)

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

/-- If the time filter `f` is translation invariant, the limit set of any subset `A` of
`ω f ϕ s` along any filter `g` is contained in `ω f ϕ s`. -/
theorem omegaLimit_subset_of_subset_omegaLimit {g : Filter τ} (hf : ∀ t, Tendsto (t + ·) f f)
    {A : Set α} (hA : A ⊆ ω f ϕ s) : ω g ϕ A ⊆ ω f ϕ s := by
  have hInv : IsInvariant ϕ (ω f ϕ s) := isInvariant_omegaLimit f ϕ s hf
  exact TauCeti.omegaLimit_subset_of_isClosed_absorbing (isClosed_omegaLimit f ϕ s)
    (Eventually.of_forall fun t ↦ (hInv t).mono_left hA)

/-- For a flow `ϕ` whose time group has a left-translation-invariant preorder, if `y` is in the
ω-limit set of `x`, then the α-limit set of `y` is contained in the ω-limit set of `x`. -/
theorem omegaLimit_atBot_subset_omegaLimit_atTop_of_mem_omegaLimit {T : Type*}
    [TopologicalSpace T] [AddGroup T] [Preorder T] [AddLeftMono T]
    {ϕ : Flow T α} {x y : α}
    (hy : y ∈ ω atTop ϕ {x}) : ω atBot ϕ {y} ⊆ ω atTop ϕ {x} := by
  have hA : {y} ⊆ ω atTop ϕ {x} := singleton_subset_iff.mpr hy
  exact omegaLimit_subset_of_subset_omegaLimit
    (fun t ↦ (OrderIso.addLeft t).tendsto_atTop) hA

/-! ### Semiflows

A semiflow is a flow by the nonnegative reals `AddSubmonoid.nonneg ℝ`; for it, `orbit ϕ x` is the
forward orbit of `x`. -/

/-- If `ϕ L x = x` for a positive time `L`, every point of the forward orbit of `x` has the same
forward orbit as `x`. -/
theorem orbit_eq_of_apply_eq_self {T : Type*} [TopologicalSpace T] [AddCommMonoid T]
    [PartialOrder T] [Archimedean T] [ExistsAddOfLE T] {ϕ : Flow T α} {x y : α} {L : T}
    (hL : 0 < L) (hx : ϕ L x = x) (hy : y ∈ orbit ϕ x) : orbit ϕ y = orbit ϕ x := by
  obtain ⟨s, rfl⟩ := ϕ.mem_orbit_iff.1 hy
  -- A multiple of `L` exceeds `s`, so `x` is on the forward orbit of `ϕ s x`.
  obtain ⟨n, hn⟩ := Archimedean.arch s hL
  obtain ⟨r, hr⟩ := exists_add_of_le hn
  have hrx : ϕ r (ϕ s x) = x := by
    rw [← map_add, add_comm, ← hr, map_nsmul]
    exact Function.IsFixedPt.iterate hx n
  refine Subset.antisymm ?_ ?_ <;> rintro z hz <;> obtain ⟨t, rfl⟩ := ϕ.mem_orbit_iff.1 hz
  · exact ϕ.mem_orbit_iff.2 ⟨t + s, map_add _ _ _ _⟩
  · exact ϕ.mem_orbit_iff.2 ⟨t + r, by rw [map_add, hrx]⟩

/-- The forward orbit of a point `y` of a semiflow with `ϕ L y = y` for a positive time `L` is
compact. -/
theorem isCompact_orbit_of_apply_eq_self {ϕ : Flow (AddSubmonoid.nonneg ℝ) α} {y : α}
    {L : AddSubmonoid.nonneg ℝ} (hL : 0 < L) (hy : ϕ L y = y) : IsCompact (orbit ϕ y) := by
  -- The forward orbit is the image of the compact interval `[0, L]` of times.
  let g : ℝ → α := fun r ↦ ϕ ⟨max r 0, AddSubmonoid.mem_nonneg.2 (le_max_right r 0)⟩ y
  have hgt (t : AddSubmonoid.nonneg ℝ) : g t = ϕ t y := by
    simp only [g, max_eq_left (AddSubmonoid.mem_nonneg.1 t.property)]
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  -- Every time `t ≤ n L` is brought into `[0, L]` by subtracting `L` at most `n` times.
  suffices h : ∀ n : ℕ, ∀ t : AddSubmonoid.nonneg ℝ, (t : ℝ) ≤ n * L → ϕ t y ∈ g '' Icc 0 L by
    have hg : Continuous g := by fun_prop
    have horbit : orbit ϕ y = g '' Icc 0 L := by
      refine Subset.antisymm ?_ (image_subset_iff.2 fun r _ ↦ mem_orbit ϕ y _)
      intro z hz
      obtain ⟨t, rfl⟩ := ϕ.mem_orbit_iff.1 hz
      obtain ⟨n, hn⟩ := exists_nat_ge ((t : ℝ) / L)
      exact h n t ((div_le_iff₀ hL').1 hn)
    rw [horbit]
    exact isCompact_Icc.image hg
  intro n
  induction n with
  | zero =>
    intro t ht
    obtain rfl : t = 0 :=
      Subtype.ext (le_antisymm (by simpa using ht) (AddSubmonoid.mem_nonneg.1 t.property))
    exact ⟨0, ⟨le_rfl, hL'.le⟩, by simpa using hgt 0⟩
  | succ n ih =>
    intro t ht
    by_cases htL : (t : ℝ) ≤ L
    · exact ⟨t, ⟨AddSubmonoid.mem_nonneg.1 t.property, htL⟩, hgt t⟩
    · obtain ⟨s, rfl⟩ := exists_add_of_le (Subtype.coe_le_coe.1 (le_of_not_ge htL))
      rw [add_comm, map_add, hy]
      exact ih s (by push_cast at ht; linarith)

/-- If the forward orbit of `x` under a semiflow on a Hausdorff space passes through the same point
at two different times `a ≠ b`, then the ω-limit set of `x` lies in the forward orbit of `x`. -/
theorem omegaLimit_subset_orbit_of_apply_eq [T2Space α] {ϕ : Flow (AddSubmonoid.nonneg ℝ) α}
    {x : α} {a b : AddSubmonoid.nonneg ℝ} (hab : a ≠ b) (h : ϕ a x = ϕ b x) :
    ω atTop ϕ {x} ⊆ orbit ϕ x := by
  -- From time `min a b` on, the orbit is periodic, so it stays in a compact, hence closed, part
  -- of the forward orbit.
  wlog hlt : a < b generalizing a b
  · exact this hab.symm h.symm (hab.lt_or_gt.resolve_left hlt)
  obtain ⟨L, rfl⟩ := exists_add_of_le hlt.le
  have hL : 0 < L := pos_of_lt_add_right hlt
  have hy : ϕ L (ϕ a x) = ϕ a x := by rw [← map_add, add_comm, h]
  -- From time `a` on, the orbit of `x` stays in the closed forward orbit of `ϕ a x`, which lies in
  -- that of `x`.
  refine (TauCeti.omegaLimit_subset_of_isClosed_absorbing
    (isCompact_orbit_of_apply_eq_self hL hy).isClosed ?_).trans fun z hz ↦ ?_
  · filter_upwards [eventually_ge_atTop a] with t ht
    rw [mapsTo_singleton]
    obtain ⟨s, rfl⟩ := exists_add_of_le ht
    exact ϕ.mem_orbit_iff.2 ⟨s, by rw [add_comm, map_add]⟩
  obtain ⟨t, rfl⟩ := ϕ.mem_orbit_iff.1 hz
  exact ϕ.mem_orbit_iff.2 ⟨t + a, map_add _ _ _ _⟩

end Flow
