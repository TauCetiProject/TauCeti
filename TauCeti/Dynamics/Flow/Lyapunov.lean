/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.Frontier
import TauCeti.Topology.OmegaLimit
import TauCeti.Topology.Order.OrderClosed

/-!
# Convergence of the orbits of a flow with a Lyapunov function

Let `φ` be a flow of `ℝ` on a Hausdorff space and `g` a function that is antitone along an orbit
which stays in a compact set `K` for large times. Suppose that the cluster points of this orbit
along whose own orbit `g` is constant are contained in a set `C` for which `C ∩ K` is totally
disconnected, for instance finite, and that `g` is continuous along the orbits of the other cluster
points. Then the orbit converges, forward in time, to a point of `C` in `K`; the same holds backward
in time. On a compact space one can take `K` to be the whole space.

This is the topological core of the convergence of gradient-like flows: for the flow of a
pseudo-gradient field adapted to a Morse function `f`, the function is `f` and `C` is the set of
critical points. No continuity of `g` is needed on `C`, provided that `C` is invariant under the
flow.

Along an orbit converging to `x` in forward time, a function antitone along orbits and continuous
at `x` is at least its value at `x`; along an orbit converging to `x` in backward time it is at most
this value. A strict global maximum or minimum of a function antitone along orbits is a fixed point.
If the function is continuous there, the stable set of the maximum and the unstable set of the
minimum are trivial.
A stable set with an injective parametrization by a locally compact space, such as the one of the
stable manifold theorem, can return close to its limit `x`. It does not if a continuous function is
antitone along its orbits, with a strict minimum on it at `x`, and if the orbits also converge in
the parameter space: the parametrization is then a homeomorphism onto the stable set.

## Main declarations

* `Flow.antitone_apply_of_lt`: a function strictly decreasing along nonconstant orbits is antitone
  along every orbit.
* `Flow.apply_lt_of_not_forall_eq`: such a function decreases strictly at every positive time along
  the orbit of a point which is not a rest point;
  `Flow.strictAnti_apply_of_not_forall_eq`: so it decreases strictly along this orbit.
* `Flow.exists_tendsto_atTop_of_antitone` and `Flow.exists_tendsto_atBot_of_antitone`: under the
  hypotheses above, an orbit trapped in a compact set converges forward, and backward, in time to a
  point of `C`.
* `Flow.exists_tendsto_atTop_of_finite` and `Flow.exists_tendsto_atBot_of_finite`: on a compact
  Hausdorff space with finitely many rest points, let `g` be a continuous function which is constant
  only along the orbits of the rest points. An orbit along which `g` is antitone converges forward,
  and backward, in time to a rest point.
* `Flow.exists_mem_unstableSet_inter_stableSet_of_finite`: so such a point lies in the unstable set
  of a rest point and in the stable set of a rest point, which may be the same one.
* `Flow.apply_le_apply_of_neck`: a continuous function antitone along orbits does not increase from
  one limit of a family of orbits to a later one, when the times between them tend to infinity.
* `Flow.isGLB_of_mapClusterPt_of_antitone` and `Flow.apply_flow_eq_of_mapClusterPt_of_antitone`:
  at a cluster point of the forward orbit at which it is continuous, the function takes the infimum
  of its values along the orbit; if it is continuous along the orbit of this cluster point, it is
  constant along that orbit.
* `Flow.le_of_mem_stableSet_of_antitone` and `Flow.le_of_mem_unstableSet_of_antitone`: for a
  function continuous at the limit, the value there bounds the values along the orbit;
  `Flow.le_of_mem_closure_stableSet_of_antitone` and
  `Flow.le_of_mem_closure_unstableSet_of_antitone`: the same bounds on the closures, for a
  continuous function.
* `Flow.lt_of_mem_closure_stableSet` and `Flow.lt_of_mem_closure_unstableSet`: for a continuous
  strict Lyapunov function the closure bounds are strict away from rest points.
* `Flow.strictAnti_apply_of_mem_unstableSet_inter_stableSet` and
  `Flow.apply_mem_Ioo_of_mem_unstableSet_inter_stableSet`: in a T₁ space, a strict Lyapunov function
  decreases
  strictly along an orbit between different points, and if it is continuous its values there lie
  strictly between those at the ends.
* `Flow.fixed_of_antitone_of_strictMax` and `Flow.fixed_of_antitone_of_strictMin`: a strict global
  maximum or minimum of a function antitone along orbits is a fixed point.
* `Flow.stableSet_eq_singleton_of_antitone` and `Flow.unstableSet_eq_singleton_of_antitone`:
  the stable set of a strict global maximum, and the unstable set of a strict global minimum, is a
  point if the function is continuous there.
* `Flow.mem_stableSet_of_eventually_mem`, `Flow.mem_unstableSet_of_eventually_mem` and
  `Flow.eq_of_forall_apply_mem`: for a continuous strict Lyapunov function and a compact set `K`
  with at most one rest point `x`, orbits that are finally in `K` converge to `x`, and only `x` has
  its complete orbit in `K`.
* `Flow.isEmbedding_of_semiconj_of_antitone`: a continuous injective map from a locally compact
  space to a Hausdorff space, which intertwines a flow whose orbits all converge to one point with
  another flow, is a homeomorphism onto its image if some continuous function is antitone along the
  orbits in the image with a strict minimum there at the limit.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α]

section Limit

variable {φ : Flow ℝ α} {g : α → ℝ} {x y : α}

/-- **A strict Lyapunov function is antitone along orbits.** A function which strictly decreases
along every nonconstant orbit, `g (φ t x) < g x` whenever `t > 0` and `φ t x ≠ x`, never increases
along the flow. -/
theorem antitone_apply_of_lt (hlt : ∀ x t, 0 < t → φ t x ≠ x → g (φ t x) < g x) (x : α) :
    Antitone fun t ↦ g (φ t x) := by
  intro s t hst
  dsimp only
  rw [show t = (t - s) + s by ring, map_add]
  rcases (sub_nonneg.2 hst).eq_or_lt with h | h
  · rw [← h, map_zero_apply]
  by_cases hne : φ (t - s) (φ s x) = φ s x
  · rw [hne]
  · exact (hlt _ _ h hne).le

/-- **A strict Lyapunov function decreases at every positive time.** If `g (φ t x) < g x` whenever
`t > 0` and `φ t x ≠ x`, then `g (φ t x) < g x` for every `t > 0` and every point `x` which is not a
rest point: the orbit of `x` never returns to `x`. -/
theorem apply_lt_of_not_forall_eq (hlt : ∀ x t, 0 < t → φ t x ≠ x → g (φ t x) < g x)
    (hx : ¬ ∀ t, φ t x = x) {t : ℝ} (ht : 0 < t) : g (φ t x) < g x := by
  refine hlt x t ht fun h ↦ hx (apply_eq_self_of_forall_pos fun s hs ↦ ?_)
  by_contra hne
  -- The orbit is back at `x` at a multiple of `t` later than `s`.
  obtain ⟨n, hn⟩ := exists_nat_ge (s / t)
  have hfix (n : ℕ) : φ (n * t) x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, add_one_mul, map_add, h, ih]
  have hle := antitone_apply_of_lt hlt x ((div_le_iff₀ ht).1 hn)
  simp only [hfix] at hle
  exact (hlt x s hs hne).not_ge hle

/-- **A strict Lyapunov function decreases strictly along the orbit of every point that is not a
rest point.** -/
theorem strictAnti_apply_of_not_forall_eq (hlt : ∀ x t, 0 < t → φ t x ≠ x → g (φ t x) < g x)
    (hx : ¬ ∀ t, φ t x = x) : StrictAnti fun t ↦ g (φ t x) := by
  intro s t hst
  -- The point `φ s x` is not a rest point either: otherwise `x` would be `φ s x`.
  have hs : ¬ ∀ t, φ t (φ s x) = φ s x := fun h ↦ hx <| by
    have hxs := h (-s)
    rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply] at hxs
    rwa [← hxs] at h
  simpa only [← φ.map_add, sub_add_cancel] using apply_lt_of_not_forall_eq hlt hs (sub_pos.2 hst)

/-- If the orbit of `y` converges to `x` in forward time, a function antitone along the orbit and
continuous at `x` takes at `y` a value at least its value at `x`. -/
theorem le_of_mem_stableSet_of_antitone (hy : y ∈ φ.stableSet x) (hg : ContinuousAt g x)
    (hanti : Antitone fun t ↦ g (φ t y)) : g x ≤ g y := by
  simpa only [map_zero_apply] using hanti.le_of_tendsto (hg.tendsto.comp (mem_stableSet.1 hy)) 0

/-- If the orbit of `y` converges to `x` in backward time, a function antitone along the orbit and
continuous at `x` takes at `y` a value at most its value at `x`. -/
theorem le_of_mem_unstableSet_of_antitone (hy : y ∈ φ.unstableSet x) (hg : ContinuousAt g x)
    (hanti : Antitone fun t ↦ g (φ t y)) : g y ≤ g x := by
  simpa only [map_zero_apply] using hanti.ge_of_tendsto (hg.tendsto.comp (mem_unstableSet.1 hy)) 0

/-- A continuous function antitone along the orbits of the stable set of `x` takes at every point
of the closure of that set a value at least its value at `x`. -/
theorem le_of_mem_closure_stableSet_of_antitone (hg : Continuous g)
    (hanti : ∀ z ∈ φ.stableSet x, Antitone fun t ↦ g (φ t z))
    (hy : y ∈ closure (φ.stableSet x)) : g x ≤ g y :=
  ((isClosed_le continuous_const hg).closure_subset_iff.2 fun z hz ↦
    le_of_mem_stableSet_of_antitone hz hg.continuousAt (hanti z hz)) hy

/-- A continuous function antitone along the orbits of the unstable set of `x` takes at every
point of the closure of that set a value at most its value at `x`. -/
theorem le_of_mem_closure_unstableSet_of_antitone (hg : Continuous g)
    (hanti : ∀ z ∈ φ.unstableSet x, Antitone fun t ↦ g (φ t z))
    (hy : y ∈ closure (φ.unstableSet x)) : g y ≤ g x :=
  ((isClosed_le hg continuous_const).closure_subset_iff.2 fun z hz ↦
    le_of_mem_unstableSet_of_antitone hz hg.continuousAt (hanti z hz)) hy

/-- A continuous strict Lyapunov function is strictly larger than its limiting level on the closure
of the stable set away from rest points. -/
theorem lt_of_mem_closure_stableSet {f : α → ℝ} (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    (hy : y ∈ closure (φ.stableSet x)) (hne : ¬ ∀ t, φ t y = y) :
    f x < f y := by
  have hm : ∃ t > 0, φ t y ≠ y := by
    by_contra! h
    exact hne (apply_eq_self_of_forall_pos h)
  obtain ⟨t, ht, hty⟩ := hm
  have hy' := (φ.isInvariant_stableSet x t).closure (φ.continuous_toFun t) hy
  exact (le_of_mem_closure_stableSet_of_antitone hf
    (fun z _ ↦ antitone_apply_of_lt hlt z) hy').trans_lt (hlt y t ht hty)

/-- A continuous strict Lyapunov function is strictly smaller than its limiting level on the closure
of the unstable set away from rest points. -/
theorem lt_of_mem_closure_unstableSet {f : α → ℝ} (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y)
    (hy : y ∈ closure (φ.unstableSet x)) (hne : ¬ ∀ t, φ t y = y) :
    f y < f x := by
  rw [← stableSet_reverse] at hy
  exact neg_lt_neg_iff.mp (lt_of_mem_closure_stableSet (f := -f) hf.neg
    (lt_reverse_neg hlt) hy fun hfix ↦ hne fun t ↦ by
      simpa only [reverse_apply, neg_neg] using hfix (-t))

section Connecting

variable [T1Space α] {p q : α}

/-- **A strict Lyapunov function decreases strictly along an orbit between different points** of a
T₁ space. -/
theorem strictAnti_apply_of_mem_unstableSet_inter_stableSet
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → g (φ t x) < g x) (hpq : p ≠ q)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) : StrictAnti fun t ↦ g (φ t x) :=
  strictAnti_apply_of_not_forall_eq hlt
    (not_forall_eq_of_ne_of_mem_unstableSet_inter_stableSet hpq hx)

/-- In a T₁ space, the values of a continuous strict Lyapunov function along an orbit between
different points lie strictly between its values at these points. -/
theorem apply_mem_Ioo_of_mem_unstableSet_inter_stableSet
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → g (φ t x) < g x) (hg : Continuous g) (hpq : p ≠ q)
    (hx : x ∈ φ.unstableSet p ∩ φ.stableSet q) : g x ∈ Ioo (g q) (g p) :=
  have hx' := not_forall_eq_of_ne_of_mem_unstableSet_inter_stableSet hpq hx
  ⟨lt_of_mem_closure_stableSet hg hlt (subset_closure hx.2) hx',
    lt_of_mem_closure_unstableSet hg hlt (subset_closure hx.1) hx'⟩

end Connecting

/-- **A Lyapunov function attains its infimum along an orbit at the cluster points.** If `g` is
antitone along the orbit of `y` and continuous at a cluster point `x` of the forward orbit, then
`g x` is the greatest lower bound of the values of `g` along the orbit. -/
theorem isGLB_of_mapClusterPt_of_antitone (hanti : Antitone fun t ↦ g (φ t y))
    (hg : ContinuousAt g x) (hx : MapClusterPt x atTop fun t ↦ φ t y) :
    IsGLB (range fun t ↦ g (φ t y)) (g x) :=
  (hx.continuousAt_comp hg).isGLB_range_of_antitone hanti

/-- **A Lyapunov function is constant along the orbit of a cluster point.** Let `g` be antitone
along the orbit of `y`, and let `x` be a cluster point of the forward orbit of `y`. If `g` is
continuous at the points of the orbit of `x`, it is constant along that orbit, which consists of
cluster points. -/
theorem apply_flow_eq_of_mapClusterPt_of_antitone (hanti : Antitone fun t ↦ g (φ t y))
    (hg : ∀ t, ContinuousAt g (φ t x)) (hx : MapClusterPt x atTop fun t ↦ φ t y) (t : ℝ) :
    g (φ t x) = g x :=
  (isGLB_of_mapClusterPt_of_antitone hanti (hg t) (mapClusterPt_atTop_flow hx t)).unique
    (isGLB_of_mapClusterPt_of_antitone hanti (by simpa only [map_zero_apply] using hg 0) hx)

/-- **A strict maximum is a fixed point.** A strict global maximum of a function antitone along
its orbit is fixed by the flow. -/
theorem fixed_of_antitone_of_strictMax (hanti : Antitone fun t ↦ g (φ t x))
    (hmax : ∀ y, y ≠ x → g y < g x) (t : ℝ) : φ t x = x := by
  -- In backward time the orbit cannot go below the maximum, and in forward time it is the inverse
  -- of a backward orbit.
  have hneg : ∀ s ≤ 0, φ s x = x := fun s hs ↦ by
    by_contra hne
    have h : g x ≤ g (φ s x) := by simpa only [map_zero_apply] using hanti hs
    exact (hmax _ hne).not_ge h
  rcases le_total t 0 with ht | ht
  · exact hneg t ht
  · calc φ t x = φ t (φ (-t) x) := by rw [hneg (-t) (neg_nonpos.2 ht)]
      _ = x := by rw [← map_add, add_neg_cancel, map_zero_apply]

/-- **A strict minimum is a fixed point.** A strict global minimum of a function antitone along
its orbit is fixed by the flow. -/
theorem fixed_of_antitone_of_strictMin (hanti : Antitone fun t ↦ g (φ t x))
    (hmin : ∀ y, y ≠ x → g x < g y) (t : ℝ) : φ t x = x := by
  have h := fixed_of_antitone_of_strictMax (antitone_reverse_neg hanti)
    (fun y hy ↦ neg_lt_neg (hmin y hy)) (-t)
  rwa [reverse_apply, neg_neg] at h

/-- **The stable set of a strict maximum is a point.** Let `g` be antitone along every orbit and
continuous at a point `x` at which it has a strict global maximum. Then no other orbit converges
to `x` in forward time. -/
theorem stableSet_eq_singleton_of_antitone (hg : ContinuousAt g x)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y)) (hmax : ∀ y, y ≠ x → g y < g x) :
    φ.stableSet x = {x} := by
  have hx := fixed_of_antitone_of_strictMax (hanti x) hmax
  refine eq_singleton_iff_unique_mem.2 ⟨mem_stableSet.2 ?_, fun y hy ↦ ?_⟩
  · simpa only [hx] using tendsto_const_nhds
  · by_contra hyx
    exact (hmax y hyx).not_ge (le_of_mem_stableSet_of_antitone hy hg (hanti y))

/-- **The unstable set of a strict minimum is a point.** Let `g` be antitone along every orbit and
continuous at a point `x` at which it has a strict global minimum. Then no other orbit converges
to `x` in backward time. -/
theorem unstableSet_eq_singleton_of_antitone (hg : ContinuousAt g x)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y)) (hmin : ∀ y, y ≠ x → g x < g y) :
    φ.unstableSet x = {x} := by
  rw [← stableSet_reverse]
  exact stableSet_eq_singleton_of_antitone hg.neg (fun y ↦ antitone_reverse_neg (hanti y))
    fun y hy ↦ neg_lt_neg (hmin y hy)

/-- **Values across a neck.** Let `φ (σ n) (z n) → a` and `φ (σ' n) (z n) → b` with
`σ' n - σ n → ∞`, along any nontrivial filter. A continuous function antitone along the orbits of
the points `z n` takes at every point of the orbit of `b` a value at most its value at every point
of the orbit of `a`. -/
theorem apply_le_apply_of_neck {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → α} {σ σ' : ι → ℝ}
    {a b : α} (hg : Continuous g) (hanti : ∀ n, Antitone fun t ↦ g (φ t (z n)))
    (ha : Tendsto (fun n ↦ φ (σ n) (z n)) l (𝓝 a))
    (hb : Tendsto (fun n ↦ φ (σ' n) (z n)) l (𝓝 b))
    (hσ : Tendsto (fun n ↦ σ' n - σ n) l atTop) (s t : ℝ) : g (φ t b) ≤ g (φ s a) := by
  refine le_of_tendsto_of_tendsto
    ((hg.tendsto _).comp (φ.tendsto_apply_add_of_tendsto hb t))
    ((hg.tendsto _).comp (φ.tendsto_apply_add_of_tendsto ha s)) ?_
  filter_upwards [hσ.eventually_ge_atTop (s - t)] with n hn
  exact hanti n (by linarith)

end Limit

/-! ### Convergence of trapped orbits -/

variable [T2Space α] {φ : Flow ℝ α} {g : α → ℝ} {y : α} {K C : Set α}

/-- **Forward orbits trapped in a compact set converge.** Let `g` be antitone along the orbit of `y`
under a flow `φ` of `ℝ` on a Hausdorff space, and let this orbit lie in the compact set `K` for all
large times. Let `C` be a set containing every cluster point of the forward orbit along whose own
orbit `g` is constant, with `C ∩ K` totally disconnected, for instance finite, and let `g` be
continuous along the orbits of the other cluster points. Then the orbit of `y` converges forward in
time to a point of `C` in `K`. -/
theorem exists_tendsto_atTop_of_antitone (hK : IsCompact K) (hyK : ∀ᶠ t in atTop, φ t y ∈ K)
    (hanti : Antitone fun t ↦ g (φ t y)) (hC : IsTotallyDisconnected (C ∩ K))
    (hg : ∀ z, MapClusterPt z atTop (fun t ↦ φ t y) → z ∉ C → ∀ t, ContinuousAt g (φ t z))
    (hrest : ∀ z, MapClusterPt z atTop (fun t ↦ φ t y) → (∀ t, g (φ t z) = g z) → z ∈ C) :
    ∃ x ∈ C ∩ K, Tendsto (fun t ↦ φ t y) atTop (𝓝 x) := by
  -- The cluster points of the orbit form its ω-limit set, which is invariant under the flow; `g` is
  -- constant along the orbit of a cluster point outside `C`, so there is none.
  have hsub : {z | MapClusterPt z atTop fun t ↦ φ t y} ⊆ C ∩ K := fun z hz ↦
    ⟨by_contra fun hzC ↦ hzC <| hrest z hz <|
      apply_flow_eq_of_mapClusterPt_of_antitone hanti (hg z hz hzC) hz,
      hK.isClosed.mem_of_mapClusterPt hz hyK⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 hyK
  exact TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset_of_isTotallyDisconnected hK
    (φ.continuous continuous_id continuous_const).continuousOn ha hC hsub

/-- **Backward orbits trapped in a compact set converge.** Let `g` be antitone along the orbit of
`y` under a flow `φ` of `ℝ` on a Hausdorff space, and let this orbit lie in the compact set `K` for
all very negative times. Let `C` be a set containing every cluster point of the backward orbit along
whose own orbit `g` is constant, with `C ∩ K` totally disconnected, for instance finite, and let `g`
be continuous along the orbits of the other cluster points. Then the orbit of `y` converges backward
in time to a point of `C` in `K`. -/
theorem exists_tendsto_atBot_of_antitone (hK : IsCompact K) (hyK : ∀ᶠ t in atBot, φ t y ∈ K)
    (hanti : Antitone fun t ↦ g (φ t y)) (hC : IsTotallyDisconnected (C ∩ K))
    (hg : ∀ z, MapClusterPt z atBot (fun t ↦ φ t y) → z ∉ C → ∀ t, ContinuousAt g (φ t z))
    (hrest : ∀ z, MapClusterPt z atBot (fun t ↦ φ t y) → (∀ t, g (φ t z) = g z) → z ∈ C) :
    ∃ x ∈ C ∩ K, Tendsto (fun t ↦ φ t y) atBot (𝓝 x) := by
  -- Apply the forward convergence to the reversed flow, along which `-g` is antitone.
  have hcl {z : α} (hz : MapClusterPt z atTop fun t ↦ φ.reverse t y) :
      MapClusterPt z atBot fun t ↦ φ t y := by
    rw [← map_neg_atTop, ← mapClusterPt_comp]
    simpa only [Function.comp_def, _root_.Flow.reverse_apply] using hz
  obtain ⟨x, hx, hlim⟩ := exists_tendsto_atTop_of_antitone (φ := φ.reverse) (g := -g) hK
    (tendsto_neg_atTop_atBot.eventually hyK) (antitone_reverse_neg hanti) hC
    (fun z hz hzC t ↦ (hg z (hcl hz) hzC (-t)).neg) fun z hz hconst ↦ hrest z (hcl hz) fun t ↦ by
      simpa only [_root_.Flow.reverse_apply, neg_neg, Pi.neg_apply, neg_inj] using hconst (-t)
  refine ⟨x, hx, ?_⟩
  simpa only [Function.comp_def, _root_.Flow.reverse_apply, neg_neg] using
    hlim.comp tendsto_neg_atBot_atTop

/-- **Forward orbits converge to a rest point.** On a compact Hausdorff space, let a flow of `ℝ`
have finitely many rest points, and let `g` be a continuous function constant only along the orbits
of the rest points. An orbit along which `g` is antitone converges forward in time to a rest
point. -/
theorem exists_tendsto_atTop_of_finite [CompactSpace α] (hg : Continuous g)
    (hanti : Antitone fun t ↦ g (φ t y)) (hrest : ∀ z, (∀ t, g (φ t z) = g z) → ∀ t, φ t z = z)
    (hfin : {z | ∀ t, φ t z = z}.Finite) :
    ∃ x, (∀ t, φ t x = x) ∧ Tendsto (fun t ↦ φ t y) atTop (𝓝 x) := by
  obtain ⟨x, ⟨hx, -⟩, hlim⟩ := exists_tendsto_atTop_of_antitone (C := {z | ∀ t, φ t z = z})
    isCompact_univ (.of_forall fun _ ↦ mem_univ _) hanti
    (hfin.inter_of_left univ).isDiscrete.isTotallyDisconnected
    (fun _ _ _ _ ↦ hg.continuousAt) fun z _ ↦ hrest z
  exact ⟨x, hx, hlim⟩

/-- **Backward orbits converge to a rest point.** On a compact Hausdorff space, let a flow of `ℝ`
have finitely many rest points, and let `g` be a continuous function constant only along the orbits
of the rest points. An orbit along which `g` is antitone converges backward in time to a rest
point. -/
theorem exists_tendsto_atBot_of_finite [CompactSpace α] (hg : Continuous g)
    (hanti : Antitone fun t ↦ g (φ t y)) (hrest : ∀ z, (∀ t, g (φ t z) = g z) → ∀ t, φ t z = z)
    (hfin : {z | ∀ t, φ t z = z}.Finite) :
    ∃ x, (∀ t, φ t x = x) ∧ Tendsto (fun t ↦ φ t y) atBot (𝓝 x) := by
  obtain ⟨x, ⟨hx, -⟩, hlim⟩ := exists_tendsto_atBot_of_antitone (C := {z | ∀ t, φ t z = z})
    isCompact_univ (.of_forall fun _ ↦ mem_univ _) hanti
    (hfin.inter_of_left univ).isDiscrete.isTotallyDisconnected
    (fun _ _ _ _ ↦ hg.continuousAt) fun z _ ↦ hrest z
  exact ⟨x, hx, hlim⟩

/-- **Orbits run between rest points.** On a compact Hausdorff space, let a flow of `ℝ` have
finitely many rest points, and let `g` be a continuous function constant only along the orbits of
the rest points. A point along whose orbit `g` is antitone lies in the unstable set of a rest point
`x` and in the stable set of a rest point `x'`. The two may agree, as they do when the point is
itself a rest point. -/
theorem exists_mem_unstableSet_inter_stableSet_of_finite [CompactSpace α] (hg : Continuous g)
    (hanti : Antitone fun t ↦ g (φ t y)) (hrest : ∀ z, (∀ t, g (φ t z) = g z) → ∀ t, φ t z = z)
    (hfin : {z | ∀ t, φ t z = z}.Finite) :
    ∃ x x', (∀ t, φ t x = x) ∧ (∀ t, φ t x' = x') ∧ y ∈ φ.unstableSet x ∩ φ.stableSet x' := by
  obtain ⟨x, hx, h₀⟩ := exists_tendsto_atBot_of_finite hg hanti hrest hfin
  obtain ⟨x', hx', h₁⟩ := exists_tendsto_atTop_of_finite hg hanti hrest hfin
  exact ⟨x, x', hx, hx', mem_unstableSet.2 h₀, mem_stableSet.2 h₁⟩

/-! ### Compact sets containing one rest point -/

section OneRestPoint

variable {f : α → ℝ} {x : α}

/-- **Orbits trapped near an isolated rest point converge to it.** Suppose a real flow has a
continuous strict Lyapunov function, and the compact set `K` contains no rest point other than `x`.
Then a point whose orbit lies in `K` for all large times belongs to the stable set of `x`. -/
theorem mem_stableSet_of_eventually_mem (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y) (hK : IsCompact K)
    (hrest : ∀ y ∈ K, (∀ t, φ t y = y) → y = x) (hy : ∀ᶠ t in atTop, φ t y ∈ K) :
    y ∈ φ.stableSet x := by
  obtain ⟨z, ⟨hz, -⟩, hlim⟩ := exists_tendsto_atTop_of_antitone (C := {x}) hK hy
    (antitone_apply_of_lt hlt y)
    (fun t ht _ ↦ subsingleton_singleton.anti (ht.trans inter_subset_left))
    (fun _ _ _ _ ↦ hf.continuousAt) fun z hz hconst ↦
      hrest z (hK.isClosed.mem_of_mapClusterPt hz hy) <| apply_eq_self_of_forall_pos fun t ht ↦
        by_contra fun hne ↦ (hlt z t ht hne).ne (hconst t)
  rwa [mem_stableSet, ← mem_singleton_iff.1 hz]

/-- **Backward orbits trapped near an isolated rest point converge to it.** Suppose a real flow has
a continuous strict Lyapunov function, and the compact set `K` contains no rest point other than
`x`. Then a point whose orbit lies in `K` for all very negative times belongs to the unstable set
of `x`. -/
theorem mem_unstableSet_of_eventually_mem (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y) (hK : IsCompact K)
    (hrest : ∀ y ∈ K, (∀ t, φ t y = y) → y = x) (hy : ∀ᶠ t in atBot, φ t y ∈ K) :
    y ∈ φ.unstableSet x := by
  rw [← stableSet_reverse]
  exact mem_stableSet_of_eventually_mem (f := -f) hf.neg (lt_reverse_neg hlt) hK
    (fun z hz hfix ↦ hrest z hz fun t ↦ by simpa only [reverse_apply, neg_neg] using hfix (-t))
    (tendsto_neg_atTop_atBot.eventually hy)

/-- **An isolated rest point is an isolated invariant set.** Suppose a real flow has a continuous
strict Lyapunov function, and the compact set `K` contains no rest point other than `x`. Then `x`
is the only point whose complete orbit can lie in `K`. -/
theorem eq_of_forall_apply_mem (hf : Continuous f)
    (hlt : ∀ y t, 0 < t → φ t y ≠ y → f (φ t y) < f y) (hK : IsCompact K)
    (hrest : ∀ y ∈ K, (∀ t, φ t y = y) → y = x) (hy : ∀ t, φ t y ∈ K) : y = x := by
  have hs := mem_stableSet_of_eventually_mem hf hlt hK hrest (Eventually.of_forall hy)
  have hu := mem_unstableSet_of_eventually_mem hf hlt hK hrest (Eventually.of_forall hy)
  by_contra hne
  have hmove : ¬ ∀ t, φ t y = y := fun h ↦ hne <| hrest y
    (by simpa only [map_zero_apply] using hy 0) h
  exact (lt_of_mem_closure_stableSet hf hlt (subset_closure hs) hmove).asymm
    (lt_of_mem_closure_unstableSet hf hlt (subset_closure hu) hmove)

end OneRestPoint

/-! ### Injective parametrizations of stable sets -/

/-- **A strict Lyapunov function makes a parametrized stable set embedded.** Let `f` be a
continuous injective map from a locally compact space to a Hausdorff space, which intertwines a flow
`θ`, all of whose orbits converge to `a` in forward time, with a flow `φ`. If a continuous function
`g` is antitone along the orbits of the points of the image of `f`, and its values at the points of
the image other than `f a` are greater than `g (f a)`, then `f` is a homeomorphism onto its image.
Without such a function an orbit of the image can return to `f a` in backward time. If the
corresponding orbit of `θ` does not converge to `a` in backward time, `f` is then not an
embedding. -/
theorem isEmbedding_of_semiconj_of_antitone {α β : Type*} [TopologicalSpace α] [T2Space α]
    [TopologicalSpace β] [WeaklyLocallyCompactSpace β] {φ : Flow ℝ α} {θ : Flow ℝ β} {f : β → α}
    {g : α → ℝ} {a : β} (hf : Continuous f) (hinj : Function.Injective f)
    (hconj : ∀ t, Function.Semiconj f (θ t) (φ t)) (ha : ∀ y, y ∈ θ.stableSet a)
    (hg : Continuous g) (hanti : ∀ y, Antitone fun t ↦ g (φ t (f y)))
    (hlt : ∀ y, y ≠ a → g (f a) < g (f y)) : IsEmbedding f := by
  have : T2Space β := .of_injective_continuous hinj hf
  have hlim (y : β) : Tendsto (fun t ↦ θ t y) atTop (𝓝 a) := mem_stableSet.1 (ha y)
  obtain ⟨K, hK, haK⟩ := exists_compact_mem_nhds a
  -- The points of low value lie in `K`: an orbit from outside `K` crosses the frontier of `K`.
  obtain ⟨c, hac, hc⟩ : ∃ c, g (f a) < c ∧ ∀ y ∈ frontier K, c ≤ g (f y) := by
    have hKf : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
      hK.isClosed.frontier_subset
    refine hKf.exists_forall_le' (hg.comp hf).continuousOn fun y hy ↦ hlt y ?_
    rintro rfl
    exact hy.2 (mem_interior_iff_mem_nhds.2 haK)
  have hlow {y : β} (hy : g (f y) < c) : y ∈ K := by
    by_contra hyK
    obtain ⟨t, htK, ht⟩ := (((hlim y).eventually haK).and (eventually_ge_atTop 0)).exists
    obtain ⟨_, ⟨s, hs, rfl⟩, hsK⟩ := (isPreconnected_Ici.image (fun t ↦ θ t y)
      (θ.continuous_eval_const y).continuousOn).inter_frontier_nonempty
      ⟨_, mem_image_of_mem _ (mem_Ici.2 ht), htK⟩ ⟨y, ⟨0, self_mem_Ici, θ.map_zero_apply y⟩, hyK⟩
    refine ((hc _ hsK).trans ?_).not_gt hy
    simpa only [(hconj s).eq, map_zero_apply] using hanti y hs
  refine ⟨isInducing_iff_nhds.2 fun y ↦ (hf.tendsto y).le_comap.antisymm ?_, hinj⟩
  -- Some time map of `φ` moves `f y`, hence a neighbourhood of it, to points of low value.
  obtain ⟨t, ht⟩ : ∃ t, g (φ t (f y)) < c := by
    simp only [← (hconj _).eq]
    exact ((((hg.comp hf).tendsto a).comp (hlim y)).eventually_lt_const hac).exists
  refine ((hK.image (θ.continuous_toFun (-t))).le_nhds_of_unique_clusterPt ?_ fun z _ hz ↦ ?_)
  · refine ⟨{x | g (φ t x) < c}, (isOpen_lt (hg.comp (φ.continuous_toFun t))
      continuous_const).mem_nhds ht, fun z hz ↦ ⟨θ t z, hlow ?_, ?_⟩⟩
    · rwa [(hconj t).eq]
    · rw [← map_add, neg_add_cancel, map_zero_apply]
  · exact hinj (eq_of_nhds_neBot ((hz.map hf.continuousAt tendsto_comap)))

end Flow
