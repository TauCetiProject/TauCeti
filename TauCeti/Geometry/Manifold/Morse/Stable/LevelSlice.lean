/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Bott.LevelCrossing
import TauCeti.Logic.Relation

/-!
# Level slices of transverse trajectories of an adapted pseudo-gradient

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
pseudo-gradient field adapted to `f`, and `a ≠ b` critical points of `f`. Along a trajectory from
`a` to `b` the function `f` strictly decreases from `f a` to `f b`, so the trajectory crosses each
intermediate level `{f = c}` exactly once
(`TauCeti.IsAdaptedPseudoGradient.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet`). The
level slice `W^u(a) ∩ W^s(b) ∩ {f = c}` therefore contains one point of each unparametrized
trajectory from `a` to `b`.

This file shows that, where `W^u(a)` and `W^s(b)` meet transversally, the slice is an embedded
submanifold of dimension `ind a - ind b - 1`. The level `{f = c}` cuts `W^u(a) ∩ W^s(b)`
transversally: the velocity `X y` of the trajectory through a point `y` of the slice is tangent to
`W^u(a) ∩ W^s(b)`, while `df_y (X y) < 0`. Hence a chart of the maximal atlas flattens the slice
onto the tangent space of `W^u(a) ∩ W^s(b)` at `y` cut by `ker df_y`, which has one dimension less.

Under the Morse–Smale condition the slice is therefore a smooth manifold of dimension
`ind a - ind b - 1`, and when the Morse indices differ by one it is discrete: its points are the
isolated trajectories that the Morse differential counts. These are the manifold forms of the
results of `TauCeti.Analysis.Calculus.Morse.TrajectorySpace` for a negative-gradient flow on a
vector space.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.mem_Ioo_of_mem_unstableSet_inter_stableSet`: the points of a
  trajectory from `a` to `b` have values strictly between `f b` and `f a`.
* `TauCeti.IsAdaptedPseudoGradient.mem_Icc_of_mem_unstableSet_inter_stableSet`: the points whose
  orbits run from `a` to `b`, possibly equal, have values between `f b` and `f a`.
* `TauCeti.IsAdaptedPseudoGradient.mem_Ioo_of_apply_flow_ne`: the points of a trajectory from `a`
  to a critical point `b`, possibly equal to `a`, whose value is not `f a` have values strictly
  between `f b` and `f a`.
* `TauCeti.IsAdaptedPseudoGradient.FlowsTo`: a trajectory runs from one point to another.
* `TauCeti.IsAdaptedPseudoGradient.apply_lt_apply_of_reflTransGen` and
  `TauCeti.IsAdaptedPseudoGradient.eq_of_reflTransGen_of_reflTransGen`: `f` strictly decreases
  along chains of trajectories, which therefore form a partial order.
* `TauCeti.IsAdaptedPseudoGradient.eq_or_mfderiv_eq_zero_of_reflTransGen` and
  `TauCeti.IsAdaptedPseudoGradient.finite_setOf_reflTransGen`: the points reached from `p` by
  chains of trajectories are `p` and finitely many critical points.
* `IsMorseSmale.manifoldMorseIndex_lt_of_reflTransGen` and
  `IsMorseSmale.manifoldMorseIndex_le_of_reflTransGen` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): the Morse index strictly decreases along nonconstant chains
  of trajectories, so it does not increase along any chain.
* `TauCeti.IsAdaptedPseudoGradient.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet`: a
  trajectory from `a` to `b` crosses each value strictly between `f b` and `f a` exactly once.
* `TauCeti.IsAdaptedPseudoGradient.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet`
  (the case `c = (f a + f b) / 2`): a trajectory from `a` to `b` crosses the middle level exactly
  once.
* `TauCeti.IsAdaptedPseudoGradient.eq_of_flow_eq_of_value_eq`: a point of such a trajectory is
  determined by its orbit and its level.
* `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_flow_of_tendsto`: if a point of such a
  trajectory is the limit of a family of points, the crossings of an intermediate level by their
  orbits converge to the crossing of the limit orbit.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_flow_levelCrossingTime_midpoint`: following the flow
  from the middle level to any intermediate level is a bijection between the level slices.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_zero_of_flow_eq_of_mem_unstableSet_inter_stableSet`:
  the time at which an orbit crosses the level of a point `y` of such a trajectory depends
  continuously on the orbit near `y`.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_flow_of_flow_eq_of_mem_unstableSet_inter_stableSet`:
  so does the point at which it crosses that level.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_flow_of_tendsto_flow_of_mem_unstableSet_inter_stableSet`
  is the same for orbits passing, at some times, through points tending to that point.
* `TauCeti.IsAdaptedPseudoGradient.tendsto_flow_levelCrossingTime`: the point where an orbit
  crosses a level depends continuously on the orbit near a connecting trajectory.
* `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top`:
  at every point of `W^u(a) ∩ W^s(b)`, the tangent space of this set and `ker df` span the tangent
  space of `M`. For `a ≠ b`, every level of `f` is therefore transverse to `W^u(a) ∩ W^s(b)`.
* `TauCeti.IsAdaptedPseudoGradient.exists_unstableSet_inter_stableSet_level_chart`: under
  transversality, a chart of the maximal atlas flattens the level slice.
* `TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_unstableSet_inter_stableSet_level`: its
  tangent space is the intersection of the tangent spaces of `W^u(a)` and `W^s(b)` with
  `ker df_y`.
* `finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex` (in the
  namespace `TauCeti.IsAdaptedPseudoGradient`): the slice has dimension `ind a - ind b - 1`.
* `TauCeti.IsAdaptedPseudoGradient.isDiscrete_unstableSet_inter_stableSet_level`: if the Morse
  indices differ by one, the transverse slice is discrete.
* `IsMorseSmale.exists_linearSliceCharts_level` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): under the Morse–Smale condition, smooth charts of `M` flatten
  the slice onto a fixed subspace of dimension `ind a - ind b - 1`.
* `IsMorseSmale.exists_unstableSet_inter_stableSet_level_isManifold` (in the namespace
  `TauCeti.IsAdaptedPseudoGradient`): under the Morse–Smale condition, the slice is a smooth
  manifold of dimension `ind a - ind b - 1`.
* `TauCeti.IsAdaptedPseudoGradient.levelPoint`: the point of an orbit on a level, at the crossing
  time `Flow.levelCrossingTime`, and the point itself when the orbit misses the level
  (`TauCeti.IsAdaptedPseudoGradient.levelPoint_of_forall_ne`). Along a trajectory between
  distinct critical points it is the unique point of the orbit on the level
  (`TauCeti.IsAdaptedPseudoGradient.levelPoint_eq`), it lies on the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.mapsTo_levelPoint`), it is a bijection from the middle slice
  onto the slice on the level
  (`TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_midpoint`) and determines the trajectory
  (`TauCeti.IsAdaptedPseudoGradient.eq_of_levelPoint_eq_of_mem_midpoint`). At a point `w` of a
  trajectory crossing the level, the level point of `w` is the limit of the level points along
  points tending to `w` whose orbits eventually meet the level
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_levelPoint`).
* `TauCeti.IsAdaptedPseudoGradient.upperLevelPoint` and
  `TauCeti.IsAdaptedPseudoGradient.lowerLevelPoint`: the point `x` itself on one side of the
  level `c` and its level point on the other. For `x` in `W^u(p)` with `c < f p`, resp. in
  `W^s(r)` with `f r < c`, they are the points of the orbit of `x` on the levels `max (f x) c`,
  resp. `min (f x) c` (`TauCeti.IsAdaptedPseudoGradient.apply_upperLevelPoint_eq_max`,
  `TauCeti.IsAdaptedPseudoGradient.apply_lowerLevelPoint_eq_min`), the only such points
  (`TauCeti.IsAdaptedPseudoGradient.upperLevelPoint_eq_of_apply_eq_max`,
  `TauCeti.IsAdaptedPseudoGradient.lowerLevelPoint_eq_of_apply_eq_min`; so moving up to a level
  through a lower one is moving up to it directly,
  `TauCeti.IsAdaptedPseudoGradient.upperLevelPoint_upperLevelPoint`), and depend continuously
  on `x` there
  (`TauCeti.IsAdaptedPseudoGradient.continuousOn_upperLevelPoint`,
  `TauCeti.IsAdaptedPseudoGradient.continuousOn_lowerLevelPoint`; so along points of the manifold
  converging to a point of it, the limit of their level points is its level point,
  `TauCeti.IsAdaptedPseudoGradient.upperLevelPoint_eq_of_tendsto`,
  `TauCeti.IsAdaptedPseudoGradient.lowerLevelPoint_eq_of_tendsto`), as do the crossing times
  themselves away from the critical point
  (`TauCeti.IsAdaptedPseudoGradient.continuousOn_levelCrossingTime_unstableSet`,
  `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelCrossingTime_stableSet`), and so do the
  crossing times along maps into an unstable or a stable manifold (see
  `continuousWithinAt_levelCrossingTime_and_eventually_of_mapsTo_unstableSet` and
  `continuousWithinAt_levelCrossingTime_and_eventually_of_mapsTo_stableSet`
  in the namespace `TauCeti.IsAdaptedPseudoGradient`). Upper level points along points tending to a
  regular point on the level tend to that point
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_apply_eq`), and along points whose
  orbits pass near a trajectory crossing the level they tend to its crossing
  (`TauCeti.IsAdaptedPseudoGradient.tendsto_upperLevelPoint_of_tendsto_flow`). They are exchanged by
  reversing the pseudo-gradient
  (`TauCeti.IsAdaptedPseudoGradient.upperLevelPoint_eq_lowerLevelPoint_neg`,
  `TauCeti.IsAdaptedPseudoGradient.lowerLevelPoint_eq_upperLevelPoint_neg`).

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 3 (spaces of trajectories).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {a b y : M} {c : ℝ}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- **`f` strictly decreases along a connecting trajectory.** A trajectory from a critical point
`a` to a different critical point `b` meets no critical point, so `f` is strictly antitone along
it. -/
theorem strictAnti_flow_of_mem_unstableSet_inter_stableSet
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) :
    StrictAnti fun t ↦ f (hX.flow t y) := by
  -- This is the Morse–Bott statement for the disjoint pieces `{a}` and `{b}`.
  have hB := hX.isBottAdaptedPseudoGradient
  have h := hB.strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet
    (Set.disjoint_singleton.2 hab) (by simpa [hX.isBottAdaptedPseudoGradient_flow] using hy)
  rwa [hX.isBottAdaptedPseudoGradient_flow] at h

/-- **Connecting trajectories lie strictly between the critical values of their ends.** A point
`y` on a trajectory from a critical point `a` to a different critical point `b` satisfies
`f b < f y < f a`. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) :
    f y ∈ Ioo (f b) (f a) := by
  -- This is the Morse–Bott statement for the disjoint pieces `{a}` and `{b}`.
  have hB := hX.isBottAdaptedPseudoGradient
  exact hB.mem_Ioo_of_mem_biUnion_unstableSet_inter_biUnion_stableSet
    (fun _ hp ↦ by rw [mem_singleton_iff.1 hp]) (fun _ hq ↦ by rw [mem_singleton_iff.1 hq])
    (Set.disjoint_singleton.2 hab) (by simpa [hX.isBottAdaptedPseudoGradient_flow] using hy)

/-- **A trajectory down by one index ends below a separating level.** If every critical value of
`f` below `f a` lies below `c`, then the ends of a trajectory from `a` to a critical point `b` with
`ind a = ind b + 1` are distinct, and `f b < c`. -/
theorem ne_and_apply_lt_of_manifoldMorseIndex_eq_add_one
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < f a → f x < c)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f a = manifoldMorseIndex 𝓘(ℝ, E) f b + 1)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) : a ≠ b ∧ f b < c := by
  have hab' : a ≠ b := by rintro rfl; omega
  have hfy := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hab' hy
  exact ⟨hab', hgap b (mem_criticalPoints_iff_mfderiv_eq_zero.2
    (hX.mfderiv_eq_zero_of_mem_stableSet hy.2)) (hfy.1.trans hfy.2)⟩

/-- **A trajectory down by one index starts above a separating level.** If every critical value of
`f` above `f b` lies above `c`, then the ends of a trajectory from a critical point `a` to `b` with
`ind a = ind b + 1` are distinct, and `c < f a`. -/
theorem ne_and_lt_apply_of_manifoldMorseIndex_eq_add_one
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f b < f x → c < f x)
    (hab : manifoldMorseIndex 𝓘(ℝ, E) f a = manifoldMorseIndex 𝓘(ℝ, E) f b + 1)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) : a ≠ b ∧ c < f a := by
  have hab' : a ≠ b := by rintro rfl; omega
  have hfy := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hab' hy
  exact ⟨hab', hgap a (mem_criticalPoints_iff_mfderiv_eq_zero.2
    (hX.mfderiv_eq_zero_of_mem_unstableSet hy.1)) (hfy.1.trans hfy.2)⟩

/-- **Trajectories lie between the critical values of their ends.** A point `y` whose orbit
converges to `a` in backward time and to `b` in forward time satisfies `f b ≤ f y ≤ f a`. Unlike
`mem_Ioo_of_mem_unstableSet_inter_stableSet`, this allows `a = b`, where `y = a`. -/
theorem mem_Icc_of_mem_unstableSet_inter_stableSet
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) : f y ∈ Icc (f b) (f a) :=
  ⟨Flow.le_of_mem_stableSet_of_antitone hy.2 hX.mdifferentiable.continuous.continuousAt
    (hX.antitone_flow y),
    Flow.le_of_mem_unstableSet_of_antitone hy.1 hX.mdifferentiable.continuous.continuousAt
      (hX.antitone_flow y)⟩

/-- Along a trajectory from a critical point `a` to a critical point `b`, every value of `f` other
than `f a` lies strictly between `f b` and `f a`. If `a = b` the trajectory is the constant one at
`a`, so there is no such value. -/
theorem mem_Ioo_of_apply_flow_ne (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (t : ℝ)
    (hne : f (hX.flow t y) ≠ f a) : f (hX.flow t y) ∈ Ioo (f b) (f a) := by
  by_cases hab : a = b
  · subst hab
    rw [hX.eq_of_mem_unstableSet_inter_stableSet hy,
      hX.flow_apply_of_mfderiv_eq_zero (hX.mfderiv_eq_zero_of_mem_stableSet hy.2)] at hne
    exact (hne rfl).elim
  · exact hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hab
      (hX.flow.isInvariant_unstableSet_inter_stableSet a b t hy)

/-- **A trajectory runs from `a` to `b`**: the unstable manifold `W^u(a)` meets the stable manifold
`W^s(b)`. Its reflexive and transitive closure `Relation.ReflTransGen hX.FlowsTo` relates `a` to `b`
when `b = a` or a finite chain of trajectories, broken at critical points, runs from `a` to `b`. -/
def FlowsTo (a b : M) : Prop :=
  (hX.flow.unstableSet a ∩ hX.flow.stableSet b).Nonempty

omit hX in
/-- A trajectory runs from `a` to `b` exactly when `W^u(a) ∩ W^s(b)` is nonempty. -/
theorem flowsTo_iff {hX : IsAdaptedPseudoGradient f X} {a b : M} :
    hX.FlowsTo a b ↔ (hX.flow.unstableSet a ∩ hX.flow.stableSet b).Nonempty :=
  Iff.rfl

omit hX in
/-- **Points below `p` are critical.** A point reached from `p` by a chain of trajectories is `p`
itself or a critical point of `f`, the forward limit of the last trajectory. -/
theorem eq_or_mfderiv_eq_zero_of_reflTransGen {hX : IsAdaptedPseudoGradient f X} {p q : M}
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) :
    q = p ∨ mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 := by
  rcases hpq.cases_tail with rfl | ⟨b, -, hbq⟩
  · exact Or.inl rfl
  · obtain ⟨y, -, hy⟩ := flowsTo_iff.1 hbq
    exact Or.inr (hX.mfderiv_eq_zero_of_mem_stableSet hy)

omit hX in
/-- **Finitely many points lie below `p`.** For a Morse function on a compact manifold, the points
reached from `p` by chains of trajectories form a finite set: besides `p` they are critical points
of `f`. -/
theorem finite_setOf_reflTransGen {hX : IsAdaptedPseudoGradient f X} (hf : IsMorse 𝓘(ℝ, E) f)
    (p : M) :
    {q | Relation.ReflTransGen hX.FlowsTo p q}.Finite := by
  refine (hf.finite_criticalPoints.insert p).subset fun q hq ↦ ?_
  rcases eq_or_mfderiv_eq_zero_of_reflTransGen hq with rfl | hq
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_criticalPoints_iff_mfderiv_eq_zero.2 hq)

omit hX in
/-- **The function strictly decreases along chains of trajectories.** If a chain of trajectories
runs from `p` to a different point `q`, then `f q < f p`. -/
theorem apply_lt_apply_of_reflTransGen {hX : IsAdaptedPseudoGradient f X} {p q : M}
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) (hqp : q ≠ p) :
    f q < f p :=
  -- A trajectory from `b` to `c ≠ b` lies strictly between their critical values.
  hpq.lt_of_forall_ne (fun _ _ hbc hbc' ↦
    let ⟨_, hy⟩ := flowsTo_iff.1 hbc
    have hy := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hbc' hy
    hy.1.trans hy.2) hqp

omit hX in
/-- **Chains of trajectories form a partial order.** If chains of trajectories run from `p` to `q`
and from `q` to `p`, then `p = q`. -/
theorem eq_of_reflTransGen_of_reflTransGen {hX : IsAdaptedPseudoGradient f X} {p q : M}
    (hpq : Relation.ReflTransGen hX.FlowsTo p q)
    (hqp : Relation.ReflTransGen hX.FlowsTo q p) :
    p = q := by
  by_contra hne
  exact (apply_lt_apply_of_reflTransGen hpq (Ne.symm hne)).asymm
    (apply_lt_apply_of_reflTransGen hqp hne)

omit hX in
/-- **The Morse index strictly decreases along chains of trajectories.** Under the Morse–Smale
condition, if a chain of trajectories runs from `p` to a different point `q`, then
`ind q < ind p`. -/
theorem IsMorseSmale.manifoldMorseIndex_lt_of_reflTransGen {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) (hqp : q ≠ p) :
    manifoldMorseIndex 𝓘(ℝ, E) f q < manifoldMorseIndex 𝓘(ℝ, E) f p :=
  hpq.lt_of_forall_ne (fun _ _ hbc hbc' ↦ h.manifoldMorseIndex_lt hf hbc'
    (flowsTo_iff.1 hbc)) hqp

omit hX in
/-- **The Morse index does not increase along chains of trajectories.** Under the Morse–Smale
condition, if a chain of trajectories runs from `p` to `q`, then `ind q ≤ ind p`. -/
theorem IsMorseSmale.manifoldMorseIndex_le_of_reflTransGen {hX : IsAdaptedPseudoGradient f X}
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {p q : M}
    (hpq : Relation.ReflTransGen hX.FlowsTo p q) :
    manifoldMorseIndex 𝓘(ℝ, E) f q ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rcases eq_or_ne q p with rfl | hqp
  · exact le_rfl
  · exact (h.manifoldMorseIndex_lt_of_reflTransGen hf hpq hqp).le

/-- **A trajectory crosses each intermediate level exactly once.** Along a trajectory from a
critical point `a` to a critical point `b` with `f b < f a`, the function `f` strictly decreases
from `f a` to `f b`, so it takes each value `c` with `f b < c < f a` at exactly one time. -/
theorem existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbc : f b < c) (hca : c < f a) :
    ∃! t : ℝ, f (hX.flow t y) = c := by
  -- This is the Morse–Bott statement for the pieces `{a}` and `{b}` on the levels `f a`, `f b`.
  have hB := hX.isBottAdaptedPseudoGradient
  have h := hB.existsUnique_flow_eq_of_mem_biUnion_unstableSet_inter_biUnion_stableSet (C := {a})
    (D := {b}) (by simp) (by simp)
    (by simpa [hX.isBottAdaptedPseudoGradient_flow] using hy) hbc hca
  rwa [hX.isBottAdaptedPseudoGradient_flow] at h

/-- **A trajectory crosses the middle level exactly once.** Along a trajectory from a critical
point `a` to a different critical point `b`, the function `f` takes the value `(f a + f b) / 2`
at exactly one time. -/
theorem existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) :
    ∃! t : ℝ, f (hX.flow t y) = (f a + f b) / 2 := by
  have hval := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hab hy
  exact hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy
    (by linarith [hval.1, hval.2]) (by linarith [hval.1, hval.2])

/-- **A point of a trajectory is determined by its orbit and its level.** Two points that lie on a
common orbit and a common level coincide, if one of them is on a trajectory between distinct
points. -/
theorem eq_of_flow_eq_of_value_eq {y' : M}
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {t t' : ℝ}
    (h : hX.flow t y = hX.flow t' y') (hv : f y = f y') : y = y' := by
  have hy' : y' = hX.flow (t - t') y := by
    rw [show t - t' = -t' + t by ring, Flow.map_add, h, ← Flow.map_add, neg_add_cancel,
      Flow.map_zero_apply]
  have h0 := (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hy).injective
    (show f (hX.flow (t - t') y) = f (hX.flow 0 y) by rw [← hy', Flow.map_zero_apply, hv])
  rw [hy', h0, Flow.map_zero_apply]

/-- **Following the flow from the middle level is a bijection.** Let `a ≠ b` be critical points
and `f b < c < f a`. Sending a point of the middle slice `W^u(a) ∩ W^s(b) ∩ {f = (f a + f b) / 2}`
to the point of its trajectory on the level `c` is a bijection onto the slice
`W^u(a) ∩ W^s(b) ∩ {f = c}`. -/
theorem bijOn_flow_levelCrossingTime_midpoint
    (hab : a ≠ b) (hbc : f b < c) (hca : c < f a) :
    BijOn (fun z ↦ hX.flow (Flow.levelCrossingTime hX.flow f c z) z)
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = (f a + f b) / 2})
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = c}) :=
  Flow.bijOn_flow_levelCrossingTime (hX.flow.isInvariant_unstableSet_inter_stableSet a b)
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hy)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_midpoint_of_mem_unstableSet_inter_stableSet hab
      hy).exists)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hbc
      hca).exists)

/-- **Level-crossing times depend continuously on the point.** Let `y` lie on a trajectory from a
critical point `a` to a different critical point `b`, and let `w` tend to `y`. If the orbit of each
`w i` meets the level of `y` at the time `σ i`, then `σ i` tends to `0`, the time at which the orbit
of `y` meets that level. -/
theorem tendsto_zero_of_flow_eq_of_mem_unstableSet_inter_stableSet {ι : Type*} {l : Filter ι}
    (hab : a ≠ b)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {w : ι → M} (hw : Tendsto w l (𝓝 y))
    {σ : ι → ℝ} (hσ : ∀ i, f (hX.flow (σ i) (w i)) = f y) : Tendsto σ l (𝓝 0) := by
  have hf := hX.mdifferentiable
  have hfw : ∀ t, Tendsto (fun i ↦ f (hX.flow t (w i))) l (𝓝 (f (hX.flow t y))) := fun t ↦
    ((hf.continuous.comp (hX.contMDiff_flow_apply t).continuous).tendsto y).comp hw
  have hanti := hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hy
  -- For `t ≠ 0`, the orbit of `w i` is eventually on the same side of the level at time `t` as
  -- the orbit of `y`; since `f` decreases along orbits, it crosses the level between `0` and `t`.
  refine tendsto_order.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : f y < f (hX.flow t y) := by simpa using hanti ht
    filter_upwards [(hfw t).eventually (lt_mem_nhds hlt)] with i hi
    by_contra! hle
    exact (hX.antitone_flow (w i) hle).not_gt ((hσ i).trans_lt hi)
  · have hlt : f (hX.flow t y) < f y := by simpa using hanti ht
    filter_upwards [(hfw t).eventually (gt_mem_nhds hlt)] with i hi
    by_contra! hle
    exact (hX.antitone_flow (w i) hle).not_gt (hi.trans_eq (hσ i).symm)

/-- **Level crossings converge along converging orbits.** Let `w` lie on a trajectory from `a` to
`b`, and `c` a value strictly between `f b` and `f a`. If `u i → w` and the orbit of `u i` meets
the level `c` at time `s i`, then the crossing points converge to the point where the orbit of `w`
meets the level `c`. -/
theorem exists_tendsto_flow_of_tendsto {w : M}
    (hw : w ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbc : f b < c)
    (hca : c < f a) {ι : Type*} {l : Filter ι} {u : ι → M} (hu : Tendsto u l (𝓝 w))
    {s : ι → ℝ} (hs : ∀ i, f (hX.flow (s i) (u i)) = c) :
    ∃ σ : ℝ, f (hX.flow σ w) = c ∧
      Tendsto (fun i ↦ hX.flow (s i) (u i)) l (𝓝 (hX.flow σ w)) := by
  have hab : a ≠ b := by rintro rfl; exact (hbc.trans hca).false
  obtain ⟨σ, hσ, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hw hbc hca
  -- Move everything to the crossing point `flow σ w`, where the crossing time is `0`.
  have hu' : Tendsto (fun i ↦ hX.flow σ (u i)) l (𝓝 (hX.flow σ w)) :=
    ((hX.flow.continuous continuous_const continuous_id).tendsto w).comp hu
  have ht := hX.tendsto_zero_of_flow_eq_of_mem_unstableSet_inter_stableSet hab
    (hX.flow.isInvariant_unstableSet_inter_stableSet a b σ hw) hu' (σ := fun i ↦ s i - σ)
    fun i ↦ by rw [← Flow.map_add, sub_add_cancel, hs, hσ]
  refine ⟨σ, hσ, ?_⟩
  simpa only [Function.comp_def, ← Flow.map_add, sub_add_cancel, zero_add] using
    ((hX.flow.continuous continuous_fst continuous_snd).tendsto (0, hX.flow σ w)).comp
      (ht.prodMk_nhds hu')

/-- **Level points depend continuously on the orbit.** Let `y` lie on a trajectory from a critical
point `a` to a different critical point `b`, whose orbit meets the level `c` at the time `σ`, and
let `w` tend to `y`. If the orbit of each `w i` meets the level `c` at the time `s i`, then these
level points tend to the level point of the orbit of `y`. -/
theorem tendsto_flow_of_flow_eq_of_mem_unstableSet_inter_stableSet {ι : Type*} {l : Filter ι}
    (hab : a ≠ b)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {σ : ℝ} (hσ : f (hX.flow σ y) = c)
    {w : ι → M} (hw : Tendsto w l (𝓝 y)) {s : ι → ℝ} (hs : ∀ i, f (hX.flow (s i) (w i)) = c) :
    Tendsto (fun i ↦ hX.flow (s i) (w i)) l (𝓝 (hX.flow σ y)) := by
  have hw' : Tendsto (fun i ↦ hX.flow σ (w i)) l (𝓝 (hX.flow σ y)) :=
    ((hX.contMDiff_flow_apply σ).continuous.tendsto y).comp hw
  -- Measured from the level point of `y`, the crossing times tend to `0`.
  have h0 := hX.tendsto_zero_of_flow_eq_of_mem_unstableSet_inter_stableSet hab
    (hX.flow.isInvariant_unstableSet_inter_stableSet a b σ hy) hw' (σ := fun i ↦ s i - σ)
    fun i ↦ by rw [← Flow.map_add, sub_add_cancel, hs, hσ]
  have hlim := (hX.contMDiff_flow_uncurry.continuous.tendsto ((0 : ℝ), hX.flow σ y)).comp
    (h0.prodMk_nhds hw')
  rw [Function.comp_def, Flow.map_zero_apply] at hlim
  exact hlim.congr fun i ↦ by rw [← Flow.map_add, sub_add_cancel]

/-- **Level points of orbits passing near a trajectory.** Let `y` lie on a trajectory from a
critical point `a` to a different critical point `b`, whose orbit meets the level `c` at the time
`σ`, and let the orbits of points `w i` pass, at the times `s i`, through points tending to `y`. If
the orbit of each `w i` meets the level `c` at the time `τ i`, then these level points tend to the
level point of the orbit of `y`. -/
theorem tendsto_flow_of_tendsto_flow_of_mem_unstableSet_inter_stableSet {ι : Type*}
    {l : Filter ι} (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {σ : ℝ}
    (hσ : f (hX.flow σ y) = c) {w : ι → M} {s τ : ι → ℝ}
    (hw : Tendsto (fun i ↦ hX.flow (s i) (w i)) l (𝓝 y))
    (hτ : ∀ i, f (hX.flow (τ i) (w i)) = c) :
    Tendsto (fun i ↦ hX.flow (τ i) (w i)) l (𝓝 (hX.flow σ y)) := by
  have hshift (i : ι) : hX.flow (τ i - s i) (hX.flow (s i) (w i)) = hX.flow (τ i) (w i) := by
    rw [← Flow.map_add, sub_add_cancel]
  simpa only [hshift] using hX.tendsto_flow_of_flow_eq_of_mem_unstableSet_inter_stableSet hab hy
    hσ hw (s := fun i ↦ τ i - s i) fun i ↦ by rw [hshift]; exact hτ i

/-- Orbits through points near a point `y` of a trajectory between distinct critical points cross
the level of `y` at times in `[-δ, δ]`. -/
theorem eventually_exists_mem_Icc_apply_flow_eq
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w in 𝓝 y, ∃ σ ∈ Icc (-δ) δ, f (hX.flow σ w) = f y := by
  have hf := hX.mdifferentiable
  have hanti := hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hy
  have hcont : ∀ t, Continuous fun w ↦ f (hX.flow t w) := fun t ↦
    hf.continuous.comp (hX.contMDiff_flow_apply t).continuous
  have h₁ : f (hX.flow δ y) < f y := by simpa using hanti hδ
  have h₂ : f y < f (hX.flow (-δ) y) := by simpa using hanti (neg_lt_zero.2 hδ)
  filter_upwards [(hcont δ).continuousAt.eventually (gt_mem_nhds h₁),
    (hcont (-δ)).continuousAt.eventually (lt_mem_nhds h₂)] with w hw₁ hw₂
  exact intermediate_value_Icc' (by linarith)
    (hf.continuous.comp (hX.flow.continuous continuous_id continuous_const)).continuousOn
    ⟨hw₁.le, hw₂.le⟩

/-- **The level point of an orbit depends continuously on the orbit.** Let `y` lie on a trajectory
between distinct critical points, with `f (flow σ₀ y) = c`. For points `w i` tending to `y` along
whose orbits `f` strictly decreases, the points where these orbits cross the level `c` tend to
`flow σ₀ y`. -/
theorem tendsto_flow_levelCrossingTime (hab : a ≠ b)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {σ₀ : ℝ}
    (hσ₀ : f (hX.flow σ₀ y) = c) {ι : Type*} {l : Filter ι} {w : ι → M}
    (hw : Tendsto w l (𝓝 y)) (hanti : ∀ᶠ i in l, StrictAnti fun t ↦ f (hX.flow t (w i))) :
    Tendsto (fun i ↦ hX.flow (Flow.levelCrossingTime hX.flow f c (w i)) (w i)) l
      (𝓝 (hX.flow σ₀ y)) := by
  set z := hX.flow σ₀ y
  have hz : z ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b :=
    hX.flow.isInvariant_unstableSet_inter_stableSet a b σ₀ hy
  have hw' : Tendsto (fun i ↦ hX.flow σ₀ (w i)) l (𝓝 z) :=
    ((hX.flow.continuous_toFun σ₀).tendsto y).comp hw
  set τ := fun i ↦ Flow.levelCrossingTime hX.flow f c (w i) - σ₀
  -- The crossing time of `w i` differs from `σ₀` by a crossing time of `flow σ₀ (w i)` near `0`.
  have hτ : ∀ δ > 0, ∀ᶠ i in l, τ i ∈ Icc (-δ) δ := fun δ hδ ↦ by
    filter_upwards [hw'.eventually (hX.eventually_exists_mem_Icc_apply_flow_eq hab hz hδ),
      hanti] with i ⟨σ, hσ, hσc⟩ hi
    rw [hσ₀, ← Flow.map_add] at hσc
    have := (Flow.eq_levelCrossingTime_iff hi ⟨_, hσc⟩).2 hσc
    simp only [τ, ← this, add_sub_cancel_right]
    exact hσ
  have hτ0 : Tendsto τ l (𝓝 0) := tendsto_order.2
    ⟨fun r hr ↦ (hτ (-r / 2) (by linarith)).mono fun i hi ↦ by linarith [hi.1],
      fun r hr ↦ (hτ (r / 2) (by linarith)).mono fun i hi ↦ by linarith [hi.2]⟩
  have h := (hX.flow.cont'.tendsto (0, z)).comp (hτ0.prodMk_nhds hw')
  simp only [Function.comp_def, Function.uncurry_apply_pair, Flow.map_zero_apply] at h
  refine h.congr fun i ↦ ?_
  rw [← Flow.map_add, sub_add_cancel]

/-- `W^u(a) ∩ W^s(b)` is invariant under the flow of `X` seen as a Morse–Bott pseudo-gradient,
which is the same flow. -/
private theorem isInvariant_bott_unstableSet_inter_stableSet :
    IsInvariant hX.isBottAdaptedPseudoGradient.flow
      (hX.flow.unstableSet a ∩ hX.flow.stableSet b) := by
  rw [hX.isBottAdaptedPseudoGradient_flow]
  exact hX.flow.isInvariant_unstableSet_inter_stableSet a b

/-- **The tangent space of `W^u(a) ∩ W^s(b)` and `ker df_y` span.** At a point `y` of
`W^u(a) ∩ W^s(b)`, these two subspaces span the tangent space of `M`. When `a ≠ b`, `f` is not
critical at `y`, and the kernel is the tangent space of the level of `f` through `y`, so the level
is transverse to `W^u(a) ∩ W^s(b)`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_sup_ker_eq_top
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) :
    Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a ∩ hX.flow.stableSet b) y) ⊔
      (mvfderiv 𝓘(ℝ, E) f y).ker = ⊤ :=
  -- This is the Morse–Bott statement for the invariant set `W^u(a) ∩ W^s(b)`.
  hX.isBottAdaptedPseudoGradient.span_mtangentConeAt_sup_ker_eq_top_of_isInvariant
    hX.isInvariant_bott_unstableSet_inter_stableSet hy

/-- Under transversality, the level slice through `y` is cut out of `W^u(a) ∩ W^s(b)` by a
transverse regular level set: it is flattened by a chart of the maximal atlas, and its tangent
space is that of `W^u(a) ∩ W^s(b)` cut by `ker df_y`. -/
private theorem level_slice (hf : IsMorse 𝓘(ℝ, E) f) (hab : a ≠ b)
    (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤)
    (hyc : f y = c) :
    (∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a ∩ hX.flow.stableSet b) y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E)
        (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})) ∧
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) y) =
      Submodule.span ℝ
          (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a ∩ hX.flow.stableSet b) y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker := by
  obtain ⟨q, hyq, hq, hs⟩ := hX.exists_unstableSet_inter_stableSet_chart hX hf hy htr
  -- This is the Morse–Bott level slice of the invariant set `W^u(a) ∩ W^s(b)`.
  have hT := hX.isInvariant_bott_unstableSet_inter_stableSet (a := a) (b := b)
  have hy0 := hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab hy
  exact ⟨hX.isBottAdaptedPseudoGradient.exists_isSliceChart_inter_level_of_isInvariant
      hf.contMDiff hT hy hy0 hq hyq hs hyc,
    hX.isBottAdaptedPseudoGradient.span_mtangentConeAt_inter_level_of_isInvariant
      hf.contMDiff hT hy hy0 hq hyq hs hyc⟩

/-- **The level slice of a transverse intersection is an embedded submanifold.** If the unstable
manifold of a critical point `a` and the stable manifold of a different critical point `b` meet
transversally at `y`, and `f y = c`, then near `y` a chart of the maximal atlas flattens the level
slice `W^u(a) ∩ W^s(b) ∩ {f = c}` onto the intersection of the tangent spaces of `W^u(a)` and
`W^s(b)` with `ker df_y`. -/
theorem exists_unstableSet_inter_stableSet_level_chart (hf : IsMorse 𝓘(ℝ, E) f)
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤)
    (hyc : f y = c) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
      q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q ((Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊓
          Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) ⊓
          (mvfderiv 𝓘(ℝ, E) f y).ker : Submodule ℝ E) : Set E)
        (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) := by
  obtain ⟨⟨q, hyq, hq, hs⟩, -⟩ := hX.level_slice hf hab hy htr hyc
  rw [hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hy htr] at hs
  exact ⟨q, hyq, hq, hs⟩

/-- **The tangent space of a transverse level slice.** If the unstable manifold of a critical point
`a` and the stable manifold of a different critical point `b` meet transversally at `y`, and
`f y = c`, then the tangent space of the level slice `W^u(a) ∩ W^s(b) ∩ {f = c}` at `y` is the
intersection of the tangent spaces of `W^u(a)` and `W^s(b)` with `ker df_y`. -/
theorem span_mtangentConeAt_unstableSet_inter_stableSet_level (hf : IsMorse 𝓘(ℝ, E) f)
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤)
    (hyc : f y = c) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) y) =
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊓
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) ⊓
        (mvfderiv 𝓘(ℝ, E) f y).ker := by
  rw [(hX.level_slice hf hab hy htr hyc).2,
    hX.span_mtangentConeAt_unstableSet_inter_stableSet hX hf hy htr]

/-- **The level slice has dimension the index difference minus one.** If the unstable manifold of a
critical point `a` and the stable manifold of a different critical point `b` meet transversally at
`y`, then the tangent space at `y` of the level slice `W^u(a) ∩ W^s(b) ∩ {f = f y}` has dimension
`ind a - ind b - 1`. -/
theorem finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hab : a ≠ b) (hy : y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b)
    (htr : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤)
    (hyc : f y = c) :
    Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
        (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) y)) +
      manifoldMorseIndex 𝓘(ℝ, E) f b + 1 = manifoldMorseIndex 𝓘(ℝ, E) f a := by
  rw [(hX.level_slice hf hab hy htr hyc).2]
  -- Cutting by the hyperplane `ker df_y`, which misses the velocity `X y`, drops one dimension.
  have hcut :=
    hX.isBottAdaptedPseudoGradient.finrank_span_mtangentConeAt_inf_ker_add_one_of_isInvariant
      hX.isInvariant_bott_unstableSet_inter_stableSet hy
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab hy)
  have hW :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_add_manifoldMorseIndex hX hf hy htr
  omega

/-- **Index-difference-one level slices are discrete.** If the Morse indices of critical points `a`
and `b` differ by one and the unstable manifold of `a` meets the stable manifold of `b`
transversally at every point of the level slice `W^u(a) ∩ W^s(b) ∩ {f = c}`, then the slice is
discrete: each of the trajectories it parametrizes is isolated. -/
theorem isDiscrete_unstableSet_inter_stableSet_level (hf : IsMorse 𝓘(ℝ, E) f)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = manifoldMorseIndex 𝓘(ℝ, E) f b + 1)
    (htr : ∀ y ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c},
      Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet a) y) ⊔
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet b) y) = ⊤) :
    IsDiscrete (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) := by
  have hab : a ≠ b := by rintro rfl; omega
  refine isDiscrete_of_forall_exists_isSliceChart_zero (F := E) fun y hy ↦ ?_
  have htry := htr y hy
  obtain ⟨hyab, hyc⟩ := hy
  -- The slice is zero-dimensional, so the chart at `y` flattens it onto the point `0`.
  have hdim :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf
      hab hyab htry hyc
  obtain ⟨q, hyq, -, hq⟩ :=
    hX.exists_unstableSet_inter_stableSet_level_chart hf hab hyab htry hyc
  have h0 : Module.finrank ℝ (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) y)) = 0 := by
    omega
  rw [← hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hab hyab htry hyc,
    Submodule.finrank_eq_zero.1 h0, Submodule.bot_coe] at hq
  exact ⟨q, hyq, hq⟩

omit hX in
/-- **Linear-slice charts of a level slice.** Under the Morse–Smale condition, a nonempty level
slice `W^u(a) ∩ W^s(b) ∩ {f = c}` of trajectories between distinct critical points is flattened
near each of its points, by smooth charts of `M` with values in `L × N`, onto `L × {0}`, for a
subspace `L` of `E` of dimension `ind a - ind b - 1` and a closed complement `N`. -/
theorem IsMorseSmale.exists_linearSliceCharts_level
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hab : a ≠ b) (hne : (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}).Nonempty) :
    ∃ L N : Submodule ℝ E, Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∃ e : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) →
          OpenPartialHomeomorph M (L × N),
        (∀ y, IsSliceChart (e y) ((univ : Set L) ×ˢ ({0} : Set N))
          (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})) ∧
        (∀ y, (y : M) ∈ (e y).source) ∧
        (∀ y, ∀ z ∈ (e y).source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, L × N) ∞ (e y) z) ∧
        ∀ y, ∀ z ∈ (e y).target, ContMDiffAt 𝓘(ℝ, L × N) 𝓘(ℝ, E) ∞ (e y).symm z := by
  obtain ⟨y₀, hy₀, hy₀c⟩ := hne
  have hdim₀ :=
    hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf
      hab hy₀ (h.span_mtangentConeAt_sup_eq_top hy₀) hy₀c
  -- Every tangent space of the slice has dimension `ind a - ind b - 1`; model it on one of them.
  obtain ⟨N, hcompl, hcharts⟩ := exists_linearSubspaceCharts_of_finrankSubspaceCharts
    (L := Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E)
      (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) y₀))
    (s := hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})
    (I := 𝓘(ℝ, E)) (n := ∞) fun y hy ↦ by
      obtain ⟨hyab, hyc⟩ := hy
      have htry := h.span_mtangentConeAt_sup_eq_top hyab
      obtain ⟨q, hyq, hq, hs⟩ :=
        hX.exists_unstableSet_inter_stableSet_level_chart hf hab hyab htry hyc
      have hdim :=
        hX.finrank_span_mtangentConeAt_unstableSet_inter_stableSet_level_add_manifoldMorseIndex hf
          hab hyab htry hyc
      rw [hX.span_mtangentConeAt_unstableSet_inter_stableSet_level hf hab hyab htry hyc] at hdim
      exact ⟨q, _, hyq, fun z hz ↦ contMDiffAt_of_mem_maximalAtlas hq hz,
        fun z hz ↦ contMDiffAt_symm_of_mem_maximalAtlas hq hz, isSliceChart_iff.1 hs, by omega⟩
  exact ⟨_, N, hdim₀, exists_linearSliceCharts_of_linearSubspaceCharts hcompl hcharts⟩

omit hX in
/-- **Spaces of unparametrized trajectories are manifolds.** Under the Morse–Smale condition, if
some trajectory from a critical point `a` to a different critical point `b` crosses the level
`{f = c}`, then the level slice `W^u(a) ∩ W^s(b) ∩ {f = c}` carries a smooth manifold structure,
modelled on a subspace of dimension `ind a - ind b - 1`, with its subspace topology and a smooth
inclusion into `M`. -/
theorem IsMorseSmale.exists_unstableSet_inter_stableSet_level_isManifold
    {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hab : a ≠ b) (hne : (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}).Nonempty) :
    ∃ L : Submodule ℝ E,
      Module.finrank ℝ L + manifoldMorseIndex 𝓘(ℝ, E) f b + 1 =
        manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∃ C : ChartedSpace L ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}),
        letI := C
        IsManifold 𝓘(ℝ, L) ∞ ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) ∧
        ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, E) ∞
          (Subtype.val : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) → M) := by
  obtain ⟨L, N, hL, e, he, hcover, hs, hi⟩ := h.exists_linearSliceCharts_level hf hab hne
  exact ⟨L, hL, linearSliceChartedSpace e he hcover,
    isManifold_linearSliceChartedSpace e he hs hi hcover,
    contMDiff_subtypeVal_linearSliceChartedSpace e he hi hcover⟩

/-! ### Points of an orbit on a level -/

section LevelPoint

/-- The orbit of a point of `W^u(p)` below the level `c < f p` meets that level. -/
theorem exists_flow_eq_of_mem_unstableSet {p x : M}
    (hx : x ∈ hX.flow.unstableSet p) {c : ℝ} (hcp : c < f p) (hxc : f x < c) :
    ∃ t, f (hX.flow t x) = c := by
  obtain ⟨a, hpa, hxa⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx
    (ne_of_apply_ne f (hxc.trans hcp).ne)
  exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxa
    ((hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa hxa).1.trans hxc) hcp).exists

/-- The orbit of a point of `W^s(r)` above the level `c > f r` meets that level. -/
theorem exists_flow_eq_of_mem_stableSet {r x : M}
    (hx : x ∈ hX.flow.stableSet r) {c : ℝ} (hrc : f r < c) (hcx : c < f x) :
    ∃ t, f (hX.flow t x) = c := by
  obtain ⟨b, hbr, hxb⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hx
    (ne_of_apply_ne f (hrc.trans hcx).ne')
  exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxb hrc
    (hcx.trans (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr hxb).2)).exists

/-- The orbit of a point of `W^u(p)` below the level `c < f p` meets that level, and `f` strictly
decreases along it. -/
theorem strictAnti_flow_and_exists_flow_eq_of_mem_unstableSet {p x : M}
    (hx : x ∈ hX.flow.unstableSet p) {c : ℝ} (hcp : c < f p) (hxc : f x < c) :
    (StrictAnti fun t ↦ f (hX.flow t x)) ∧ ∃ t, f (hX.flow t x) = c := by
  obtain ⟨a, hpa, hxa⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx
    (ne_of_apply_ne f (hxc.trans hcp).ne)
  exact ⟨hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpa hxa,
    hX.exists_flow_eq_of_mem_unstableSet hx hcp hxc⟩

/-- The orbit of a point of `W^s(r)` above the level `c > f r` meets that level, and `f` strictly
decreases along it. -/
theorem strictAnti_flow_and_exists_flow_eq_of_mem_stableSet {r x : M}
    (hx : x ∈ hX.flow.stableSet r) {c : ℝ} (hrc : f r < c) (hcx : c < f x) :
    (StrictAnti fun t ↦ f (hX.flow t x)) ∧ ∃ t, f (hX.flow t x) = c := by
  obtain ⟨b, hbr, hxb⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hx
    (ne_of_apply_ne f (hrc.trans hcx).ne')
  exact ⟨hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hbr hxb,
    hX.exists_flow_eq_of_mem_stableSet hx hrc hcx⟩

/-- The point of the orbit of `x` on the level `c`, at the crossing time
`Flow.levelCrossingTime`, when the orbit meets that level, and `x` otherwise. -/
noncomputable def levelPoint (c : ℝ) (x : M) : M :=
  hX.flow (Flow.levelCrossingTime hX.flow f c x) x

/-- The level point is the point of the orbit at the crossing time. -/
theorem levelPoint_def (c : ℝ) (x : M) :
    hX.levelPoint c x = hX.flow (Flow.levelCrossingTime hX.flow f c x) x :=
  (rfl)

/-- The level point of `x` lies in an unstable set exactly when `x` does: it is a point of the
orbit of `x`. -/
theorem levelPoint_mem_unstableSet_iff (c : ℝ) {x p : M} :
    hX.levelPoint c x ∈ hX.flow.unstableSet p ↔ x ∈ hX.flow.unstableSet p := by
  rw [levelPoint_def]
  exact Flow.apply_mem_unstableSet_iff _ _

/-- When the orbit of `x` meets the level `c`, its level point lies on that level. -/
theorem apply_levelPoint {c : ℝ} {x : M} (h : ∃ t, f (hX.flow t x) = c) :
    f (hX.levelPoint c x) = c :=
  Flow.apply_flow_levelCrossingTime h

/-- When the orbit of `x` never meets the level `c`, its level point is `x` itself. -/
theorem levelPoint_of_forall_ne {c : ℝ} {x : M} (h : ∀ t, f (hX.flow t x) ≠ c) :
    hX.levelPoint c x = x := by
  rw [levelPoint_def, Flow.levelCrossingTime_of_forall_ne h, Flow.map_zero_apply]

/-- Along a trajectory between distinct critical points, the level point is the unique point of
the orbit on the level. -/
theorem levelPoint_eq {a b x : M} (hab : a ≠ b)
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {t c : ℝ}
    (ht : f (hX.flow t x) = c) : hX.levelPoint c x = hX.flow t x :=
  congrArg (hX.flow · x) ((Flow.eq_levelCrossingTime_iff
    (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hx) ⟨t, ht⟩).2 ht).symm

/-- A point of a trajectory between distinct critical points that lies on the level `c` is its own
level point. -/
theorem levelPoint_eq_self {a b x : M} (hab : a ≠ b)
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {c : ℝ} (hc : f x = c) :
    hX.levelPoint c x = x := by
  rw [hX.levelPoint_eq hab hx (t := 0) (by rwa [Flow.map_zero_apply]), Flow.map_zero_apply]

/-- On a trajectory between distinct critical points crossing the level `c`, the level point lies
on the trajectory and on the level. -/
theorem mapsTo_levelPoint {a b : M} (hab : a ≠ b) {c : ℝ} (hbc : f b < c) (hca : c < f a) :
    MapsTo (hX.levelPoint c) (hX.flow.unstableSet a ∩ hX.flow.stableSet b)
      (hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {z | f z = c}) := fun z hz ↦ by
  obtain ⟨s, hs, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hz hbc hca
  rw [hX.levelPoint_eq hab hz hs]
  exact ⟨hX.flow.isInvariant_unstableSet_inter_stableSet a b s hz, hs⟩

/-- **The level point is a bijection between slices.** Let `a ≠ b` be critical points and
`f b < c < f a`. The level point is a bijection from the middle slice
`W^u(a) ∩ W^s(b) ∩ {f = (f a + f b) / 2}` onto the slice `W^u(a) ∩ W^s(b) ∩ {f = c}`. -/
theorem bijOn_levelPoint_midpoint {a b : M} (hab : a ≠ b) {c : ℝ} (hbc : f b < c)
    (hca : c < f a) :
    BijOn (hX.levelPoint c)
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = (f a + f b) / 2})
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = c}) :=
  (hX.bijOn_flow_levelCrossingTime_midpoint hab hbc hca).congr fun z _ ↦
    (hX.levelPoint_def c z).symm

/-- **A level point determines its trajectory.** Points of the middle slices of trajectories from
`a` to `b` and from `a'` to `b'`, all crossing the level `c`, with a common level point on `c`
coincide, and so do their ends. -/
theorem eq_of_levelPoint_eq_of_mem_midpoint {a b a' b' z z' : M} {c : ℝ} (hab : a ≠ b)
    (hbc : f b < c) (hca : c < f a) (ha'b' : a' ≠ b') (hb'c : f b' < c) (hca' : c < f a')
    (hz : z ∈ (hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = (f a + f b) / 2})
    (hz' : z' ∈ (hX.flow.unstableSet a' ∩ hX.flow.stableSet b') ∩
      {z | f z = (f a' + f b') / 2})
    (h : hX.levelPoint c z = hX.levelPoint c z') : a = a' ∧ b = b' ∧ z = z' := by
  obtain ⟨hw, -⟩ := hX.mapsTo_levelPoint hab hbc hca hz.1
  obtain ⟨hw', -⟩ := hX.mapsTo_levelPoint ha'b' hb'c hca' hz'.1
  rw [← h] at hw'
  obtain rfl : a = a' := by
    by_contra hne
    exact (Flow.disjoint_unstableSet hne).notMem_of_mem_left hw.1 hw'.1
  obtain rfl : b = b' := by
    by_contra hne
    exact (Flow.disjoint_stableSet hne).notMem_of_mem_left hw.2 hw'.2
  exact ⟨rfl, rfl, (hX.bijOn_levelPoint_midpoint hab hbc hca).injOn hz hz' h⟩

/-- Moving a point of a trajectory between distinct critical points along its orbit does not move
its level point, when the orbit crosses the level. -/
theorem levelPoint_flow {a b x : M} (hab : a ≠ b)
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {c : ℝ}
    (hex : ∃ t, f (hX.flow t x) = c) (t : ℝ) :
    hX.levelPoint c (hX.flow t x) = hX.levelPoint c x := by
  obtain ⟨s, hs⟩ := hex
  exact (Flow.flow_levelCrossingTime_flow
    (hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hab hx) hs t).trans
      (hX.levelPoint_eq hab hx hs).symm

/-- **Level points converge.** If points `u i` whose orbits meet the level `c` converge to a point
`w` of a trajectory from `a` to `b` crossing that level, then their level points converge to that
of `w`. -/
theorem tendsto_levelPoint {a b w : M}
    (hw : w ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {c : ℝ} (hbc : f b < c)
    (hca : c < f a) {ι : Type*} {l : Filter ι} {u : ι → M} (hu : Tendsto u l (𝓝 w))
    (hex : ∀ᶠ i in l, ∃ t, f (hX.flow t (u i)) = c) :
    Tendsto (fun i ↦ hX.levelPoint c (u i)) l (𝓝 (hX.levelPoint c w)) := by
  have hab : a ≠ b := by rintro rfl; exact (hbc.trans hca).false
  set T := {i | ∃ t, f (hX.flow t (u i)) = c}
  rw [← tendsto_comap'_iff (i := ((↑) : T → ι)) (by rwa [Subtype.range_coe])]
  obtain ⟨σ, hσ, hlim⟩ := hX.exists_tendsto_flow_of_tendsto hw hbc hca (hu.comp tendsto_comap)
    (s := fun i : T ↦ Flow.levelCrossingTime hX.flow f c (u i))
    fun i ↦ Flow.apply_flow_levelCrossingTime i.property
  rw [hX.levelPoint_eq hab hw hσ]
  exact hlim

/-- **Reversing the pseudo-gradient.** On a trajectory between distinct critical points crossing
the level `c` of `f`, the level point for `-X` on the level `-c` of `-f` is the level point for
`X` on the level `c`. -/
theorem levelPoint_neg (hf : IsMorse 𝓘(ℝ, E) f) {a b x : M} (hab : a ≠ b)
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {c : ℝ}
    (hex : ∃ t, f (hX.flow t x) = c) :
    (hX.neg hf).levelPoint (-c) x = hX.levelPoint c x := by
  obtain ⟨t, ht⟩ := hex
  have hx' : x ∈ (hX.neg hf).flow.unstableSet b ∩ (hX.neg hf).flow.stableSet a := by
    rw [← hX.stableSet_eq_unstableSet_neg hf, ← hX.unstableSet_eq_stableSet_neg hf]
    exact ⟨hx.2, hx.1⟩
  have hneg (s : ℝ) : (hX.neg hf).flow s x = hX.flow (-s) x := by
    rw [hX.neg_flow hf, Flow.reverse_apply]
  rw [hX.levelPoint_eq hab hx ht, (hX.neg hf).levelPoint_eq hab.symm hx' (t := -t)
    (by rw [hneg, neg_neg, Pi.neg_apply, ht]), hneg, neg_neg]

/-- The upper level point of `x` at `c`: the point `x` itself when `c ≤ f x`, and otherwise the
level point `levelPoint c x`. It lies on the level `max (f x) c` when the orbit of `x` meets the
level `c` (as on `W^u(p)` for `c < f p`), and is `x` otherwise. -/
noncomputable def upperLevelPoint (c : ℝ) (x : M) : M :=
  if c ≤ f x then x else hX.levelPoint c x

/-- The lower level point of `x` at `c`: the point `x` itself when `f x ≤ c`, and otherwise the
level point `levelPoint c x`. It lies on the level `min (f x) c` when the orbit of `x` meets the
level `c` (as on `W^s(r)` for `f r < c`), and is `x` otherwise. -/
noncomputable def lowerLevelPoint (c : ℝ) (x : M) : M :=
  if f x ≤ c then x else hX.levelPoint c x

/-- At or above the level, the upper level point is the point itself. -/
theorem upperLevelPoint_of_le {c : ℝ} {x : M} (h : c ≤ f x) : hX.upperLevelPoint c x = x :=
  ite_eq_left h

/-- Below the level, the upper level point is the level point. -/
theorem upperLevelPoint_of_lt {c : ℝ} {x : M} (h : f x < c) :
    hX.upperLevelPoint c x = hX.levelPoint c x :=
  ite_eq_right h.not_ge

/-- At or below the level, the lower level point is the point itself. -/
theorem lowerLevelPoint_of_le {c : ℝ} {x : M} (h : f x ≤ c) : hX.lowerLevelPoint c x = x :=
  ite_eq_left h

/-- Above the level, the lower level point is the level point. -/
theorem lowerLevelPoint_of_lt {c : ℝ} {x : M} (h : c < f x) :
    hX.lowerLevelPoint c x = hX.levelPoint c x :=
  ite_eq_right h.not_ge

/-- **The upper level point is the point of the orbit on the level.** If a point `x` of `W^u(p)`
lies below the level `c < f p`, and `w` is a point of its orbit on that level, then `w` is the upper
level point of `x`. -/
theorem upperLevelPoint_eq_of_flow_eq {p x w : M} (hx : x ∈ hX.flow.unstableSet p) {c : ℝ}
    (hcp : c < f p) (hxc : f x < c) (hw : f w = c) {t : ℝ} (ht : hX.flow t w = x) :
    hX.upperLevelPoint c x = w := by
  obtain ⟨a, hpa, hxa⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx
    (ne_of_apply_ne f (hxc.trans hcp).ne)
  rw [hX.upperLevelPoint_of_lt hxc, hX.levelPoint_eq hpa hxa (t := -t)
    (by rw [← ht, Flow.map_neg_apply_map, hw]), ← ht, Flow.map_neg_apply_map]

/-- **The lower level point is the point of the orbit on the level.** If a point `x` of `W^s(r)`
lies above the level `c > f r`, and `w` is a point of its orbit on that level, then `w` is the lower
level point of `x`. -/
theorem lowerLevelPoint_eq_of_flow_eq {r x w : M} (hx : x ∈ hX.flow.stableSet r) {c : ℝ}
    (hrc : f r < c) (hcx : c < f x) (hw : f w = c) {t : ℝ} (ht : hX.flow t w = x) :
    hX.lowerLevelPoint c x = w := by
  obtain ⟨b, hbr, hxb⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hx
    (ne_of_apply_ne f (hrc.trans hcx).ne')
  rw [hX.lowerLevelPoint_of_lt hcx, hX.levelPoint_eq hbr hxb (t := -t)
    (by rw [← ht, Flow.map_neg_apply_map, hw]), ← ht, Flow.map_neg_apply_map]

/-- **The upper level point lies on the level.** If a point `x` of `W^u(p)` lies below the level
`c < f p`, its upper level point lies on that level. -/
theorem apply_upperLevelPoint_of_mem_unstableSet {p x : M} (hx : x ∈ hX.flow.unstableSet p)
    {c : ℝ} (hcp : c < f p) (hxc : f x < c) : f (hX.upperLevelPoint c x) = c := by
  rw [hX.upperLevelPoint_of_lt hxc, hX.apply_levelPoint (hX.exists_flow_eq_of_mem_unstableSet hx
    hcp hxc)]

/-- **The lower level point lies on the level.** If a point `x` of `W^s(r)` lies above the level
`c > f r`, its lower level point lies on that level. -/
theorem apply_lowerLevelPoint_of_mem_stableSet {r x : M} (hx : x ∈ hX.flow.stableSet r)
    {c : ℝ} (hrc : f r < c) (hcx : c < f x) : f (hX.lowerLevelPoint c x) = c := by
  rw [hX.lowerLevelPoint_of_lt hcx, hX.apply_levelPoint (hX.exists_flow_eq_of_mem_stableSet hx
    hrc hcx)]

/-- **The upper level point lies on the level `max (f x) c`.** For a point `x` of `W^u(p)` and a
level `c < f p`. -/
theorem apply_upperLevelPoint_eq_max {p x : M} (hx : x ∈ hX.flow.unstableSet p) {c : ℝ}
    (hcp : c < f p) : f (hX.upperLevelPoint c x) = max (f x) c := by
  rcases le_or_gt c (f x) with hcx | hxc
  · rw [hX.upperLevelPoint_of_le hcx, max_eq_left hcx]
  · rw [hX.apply_upperLevelPoint_of_mem_unstableSet hx hcp hxc, max_eq_right hxc.le]

/-- **The lower level point lies on the level `min (f x) c`.** For a point `x` of `W^s(r)` and a
level `c > f r`. -/
theorem apply_lowerLevelPoint_eq_min {r x : M} (hx : x ∈ hX.flow.stableSet r) {c : ℝ}
    (hrc : f r < c) : f (hX.lowerLevelPoint c x) = min (f x) c := by
  rcases le_or_gt (f x) c with hxc | hcx
  · rw [hX.lowerLevelPoint_of_le hxc, min_eq_left hxc]
  · rw [hX.apply_lowerLevelPoint_of_mem_stableSet hx hrc hcx, min_eq_right hcx.le]

/-- **The upper level point is the point of the orbit on the level `max (f x) c`.** For a point `x`
of `W^u(p)` and a level `c < f p`, a point `w` of the orbit of `x` with `f w = max (f x) c` is the
upper level point of `x` at `c`. -/
theorem upperLevelPoint_eq_of_apply_eq_max {p x w : M} (hx : x ∈ hX.flow.unstableSet p) {c : ℝ}
    (hcp : c < f p) {t : ℝ} (ht : hX.flow t x = w) (hw : f w = max (f x) c) :
    hX.upperLevelPoint c x = w := by
  rcases le_or_gt c (f x) with hcx | hxc
  · rw [max_eq_left hcx, ← ht] at hw
    rw [hX.upperLevelPoint_of_le hcx, ← ht, hX.flow_eq_self_of_apply_flow_eq hw]
  · rw [max_eq_right hxc.le] at hw
    exact hX.upperLevelPoint_eq_of_flow_eq hx hcp hxc hw (t := -t)
      (by rw [← ht, Flow.map_neg_apply_map])

/-- **The lower level point is the point of the orbit on the level `min (f x) c`.** For a point `x`
of `W^s(r)` and a level `c > f r`, a point `w` of the orbit of `x` with `f w = min (f x) c` is the
lower level point of `x` at `c`. -/
theorem lowerLevelPoint_eq_of_apply_eq_min {r x w : M} (hx : x ∈ hX.flow.stableSet r) {c : ℝ}
    (hrc : f r < c) {t : ℝ} (ht : hX.flow t x = w) (hw : f w = min (f x) c) :
    hX.lowerLevelPoint c x = w := by
  rcases le_or_gt (f x) c with hxc | hcx
  · rw [min_eq_left hxc, ← ht] at hw
    rw [hX.lowerLevelPoint_of_le hxc, ← ht, hX.flow_eq_self_of_apply_flow_eq hw]
  · rw [min_eq_right hcx.le] at hw
    exact hX.lowerLevelPoint_eq_of_flow_eq hx hrc hcx hw (t := -t)
      (by rw [← ht, Flow.map_neg_apply_map])

/-- The orbit of the upper level point of `x` passes through `x`. -/
theorem exists_flow_upperLevelPoint_eq (c : ℝ) (x : M) :
    ∃ t, hX.flow t (hX.upperLevelPoint c x) = x := by
  rcases le_or_gt c (f x) with hcx | hxc
  · exact ⟨0, by rw [hX.upperLevelPoint_of_le hcx, Flow.map_zero_apply]⟩
  · exact ⟨-Flow.levelCrossingTime hX.flow f c x, by
      rw [hX.upperLevelPoint_of_lt hxc, levelPoint_def, Flow.map_neg_apply_map]⟩

/-- **The upper level point of `x` lies on the orbit of `x`.** -/
theorem exists_upperLevelPoint_eq_flow (c : ℝ) (x : M) :
    ∃ t, hX.upperLevelPoint c x = hX.flow t x := by
  obtain ⟨t, ht⟩ := hX.exists_flow_upperLevelPoint_eq c x
  have hm := congrArg (hX.flow (-t)) ht
  rw [Flow.map_neg_apply_map] at hm
  exact ⟨-t, hm⟩

/-- **Points of one orbit have the same upper level point on a level above both.** For a point
`x` of `W^u(p)` and a level `c < f p` at or above both `x` and a point `flow s x` of its orbit,
the upper level points of `x` and of `flow s x` at `c` agree: both are the point of the orbit on
the level `c`. -/
theorem upperLevelPoint_flow {p x : M} (hx : x ∈ hX.flow.unstableSet p) {c : ℝ} (hcp : c < f p)
    (hxc : f x ≤ c) {s : ℝ} (hsc : f (hX.flow s x) ≤ c) :
    hX.upperLevelPoint c (hX.flow s x) = hX.upperLevelPoint c x := by
  obtain ⟨r, hr⟩ := hX.exists_upperLevelPoint_eq_flow c x
  refine hX.upperLevelPoint_eq_of_apply_eq_max ((Flow.apply_mem_unstableSet_iff _ s).2 hx) hcp
    (t := r - s) ?_ ?_
  · rw [← Flow.map_add, sub_add_cancel, hr]
  · rw [hX.apply_upperLevelPoint_eq_max hx hcp, max_eq_right hxc, max_eq_right hsc]

/-- **The upper level point of a point of `W^u(p) ∩ W^s(q)` lies in `W^u(p) ∩ W^s(q)`.** -/
theorem upperLevelPoint_mem_unstableSet_inter_stableSet {p q x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (c : ℝ) :
    hX.upperLevelPoint c x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q := by
  obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow c x
  exact ht ▸ hX.flow.isInvariant_unstableSet_inter_stableSet _ _ t hx

/-- **The upper level point of `x` lies in `W^s(q)` exactly when `x` does.** -/
theorem upperLevelPoint_mem_stableSet_iff {q : M} (c : ℝ) (x : M) :
    hX.upperLevelPoint c x ∈ hX.flow.stableSet q ↔ x ∈ hX.flow.stableSet q := by
  obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow c x
  rw [ht]
  exact Flow.apply_mem_stableSet_iff _ _

/-- **The upper level point of `x` lies in `W^u(p)` exactly when `x` does.** -/
theorem upperLevelPoint_mem_unstableSet_iff {p : M} (c : ℝ) (x : M) :
    hX.upperLevelPoint c x ∈ hX.flow.unstableSet p ↔ x ∈ hX.flow.unstableSet p := by
  obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow c x
  rw [ht]
  exact Flow.apply_mem_unstableSet_iff _ _

/-- **Moving up to a level through a lower one.** For a point `q` of `W^u(p)` and levels
`c₁ ≤ c₂ < f p`, the upper level point on `c₂` of the upper level point of `q` on `c₁` is the upper
level point of `q` on `c₂`. -/
theorem upperLevelPoint_upperLevelPoint {p q : M} (hq : q ∈ hX.flow.unstableSet p) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) (hc₂ : c₂ < f p) :
    hX.upperLevelPoint c₂ (hX.upperLevelPoint c₁ q) = hX.upperLevelPoint c₂ q := by
  obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow c₁ q
  obtain ⟨s, hs⟩ := hX.exists_upperLevelPoint_eq_flow c₂ q
  have hu : hX.upperLevelPoint c₁ q ∈ hX.flow.unstableSet p :=
    (hX.upperLevelPoint_mem_unstableSet_iff _ _).2 hq
  refine hX.upperLevelPoint_eq_of_apply_eq_max hu hc₂ (t := s - t) ?_ ?_
  · rw [ht, ← Flow.map_add, sub_add_cancel, hs]
  · rw [hX.apply_upperLevelPoint_eq_max hq hc₂,
      hX.apply_upperLevelPoint_eq_max hq (hc.trans_lt hc₂), max_assoc, max_eq_right hc]

/-- **Moving up to a level along a trajectory.** On a trajectory from `p` to `r`, the upper level
point on a level `c'` below `f p` of the point on a lower level `v` above `f r` is the point of the
trajectory on `c'`. -/
theorem upperLevelPoint_levelPoint {p r q₀ : M}
    (hq₀ : q₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r) {v c' : ℝ} (hv : f r < v)
    (hvc : v < c') (hc' : c' < f p) :
    hX.upperLevelPoint c' (hX.levelPoint v q₀) = hX.levelPoint c' q₀ := by
  have hpr : p ≠ r := ne_of_apply_ne f (hv.trans (hvc.trans hc')).ne'
  obtain ⟨τ, hτ, -⟩ :=
    hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hq₀ hv (hvc.trans hc')
  obtain ⟨τ', hτ', -⟩ :=
    hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hq₀ (hv.trans hvc) hc'
  rw [hX.levelPoint_eq hpr hq₀ hτ, hX.upperLevelPoint_of_lt (hτ ▸ hvc),
    hX.levelPoint_flow hpr hq₀ ⟨τ', hτ'⟩]

/-- The orbit of the lower level point of `x` passes through `x`. -/
theorem exists_flow_lowerLevelPoint_eq (c : ℝ) (x : M) :
    ∃ t, hX.flow t (hX.lowerLevelPoint c x) = x := by
  rcases le_or_gt (f x) c with hxc | hcx
  · exact ⟨0, by rw [hX.lowerLevelPoint_of_le hxc, Flow.map_zero_apply]⟩
  · exact ⟨-Flow.levelCrossingTime hX.flow f c x, by
      rw [hX.lowerLevelPoint_of_lt hcx, levelPoint_def, Flow.map_neg_apply_map]⟩

/-- On `W^u(p)`, for `c < f p`, the upper level point on the level `c` is the lower level point
for `-X` on the level `-c` of `-f`. -/
theorem upperLevelPoint_eq_lowerLevelPoint_neg (hf : IsMorse 𝓘(ℝ, E) f) {p x : M}
    (hx : x ∈ hX.flow.unstableSet p) {c : ℝ} (hcp : c < f p) :
    hX.upperLevelPoint c x = (hX.neg hf).lowerLevelPoint (-c) x := by
  rcases le_or_gt c (f x) with hcx | hxc
  · rw [hX.upperLevelPoint_of_le hcx, (hX.neg hf).lowerLevelPoint_of_le (neg_le_neg hcx)]
  · obtain ⟨a, hpa, hxa⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx
      (ne_of_apply_ne f (hxc.trans hcp).ne)
    rw [hX.upperLevelPoint_of_lt hxc, (hX.neg hf).lowerLevelPoint_of_lt (neg_lt_neg hxc),
      hX.levelPoint_neg hf hpa hxa (hX.exists_flow_eq_of_mem_unstableSet hx hcp hxc)]

/-- On `W^s(r)`, for `f r < c`, the lower level point on the level `c` is the upper level point
for `-X` on the level `-c` of `-f`. -/
theorem lowerLevelPoint_eq_upperLevelPoint_neg (hf : IsMorse 𝓘(ℝ, E) f) {r x : M}
    (hx : x ∈ hX.flow.stableSet r) {c : ℝ} (hrc : f r < c) :
    hX.lowerLevelPoint c x = (hX.neg hf).upperLevelPoint (-c) x := by
  rcases le_or_gt (f x) c with hxc | hcx
  · rw [hX.lowerLevelPoint_of_le hxc, (hX.neg hf).upperLevelPoint_of_le (neg_le_neg hxc)]
  · obtain ⟨b, hbr, hxb⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hx
      (ne_of_apply_ne f (hrc.trans hcx).ne')
    rw [hX.lowerLevelPoint_of_lt hcx, (hX.neg hf).upperLevelPoint_of_lt (neg_lt_neg hcx),
      hX.levelPoint_neg hf hbr hxb (hX.exists_flow_eq_of_mem_stableSet hx hrc hcx)]

/-- **The upper level point is continuous on an unstable manifold.** For `c < f p`, the point of
the orbit of `x` on the level `max (f x) c` depends continuously on the point `x` of `W^u(p)`. -/
theorem continuousOn_upperLevelPoint {p : M} {c : ℝ} (hcp : c < f p) :
    ContinuousOn (hX.upperLevelPoint c) (hX.flow.unstableSet p) := by
  intro y hy
  have hcont : Continuous f := hX.mdifferentiable.continuous
  have hsplit : hX.flow.unstableSet p =
      (hX.flow.unstableSet p ∩ {x | c ≤ f x}) ∪ (hX.flow.unstableSet p ∩ {x | f x < c}) := by
    rw [← inter_union_distrib_left, ← ofPred_or]
    simp only [le_or_gt, ofPred_true, inter_univ]
  rw [hsplit]
  refine ContinuousWithinAt.union ?_ ?_
  · -- Above the level, the upper level point is the point itself.
    by_cases hyc : c ≤ f y
    · exact continuousWithinAt_id.congr (fun x hx ↦ hX.upperLevelPoint_of_le hx.2)
        (hX.upperLevelPoint_of_le hyc)
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦ hyc
        (closure_minimal inter_subset_right (isClosed_le continuous_const hcont) hcl)
  · -- Below the level, it is the level point, which converges along the trajectory through `y`.
    by_cases hcl : y ∈ closure (hX.flow.unstableSet p ∩ {x | f x < c})
    · have hcy : f y ≤ c :=
        closure_lt_subset_le hcont continuous_const (closure_mono inter_subset_right hcl)
      obtain ⟨a, hpa, hya⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hy
        (ne_of_apply_ne f (hcy.trans_lt hcp).ne)
      have hfy := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa hya
      have hlim := hX.tendsto_levelPoint hya (hfy.1.trans_le hcy) hcp (u := id)
        (l := 𝓝[hX.flow.unstableSet p ∩ {x | f x < c}] y) nhdsWithin_le_nhds
        (eventually_nhdsWithin_of_forall fun x hx ↦
          hX.exists_flow_eq_of_mem_unstableSet hx.1 hcp hx.2)
      have hy' : hX.upperLevelPoint c y = hX.levelPoint c y := by
        rcases hcy.lt_or_eq with hcy | hcy
        · exact hX.upperLevelPoint_of_lt hcy
        · rw [hX.upperLevelPoint_of_le hcy.ge, hX.levelPoint_eq_self hpa hya hcy]
      rw [ContinuousWithinAt, hy']
      exact hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦
        (hX.upperLevelPoint_of_lt hx.2).symm)
    · exact continuousWithinAt_of_notMem_closure hcl

/-- **Upper level points along points tending to a regular point on the level.** If points `u a`
of `W^u(p)` tend to a regular point `y` on a level `c < f p`, their upper level points at `c` tend
to `y`: those of the `u a` above the level are the `u a`, and those below it are their level
points, which tend to the level point `y` of the trajectory through `y`. -/
theorem tendsto_upperLevelPoint_of_apply_eq {p y : M} {c : ℝ}
    (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (hcy : f y = c) (hcp : c < f p) {α : Type*}
    {l : Filter α} {u : α → M} (hu : ∀ a, u a ∈ hX.flow.unstableSet p)
    (hlim : Tendsto u l (𝓝 y)) : Tendsto (fun a ↦ hX.upperLevelPoint c (u a)) l (𝓝 y) := by
  -- The orbit of `y` runs from its backward limit `b`, a critical point and so not `y`, to a
  -- critical point `r ≠ b`, crossing the level at `y`.
  obtain ⟨b, hbc, hb⟩ := hX.exists_tendsto_atBot y
  obtain ⟨r, hbr, hyr⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet
    (Flow.mem_unstableSet.2 hb) fun he ↦ hy (he ▸ hbc)
  have hval := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr hyr
  have hlevy : hX.levelPoint c y = y := hX.levelPoint_eq_self hbr hyr hcy
  have hbelow := hX.tendsto_levelPoint hyr (hcy ▸ hval.1) (hcy ▸ hval.2)
    (hlim.mono_left (inf_le_left (b := 𝓟 {a | ¬ c ≤ f (u a)})))
    (eventually_inf_principal.2 (.of_forall fun a ha ↦
      hX.exists_flow_eq_of_mem_unstableSet (hu a) hcp (not_le.1 ha)))
  rw [hlevy] at hbelow
  classical
  refine (Tendsto.if (p := fun a ↦ c ≤ f (u a)) (hlim.mono_left inf_le_left) hbelow).congr
    fun a ↦ ?_
  split_ifs with ha
  · exact (hX.upperLevelPoint_of_le ha).symm
  · exact (hX.upperLevelPoint_of_lt (not_le.1 ha)).symm

/-- **Upper level points along orbits passing near a trajectory.** Let `z` lie on a trajectory from
`q` to `r` whose orbit meets the level `c`, with `f r < c < f q` and `c < f p`, at the point `w`.
If points `u a` eventually lie on `W^u(p)` below the level and their orbits pass, at the times
`s a`, through points tending to `z`, then their upper level points at `c` tend to `w`. -/
theorem tendsto_upperLevelPoint_of_tendsto_flow {p q r z w : M} {c : ℝ}
    (hz : z ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) (hrc : f r < c) (hcq : c < f q)
    (hcp : c < f p) {t : ℝ} (ht : hX.flow t z = w) (hw : f w = c) {α : Type*} {l : Filter α}
    {u : α → M} (hu : ∀ᶠ a in l, u a ∈ hX.flow.unstableSet p) {s : α → ℝ}
    (hlim : Tendsto (fun a ↦ hX.flow (s a) (u a)) l (𝓝 z)) (hbelow : ∀ᶠ a in l, f (u a) < c) :
    Tendsto (fun a ↦ hX.upperLevelPoint c (u a)) l (𝓝 w) := by
  have hqr : q ≠ r := by rintro rfl; exact (hrc.trans hcq).false
  -- The level points of the shifted points tend to the level point `w` of `z`.
  have h1 := hX.tendsto_levelPoint hz hrc hcq hlim ((hbelow.and hu).mono fun a ha ↦ by
    obtain ⟨τ, hτ⟩ := hX.exists_flow_eq_of_mem_unstableSet ha.2 hcp ha.1
    exact ⟨τ - s a, by rwa [← Flow.map_add, sub_add_cancel]⟩)
  rw [hX.levelPoint_eq hqr hz (ht ▸ hw), ht] at h1
  -- Shifting a point along its orbit does not move its level point.
  refine h1.congr' ((hbelow.and hu).mono fun a ha ↦ ?_)
  beta_reduce
  rw [hX.upperLevelPoint_of_lt ha.1]
  obtain ⟨b', hpb', hub'⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet ha.2
    (ne_of_apply_ne f (ha.1.trans hcp).ne)
  exact hX.levelPoint_flow hpb' hub' (hX.exists_flow_eq_of_mem_unstableSet ha.2 hcp ha.1) _

/-- **The lower level point is continuous on a stable manifold.** For `f r < c`, the point of
the orbit of `x` on the level `min (f x) c` depends continuously on the point `x` of `W^s(r)`. -/
theorem continuousOn_lowerLevelPoint (hf : IsMorse 𝓘(ℝ, E) f) {r : M} {c : ℝ}
    (hrc : f r < c) : ContinuousOn (hX.lowerLevelPoint c) (hX.flow.stableSet r) := by
  -- Reversing the pseudo-gradient, it is an upper level point on an unstable manifold.
  rw [hX.stableSet_eq_unstableSet_neg hf]
  refine ((hX.neg hf).continuousOn_upperLevelPoint (neg_lt_neg hrc)).congr fun x hx ↦ ?_
  rw [← hX.stableSet_eq_unstableSet_neg hf] at hx
  exact hX.lowerLevelPoint_eq_upperLevelPoint_neg hf hx hrc

/-- **Level points of a sequence converging along an unstable manifold.** For `c < f p`, if
points `u i`, eventually in `W^u(p)`, converge to a point `y` of `W^u(p)` and the points of their
orbits on the levels `max (f (u i)) c` converge to `w`, then the point of the orbit of `y` on the
level `max (f y) c` is `w`. -/
theorem upperLevelPoint_eq_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p y w : M} {c : ℝ}
    (hcp : c < f p) {u : ι → M} (hu : ∀ᶠ i in l, u i ∈ hX.flow.unstableSet p)
    (hlim : Tendsto u l (𝓝 y)) (hw : Tendsto (fun i ↦ hX.upperLevelPoint c (u i)) l (𝓝 w))
    (hy : y ∈ hX.flow.unstableSet p) : hX.upperLevelPoint c y = w :=
  tendsto_nhds_unique ((hX.continuousOn_upperLevelPoint hcp _ hy).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, hu⟩)) hw

/-- **Level points of a sequence converging along a stable manifold.** For `f r < c`, if points
`u i`, eventually in `W^s(r)`, converge to a point `y` of `W^s(r)` and the points of their orbits
on the levels `min (f (u i)) c` converge to `w`, then the point of the orbit of `y` on the level
`min (f y) c` is `w`. -/
theorem lowerLevelPoint_eq_of_tendsto (hf : IsMorse 𝓘(ℝ, E) f) {ι : Type*} {l : Filter ι}
    [l.NeBot] {r y w : M} {c : ℝ} (hrc : f r < c) {u : ι → M}
    (hu : ∀ᶠ i in l, u i ∈ hX.flow.stableSet r) (hlim : Tendsto u l (𝓝 y))
    (hw : Tendsto (fun i ↦ hX.lowerLevelPoint c (u i)) l (𝓝 w))
    (hy : y ∈ hX.flow.stableSet r) : hX.lowerLevelPoint c y = w :=
  tendsto_nhds_unique ((hX.continuousOn_lowerLevelPoint hf hrc _ hy).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, hu⟩)) hw

/-- The crossing time of a level `c` below `f p`, above all lower critical values, is continuous on
the points of `W^u(p)` other than `p`. -/
theorem continuousOn_levelCrossingTime_unstableSet {p : M} {c : ℝ} (hcp : c < f p)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < f p → f x < c) :
    ContinuousOn (Flow.levelCrossingTime hX.flow f c)
      {x | x ∈ hX.flow.unstableSet p ∧ f x < f p} := by
  have htraj {x : M} (hx : x ∈ hX.flow.unstableSet p ∧ f x < f p) :
      ∃ a, p ≠ a ∧ x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a :=
    hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx.1 (ne_of_apply_ne f hx.2.ne)
  refine Flow.continuousOn_levelCrossingTime (fun t x hx ↦ ?_)
    hX.mdifferentiable.continuous.continuousOn
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨a, hpa, hxa⟩ := htraj hx
    have hxa' := Flow.isInvariant_unstableSet_inter_stableSet hX.flow p a t hxa
    exact ⟨hxa'.1, (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa hxa').2⟩
  · obtain ⟨a, hpa, hxa⟩ := htraj hx
    exact hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpa hxa
  · obtain ⟨a, hpa, hxa⟩ := htraj hx
    have hI := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpa hxa
    exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxa
      (hgap a (mem_criticalPoints_iff_mfderiv_eq_zero.2
        (hX.mfderiv_eq_zero_of_mem_stableSet hxa.2)) (hI.1.trans hI.2)) hcp).exists

/-- The crossing time of a level `c` above `f r`, below all higher critical values, is continuous on
the points of `W^s(r)` other than `r`. -/
theorem continuousOn_levelCrossingTime_stableSet {r : M} {c : ℝ} (hrc : f r < c)
    (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f r < f x → c < f x) :
    ContinuousOn (Flow.levelCrossingTime hX.flow f c)
      {x | x ∈ hX.flow.stableSet r ∧ f r < f x} := by
  have htraj {x : M} (hx : x ∈ hX.flow.stableSet r ∧ f r < f x) :
      ∃ b, b ≠ r ∧ x ∈ hX.flow.unstableSet b ∩ hX.flow.stableSet r :=
    hX.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet hx.1 (ne_of_apply_ne f hx.2.ne')
  refine Flow.continuousOn_levelCrossingTime (fun t x hx ↦ ?_)
    hX.mdifferentiable.continuous.continuousOn
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨b, hbr, hxb⟩ := htraj hx
    have hxb' := Flow.isInvariant_unstableSet_inter_stableSet hX.flow b r t hxb
    exact ⟨hxb'.2, (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr hxb').1⟩
  · obtain ⟨b, hbr, hxb⟩ := htraj hx
    exact hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hbr hxb
  · obtain ⟨b, hbr, hxb⟩ := htraj hx
    have hI := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hbr hxb
    exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxb hrc
      (hgap b (mem_criticalPoints_iff_mfderiv_eq_zero.2
        (hX.mfderiv_eq_zero_of_mem_unstableSet hxb.1)) (hI.1.trans hI.2))).exists

/-- **Crossing times along a map into an unstable manifold.** Let `V` send a set `S` into `W^u(p)`,
and `c < f p` a level above all lower critical values. At a point `x` of `S` with `V x` below `c`
at which `V` is continuous within `S`, the crossing time of `c` from `V` is continuous along `S`,
and near `x` in `S` the orbits from `V` cross `c` with `f` strictly decreasing along them. -/
theorem continuousWithinAt_levelCrossingTime_and_eventually_of_mapsTo_unstableSet {p : M} {c : ℝ}
    (hcp : c < f p) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f x < f p → f x < c) {W : Type*}
    [TopologicalSpace W] {V : W → M} {S : Set W} {x : W} (hV : ContinuousWithinAt V S x)
    (hS : MapsTo V S (hX.flow.unstableSet p)) (hx : x ∈ S) (hxc : f (V x) < c) :
    ContinuousWithinAt (fun y ↦ Flow.levelCrossingTime hX.flow f c (V y)) S x ∧
      ∀ᶠ y in 𝓝[S] x, (StrictAnti fun t ↦ f (hX.flow t (V y))) ∧ ∃ t, f (hX.flow t (V y)) = c := by
  have hev : ∀ᶠ y in 𝓝[S] x, V y ∈ hX.flow.unstableSet p ∧ f (V y) < c := by
    filter_upwards [self_mem_nhdsWithin,
      (hX.mdifferentiable.continuous.continuousAt.comp_continuousWithinAt hV).eventually
        (gt_mem_nhds hxc)] with y hy hyc
    exact ⟨hS hy, hyc⟩
  exact ⟨(hX.continuousOn_levelCrossingTime_unstableSet hcp hgap _
      ⟨hS hx, hxc.trans hcp⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hV, hev.mono fun y hy ↦ ⟨hy.1, hy.2.trans hcp⟩⟩),
    hev.mono fun y hy ↦ hX.strictAnti_flow_and_exists_flow_eq_of_mem_unstableSet hy.1 hcp hy.2⟩

/-- **Crossing times along a map into a stable manifold.** Let `V` send a set `S` into `W^s(r)`,
and `c > f r` a level below all higher critical values. At a point `x` of `S` with `V x` above `c`
at which `V` is continuous within `S`, the crossing time of `c` from `V` is continuous along `S`,
and near `x` in `S` the orbits from `V` cross `c` with `f` strictly decreasing along them. -/
theorem continuousWithinAt_levelCrossingTime_and_eventually_of_mapsTo_stableSet {r : M} {c : ℝ}
    (hrc : f r < c) (hgap : ∀ x ∈ criticalPoints 𝓘(ℝ, E) f, f r < f x → c < f x) {W : Type*}
    [TopologicalSpace W] {V : W → M} {S : Set W} {x : W} (hV : ContinuousWithinAt V S x)
    (hS : MapsTo V S (hX.flow.stableSet r)) (hx : x ∈ S) (hcx : c < f (V x)) :
    ContinuousWithinAt (fun y ↦ Flow.levelCrossingTime hX.flow f c (V y)) S x ∧
      ∀ᶠ y in 𝓝[S] x, (StrictAnti fun t ↦ f (hX.flow t (V y))) ∧ ∃ t, f (hX.flow t (V y)) = c := by
  have hev : ∀ᶠ y in 𝓝[S] x, V y ∈ hX.flow.stableSet r ∧ c < f (V y) := by
    filter_upwards [self_mem_nhdsWithin,
      (hX.mdifferentiable.continuous.continuousAt.comp_continuousWithinAt hV).eventually
        (lt_mem_nhds hcx)] with y hy hcy
    exact ⟨hS hy, hcy⟩
  exact ⟨(hX.continuousOn_levelCrossingTime_stableSet hrc hgap _
      ⟨hS hx, hrc.trans hcx⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hV, hev.mono fun y hy ↦ ⟨hy.1, hrc.trans hy.2⟩⟩),
    hev.mono fun y hy ↦ hX.strictAnti_flow_and_exists_flow_eq_of_mem_stableSet hy.1 hrc hy.2⟩

end LevelPoint

end IsAdaptedPseudoGradient

end TauCeti
