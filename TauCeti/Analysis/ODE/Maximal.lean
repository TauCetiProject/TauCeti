/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import TauCeti.Analysis.ODE.Extension
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.Gluing
import TauCeti.Analysis.ODE.UniformTime
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousOn.NhdsWithin
import TauCeti.Topology.Order.Interval.Basic

/-!
# Maximal solutions of nonautonomous ODEs

Let `E` be a real normed space, `U ⊆ ℝ × E` a set of times and states, and `V : ℝ × E → E` a
time-dependent vector field, of which only the values on `U` matter. A solution of
`z' t = V (t, z t)` *in `U`* on an open interval is a curve whose graph `t ↦ (t, z t)` stays in
`U` there. This file assembles the solutions in `U` through a fixed initial condition
`(t₀, x₀)` into a single maximal one.

`TauCeti.odeMaximalInterval V U t₀ x₀` is the set of times lying in some open interval around
`t₀` on which a solution in `U` with `z t₀ = x₀` exists; it is open and order-connected, and for
complete `E` it contains `t₀` exactly when `(t₀, x₀) ∈ U`, as soon as `U` is open and `V` is
continuous on `U` and Lipschitz in the state, locally uniformly in time, there. No regularity in
time beyond continuity is assumed, which is the setting of horizontal lifts `y' = A (γ t, y) γ' t`
along a `C¹` path `γ`, whose velocity is merely continuous. `TauCeti.odeMaximalSolution V U t₀ x₀`
reads off at each such time the value of a solution defined there. Under the Lipschitz
hypothesis, uniqueness of solutions makes this reading independent of the choice: the maximal
solution restricts to every solution in `U` through `(t₀, x₀)` on an open interval around `t₀`,
and is itself a solution in `U` on the whole maximal interval.

At a finite endpoint of the maximal interval the maximal solution has no cluster point `y` with
`(b, y) ∈ U`, by the finite-endpoint extension criterion `TauCeti.ode_exists_gt_of_mapClusterPt`.
So its graph eventually leaves every compact subset of `U`, and conversely a solution whose
graph stays in one compact subset of `U` on `[t₀, b)` extends through the finite time `b`.
Reversing time, `t ↦ z (-t)` solves `z' t = -V (-t, z t)` in the reflected set
`{(t, x) | (-t, x) ∈ U}`, which carries the results at a finite right endpoint over to a finite
left endpoint.

The maximal solution is determined by any of its own points: restarted at a time `t₁` of its
maximal interval it has the same interval and the same values, and shrinking `U` restricts it. A
solution on `Ioo t₀ b` which is only continuous from the right at `t₀`, where `V` is continuous, is
still the restriction to `[t₀, b)` of the maximal solution through `(t₀, z t₀)`: its one-sided
derivative at `t₀` is forced by the equation. Consequently a curve which follows a field `V₁` up
to a time `s` and a field `V₂` after `s`, continuously at `s`, is the maximal solution of `V₁`
followed by the maximal solution of `V₂` through its value at `s`. Such curves are the horizontal
lifts of paths made of two `C¹` pieces, whose velocity jumps where the pieces meet.

The construction and its API follow `TauCeti.maximalIntegralCurve`
(`TauCeti/Geometry/Manifold/IntegralCurve/Maximal.lean`), adapted to time-dependent fields on a
set `U ⊆ ℝ × E` of times and states.

## Main definitions

* `TauCeti.odeMaximalInterval V U t₀ x₀`: the maximal interval of existence of a solution in `U`
  through `x₀` at time `t₀`.
* `TauCeti.odeMaximalSolution V U t₀ x₀`: the maximal solution, junk-valued at `x₀` outside the
  maximal interval.
* `TauCeti.IsODEMaximalSolution V U z I`: the curve `z` is a maximal solution in `U`, with interval
  of existence `I`.

## Main results

* `TauCeti.isOpen_odeMaximalInterval`, `TauCeti.ordConnected_odeMaximalInterval` and
  `TauCeti.self_mem_odeMaximalInterval_iff`: the maximal interval is an open interval, containing
  `t₀` exactly when `(t₀, x₀) ∈ U`.
* `TauCeti.eqOn_odeMaximalSolution`: every solution in `U` through `(t₀, x₀)` on an open interval
  around `t₀` is a restriction of the maximal solution, whose interval contains its own
  (`TauCeti.Ioo_subset_odeMaximalInterval`).
* `TauCeti.hasDerivAt_odeMaximalSolution` and
  `TauCeti.prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval`: the maximal solution is a
  solution in `U` on its interval.
* `TauCeti.neg_odeMaximalInterval` and `TauCeti.odeMaximalSolution_neg`: time reversal maps the
  maximal interval and solution to those of the time-reversed equation in the reflected set.
* `TauCeti.odeMaximalInterval_odeMaximalSolution` and
  `TauCeti.eqOn_odeMaximalSolution_odeMaximalSolution`: restarting the maximal solution at a time
  of its maximal interval gives back the same interval and solution.
* `TauCeti.odeMaximalInterval_mono` and `TauCeti.eqOn_odeMaximalSolution_of_subset`: shrinking
  `U` restricts the maximal interval and the maximal solution.
* `TauCeti.Ico_subset_odeMaximalInterval` and `TauCeti.eqOn_odeMaximalSolution_Ico`: a solution
  on `Ioo t₀ b`, continuous from the right at `t₀`, is the maximal solution through
  `(t₀, z t₀)` on `[t₀, b)`; `TauCeti.Ioc_subset_odeMaximalInterval` and
  `TauCeti.eqOn_odeMaximalSolution_Ioc` for a solution ending at `t₀`.
* `TauCeti.subset_odeMaximalInterval` and `TauCeti.eqOn_odeMaximalSolution_of_ordConnected`: for
  complete `E`, a solution in `U` on any interval around `t₀`, open or not, with derivatives taken
  within it, is a restriction of the maximal solution.
* `TauCeti.eqOn_ite_odeMaximalSolution`: a curve following `V₁` before `s` and `V₂` after `s`,
  continuously at `s`, is the concatenation of the two maximal solutions, which is continuous at
  `s` (`TauCeti.continuousAt_ite_odeMaximalSolution`) and solves each equation on its side
  (`TauCeti.hasDerivAt_ite_odeMaximalSolution_of_lt`,
  `TauCeti.hasDerivAt_ite_odeMaximalSolution_of_gt`).
* `TauCeti.not_mapClusterPt_nhdsLT_odeMaximalSolution` and
  `TauCeti.eventually_notMem_nhdsLT_odeMaximalSolution`: at a finite right endpoint the maximal
  solution accumulates at no state over `U`, and its graph leaves every compact subset of `U`;
  `TauCeti.not_mapClusterPt_nhdsGT_odeMaximalSolution` and
  `TauCeti.eventually_notMem_nhdsGT_odeMaximalSolution` at a finite left endpoint.
* `TauCeti.mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico` and
  `TauCeti.mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc`: compact containment of the graph
  on `[t₀, b)`, respectively `(a, t₀]`, forces existence at the finite time `b`, respectively
  `a`.
* `TauCeti.isODEMaximalSolution_odeMaximalSolution`: the maximal solution through a point of `U`
  satisfies the predicate `TauCeti.IsODEMaximalSolution`. For any `z` and `I` which do,
  `TauCeti.IsODEMaximalSolution.odeMaximalInterval_eq` and
  `TauCeti.IsODEMaximalSolution.eqOn_odeMaximalSolution` recover them from any of their points;
  `TauCeti.IsODEMaximalSolution.subset_and_eqOn` and `TauCeti.IsODEMaximalSolution.eq_and_eqOn` are
  the extension property and uniqueness; and
  `TauCeti.IsODEMaximalSolution.eventually_notMem_nhdsLT` and
  `TauCeti.IsODEMaximalSolution.eventually_notMem_nhdsGT` are the escape at a finite endpoint, with
  `TauCeti.IsODEMaximalSolution.eventually_apply_notMem_nhdsLT` and
  `TauCeti.IsODEMaximalSolution.eventually_apply_notMem_nhdsGT` for compact sets of states.
* `TauCeti.IsODEMaximalSolution.comp_homeomorph`: a symmetry of the equation, together with a change
  of time, maps maximal solutions to maximal solutions.
* `TauCeti.ode_lipschitzOnWith_comp_snd` and `TauCeti.ode_continuousOn_comp_snd`: the hypotheses of
  the results above for an autonomous equation `z' = V z`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), §2.6, Theorem 2.13 and Corollary 2.15.
* [michaellee94, mathlib4#26413: _Existence of maximal solutions for ODEs meeting
  Picard--Lindelöf conditions_](https://github.com/leanprover-community/mathlib4/pull/26413),
  for the maximal-solution and maximal-domain API direction.
-/

public section

open Set Filter Topology
open scoped NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace TauCeti

variable {V : ℝ × E → E} {U : Set (ℝ × E)} {t₀ : ℝ} {x₀ : E} {z : ℝ → E} {a b t : ℝ}

/-- **The maximal interval of existence** of a solution of `z' t = V (t, z t)` in `U` through `x₀`
at time `t₀`: the set of times lying in some open interval around `t₀` on which a solution with
`z t₀ = x₀` and graph `t ↦ (t, z t)` in `U` exists.

It is open and order-connected (`TauCeti.isOpen_odeMaximalInterval`,
`TauCeti.ordConnected_odeMaximalInterval`), and under the hypotheses of
`TauCeti.self_mem_odeMaximalInterval_iff` it contains `t₀` exactly when `(t₀, x₀) ∈ U`. -/
def odeMaximalInterval (V : ℝ × E → E) (U : Set (ℝ × E)) (t₀ : ℝ) (x₀ : E) : Set ℝ :=
  {t | ∃ z : ℝ → E, ∃ a b : ℝ, (∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) ∧
    z t₀ = x₀ ∧ t₀ ∈ Ioo a b ∧ t ∈ Ioo a b}

/-- A time lies in the maximal interval of existence exactly when it lies in an open interval
around `t₀` carrying a solution in `U` through `x₀` at time `t₀`. -/
theorem mem_odeMaximalInterval :
    t ∈ odeMaximalInterval V U t₀ x₀ ↔ ∃ z : ℝ → E, ∃ a b : ℝ,
      (∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) ∧
        z t₀ = x₀ ∧ t₀ ∈ Ioo a b ∧ t ∈ Ioo a b :=
  Iff.rfl

/-- A solution in `U` through `x₀` at time `t₀` on an open interval around `t₀` is defined on a
subset of the maximal interval of existence. -/
theorem Ioo_subset_odeMaximalInterval
    (hz : ∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) (h₀ : t₀ ∈ Ioo a b)
    (hx : z t₀ = x₀) : Ioo a b ⊆ odeMaximalInterval V U t₀ x₀ :=
  fun _ ht ↦ ⟨z, a, b, hz, hx, h₀, ht⟩

/-- The maximal interval of existence grows with the domain `U`. -/
theorem odeMaximalInterval_mono {U' : Set (ℝ × E)} (h : U' ⊆ U) :
    odeMaximalInterval V U' t₀ x₀ ⊆ odeMaximalInterval V U t₀ x₀ :=
  fun _ ⟨z, a, b, hz, hx, h₀, ht⟩ ↦ ⟨z, a, b, fun s hs ↦ ⟨(hz s hs).1, h (hz s hs).2⟩, hx, h₀, ht⟩

/-- The maximal interval of existence is open. -/
theorem isOpen_odeMaximalInterval : IsOpen (odeMaximalInterval V U t₀ x₀) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨z, a, b, hz, hx, h₀, ht⟩
  exact ⟨Ioo a b, Ioo_subset_odeMaximalInterval hz h₀ hx, isOpen_Ioo, ht⟩

/-- The maximal interval of existence is order-connected. -/
theorem ordConnected_odeMaximalInterval : (odeMaximalInterval V U t₀ x₀).OrdConnected := by
  refine ⟨fun p hp q hq u hu ↦ ?_⟩
  rcases le_or_gt t₀ u with h | h
  · obtain ⟨z, a, b, hz, hx, h₀, hq'⟩ := hq
    exact Ioo_subset_odeMaximalInterval hz h₀ hx ⟨h₀.1.trans_le h, hu.2.trans_lt hq'.2⟩
  · obtain ⟨z, a, b, hz, hx, h₀, hp'⟩ := hp
    exact Ioo_subset_odeMaximalInterval hz h₀ hx ⟨hp'.1.trans_le hu.1, h.trans h₀.2⟩

/-- The maximal interval of existence contains `t₀` as soon as it is nonempty. -/
theorem self_mem_odeMaximalInterval_of_nonempty (h : (odeMaximalInterval V U t₀ x₀).Nonempty) :
    t₀ ∈ odeMaximalInterval V U t₀ x₀ := by
  obtain ⟨_, z, a, b, hz, hx, h₀, -⟩ := h
  exact ⟨z, a, b, hz, hx, h₀, h₀⟩

/-- **Local existence.** If `U` is open and `V` is continuous on `U` and Lipschitz in the state,
locally uniformly in time, on `U`, the maximal interval of existence through `x₀` at time `t₀`
contains `t₀` exactly when `(t₀, x₀) ∈ U`. -/
theorem self_mem_odeMaximalInterval_iff [CompleteSpace E] (hU : IsOpen U)
    (hVc : ContinuousOn V U)
    (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s}) :
    t₀ ∈ odeMaximalInterval V U t₀ x₀ ↔ (t₀, x₀) ∈ U := by
  refine ⟨fun ⟨z, _, _, hz, hx, h₀, _⟩ ↦ hx ▸ (hz t₀ h₀).2, fun h ↦ ?_⟩
  obtain ⟨_, _, τ, hτ, hloc⟩ :=
    exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
      (hVc.eventually_continuousAt (hU.mem_nhds h)) (hVL _ h) (hU.mem_nhds h)
  have h₀ : t₀ ∈ Ioo (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  obtain ⟨z, hz₀, hz⟩ := hloc t₀ h₀ x₀ (Metric.mem_closedBall_self (by positivity))
  exact Ioo_subset_odeMaximalInterval hz h₀ hz₀ h₀

/-- Reversing time turns a solution of `z' t = V (t, z t)` in `U` on `Ioo a b` into a solution of
`z' t = -V (-t, z t)` in the reflected set `{(t, x) | (-t, x) ∈ U}` on `Ioo (-b) (-a)`. -/
private theorem hasDerivAt_neg_and_mem
    (hz : ∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) :
    ∀ s ∈ Ioo (-b) (-a), HasDerivAt (fun u ↦ z (-u)) (-V (-s, z (-s))) s ∧ (-s, z (-s)) ∈ U :=
  fun s hs ↦ ⟨ode_hasDerivAt_comp_neg (fun u hu ↦ (hz u hu).1) s hs,
    (hz (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2⟩

private theorem neg_odeMaximalInterval_subset :
    -odeMaximalInterval V U t₀ x₀ ⊆
      odeMaximalInterval (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ := by
  intro t ht
  obtain ⟨z, a, b, hz, hx, h₀, ht⟩ := Set.mem_neg.1 ht
  exact Ioo_subset_odeMaximalInterval (z := fun u ↦ z (-u)) (hasDerivAt_neg_and_mem hz)
    ⟨neg_lt_neg h₀.2, neg_lt_neg h₀.1⟩ (by simpa using hx)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **Time reversal of the maximal interval.** The maximal interval of existence of
`z' t = -V (-t, z t)` in the reflected set `{(t, x) | (-t, x) ∈ U}` through `x₀` at time `-t₀` is
the negation of that of `z' t = V (t, z t)` in `U` through `x₀` at time `t₀`. -/
theorem neg_odeMaximalInterval :
    -odeMaximalInterval V U t₀ x₀ =
      odeMaximalInterval (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ := by
  refine neg_odeMaximalInterval_subset.antisymm (Set.neg_subset.1 ?_)
  simpa using neg_odeMaximalInterval_subset (V := fun p ↦ -V (-p.1, p.2))
    (U := {p | (-p.1, p.2) ∈ U}) (t₀ := -t₀) (x₀ := x₀)

/-- The maximal interval of existence contains an open interval around `t₀` with the same right
endpoint. -/
theorem exists_Ioo_subset_odeMaximalInterval_of_isLUB
    (hb : IsLUB (odeMaximalInterval V U t₀ x₀) b) :
    ∃ a < t₀, t₀ < b ∧ Ioo a b ⊆ odeMaximalInterval V U t₀ x₀ := by
  have h₀ := self_mem_odeMaximalInterval_of_nonempty hb.nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_odeMaximalInterval t₀ h₀
  rw [Real.ball_eq_Ioo] at hball
  have hhalf : t₀ + ε / 2 ∈ odeMaximalInterval V U t₀ x₀ := hball ⟨by linarith, by linarith⟩
  refine ⟨t₀ - ε / 2, by linarith, lt_of_lt_of_le (by linarith) (hb.1 hhalf), fun t ht ↦ ?_⟩
  rcases le_or_gt t₀ t with h | h
  · obtain ⟨s, hs, hts, -⟩ := hb.exists_between ht.2
    exact ordConnected_odeMaximalInterval.out h₀ hs ⟨h, hts.le⟩
  · exact hball ⟨by linarith [ht.1], by linarith⟩

/-- The maximal interval of existence contains an open interval around `t₀` with the same left
endpoint. -/
theorem exists_Ioo_subset_odeMaximalInterval_of_isGLB
    (ha : IsGLB (odeMaximalInterval V U t₀ x₀) a) :
    ∃ b > t₀, a < t₀ ∧ Ioo a b ⊆ odeMaximalInterval V U t₀ x₀ := by
  rw [← isLUB_neg', neg_odeMaximalInterval] at ha
  obtain ⟨b, hb, ht₀, hsub⟩ := exists_Ioo_subset_odeMaximalInterval_of_isLUB ha
  refine ⟨-b, by linarith, by linarith, fun t ht ↦ ?_⟩
  rw [← Set.neg_mem_neg, neg_odeMaximalInterval]
  exact hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- **The maximal solution** of `z' t = V (t, z t)` in `U` through `x₀` at time `t₀`: at a time of
`TauCeti.odeMaximalInterval V U t₀ x₀` it is the value there of one solution defined at that time,
chosen arbitrarily, and outside that set it is junk-valued at `x₀`.

When `V` is Lipschitz in the state, locally uniformly in time, on `U`, uniqueness of solutions
makes the value independent of the witness (`TauCeti.eqOn_odeMaximalSolution`); that theorem,
rather than this definition, is what the results below use. -/
noncomputable def odeMaximalSolution (V : ℝ × E → E) (U : Set (ℝ × E)) (t₀ : ℝ) (x₀ : E)
    (t : ℝ) : E :=
  letI := Classical.dec (t ∈ odeMaximalInterval V U t₀ x₀)
  if h : t ∈ odeMaximalInterval V U t₀ x₀ then h.choose t else x₀

/-- Outside the maximal interval of existence, the junk value of the maximal solution is its
initial value. -/
@[simp]
theorem odeMaximalSolution_of_notMem (h : t ∉ odeMaximalInterval V U t₀ x₀) :
    odeMaximalSolution V U t₀ x₀ t = x₀ := by
  simp [odeMaximalSolution, h]

/-- At a time of the maximal interval of existence, the maximal solution takes the value of some
solution in `U` through `x₀` at time `t₀`. -/
theorem exists_odeMaximalSolution_eq (h : t ∈ odeMaximalInterval V U t₀ x₀) :
    ∃ z : ℝ → E, ∃ a b : ℝ, (∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) ∧
      z t₀ = x₀ ∧ t₀ ∈ Ioo a b ∧ t ∈ Ioo a b ∧ odeMaximalSolution V U t₀ x₀ t = z t := by
  obtain ⟨a, b, hz⟩ := h.choose_spec
  refine ⟨h.choose, a, b, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
  rw [odeMaximalSolution, dite_eq_left h]

/-- At the initial time, the maximal solution takes its prescribed initial value. -/
@[simp]
theorem odeMaximalSolution_self : odeMaximalSolution V U t₀ x₀ t₀ = x₀ := by
  by_cases h : t₀ ∈ odeMaximalInterval V U t₀ x₀
  · obtain ⟨z, _, _, _, hx, _, _, heq⟩ := exists_odeMaximalSolution_eq h
    rw [heq, hx]
  · exact odeMaximalSolution_of_notMem h

/-- On the maximal interval of existence, the graph of the maximal solution lies in `U`. -/
theorem prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval
    (h : t ∈ odeMaximalInterval V U t₀ x₀) :
    (t, odeMaximalSolution V U t₀ x₀ t) ∈ U := by
  obtain ⟨z, _, _, hz, _, _, ht, heq⟩ := exists_odeMaximalSolution_eq h
  exact heq ▸ (hz t ht).2

/-- A solution `δ` on `Ioo a c` agreeing on `Ioo a b` with the maximal solution, with
`t₀ ∈ Ioo a b` and `b < c`, and accumulating as `t → b⁻` at a state `y` with `(b, y) ∈ U`, puts a
time beyond `b` in the maximal interval: near `b` its graph stays in `U`. -/
private theorem exists_gt_mem_odeMaximalInterval (hU : IsOpen U) {c : ℝ} {δ : ℝ → E} {y : E}
    (hy : (b, y) ∈ U) (h₀ : t₀ ∈ Ioo a b)
    (hsub : Ioo a b ⊆ odeMaximalInterval V U t₀ x₀) (hbc : b < c)
    (hδ : ∀ t ∈ Ioo a c, HasDerivAt δ (V (t, δ t)) t)
    (hδeq : EqOn δ (odeMaximalSolution V U t₀ x₀) (Ioo a b))
    (hcl : MapClusterPt y (𝓝[<] b) (odeMaximalSolution V U t₀ x₀)) :
    ∃ s > b, s ∈ odeMaximalInterval V U t₀ x₀ := by
  have hδc : ContinuousAt δ b := (hδ b ⟨h₀.1.trans h₀.2, hbc⟩).continuousAt
  -- The cluster point `y` is `δ b`, as `δ` is continuous at `b` and agrees with the maximal
  -- solution on the left of `b`.
  have hδb : δ b = y := by
    have hev : odeMaximalSolution V U t₀ x₀ =ᶠ[𝓝[<] b] δ := by
      filter_upwards [Ioo_mem_nhdsLT (h₀.1.trans h₀.2)] with t ht using (hδeq ht).symm
    rw [MapClusterPt, Filter.map_congr hev] at hcl
    exact (eq_of_nhds_neBot (hcl.mono (hδc.tendsto.mono_left nhdsWithin_le_nhds))).symm
  -- Near `b` the graph of `δ` stays in the open set `U`.
  have hbU : (b, δ b) ∈ U := hδb ▸ hy
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuousAt_id.prodMk hδc).eventually (hU.mem_nhds hbU))
  set c' := min c (b + ε)
  have hδU : ∀ t ∈ Ioo a c', HasDerivAt δ (V (t, δ t)) t ∧ (t, δ t) ∈ U := by
    refine fun t ht ↦ ⟨hδ t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ?_⟩
    rcases lt_or_ge t b with htb | htb
    · rw [hδeq ⟨ht.1, htb⟩]
      exact prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval (hsub ⟨ht.1, htb⟩)
    · refine hεU t ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2.trans_le (min_le_right c (b + ε))]
  have hδ₀ : δ t₀ = x₀ := by rw [hδeq h₀, odeMaximalSolution_self]
  obtain ⟨s, hbs, hsc⟩ := exists_between (lt_min hbc (by linarith) : b < c')
  exact ⟨s, hbs, Ioo_subset_odeMaximalInterval hδU ⟨h₀.1, h₀.2.trans (hbs.trans hsc)⟩ hδ₀
    ⟨h₀.1.trans (h₀.2.trans hbs), hsc⟩⟩

/-- A solution `z` on `Ioo t₀ b`, continuous from the right at `t₀` where `V` is continuous, glues
with a solution through `(t₀, z t₀)` on an open interval around `t₀` into a solution in `U` on an
open interval around `t₀` reaching `b` and agreeing with `z` on `[t₀, b)`. -/
private theorem exists_Ioo_forall_hasDerivAt_eqOn_Ico
    (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀)) (hb : t₀ < b)
    (hz : ∀ t ∈ Ioo t₀ b, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Ioi t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    ∃ a < t₀, ∃ w : ℝ → E, (∀ s ∈ Ioo a b, HasDerivAt w (V (s, w s)) s ∧ (s, w s) ∈ U) ∧
      EqOn w z (Ico t₀ b) := by
  obtain ⟨y, a, c, hy, hy₀, h₀', -⟩ := h₀
  have hz₀ : HasDerivWithinAt z (V (t₀, z t₀)) (Ici t₀) t₀ :=
    ode_hasDerivWithinAt_Ici_of_continuousWithinAt hb (fun t ht ↦ (hz t ht).1) hzc hV
  -- Glue `y` before `t₀` to `z` after `t₀` across the degenerate window `[t₀, t₀]`.
  obtain ⟨w, hwy, -, hwz, hw⟩ := exists_eq_hasDerivAt_of_hasDerivWithinAt_Icc
    (v := fun t x ↦ V (t, x)) (E₀ := y) (W := z) (E₁ := z) (I := Ioo a b) le_rfl hy₀ rfl
    (fun t ht htt₀ ↦ (hy t ⟨ht.1, htt₀.trans_lt h₀'.2⟩).1.hasDerivWithinAt)
    (fun t ht ↦ by
      obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
      exact hz₀.mono Icc_subset_Ici_self)
    (fun t ht htt₀ ↦ by
      rcases htt₀.eq_or_lt with rfl | h
      · exact hz₀
      · exact (hz t ⟨h, ht.2⟩).1.hasDerivWithinAt)
  refine ⟨a, h₀'.1, w, fun s hs ↦ ⟨hw s hs, ?_⟩, fun s hs ↦ hwz s hs.1⟩
  rcases le_or_gt s t₀ with h | h
  · rw [hwy s h]
    exact (hy s ⟨hs.1, h.trans_lt h₀'.2⟩).2
  · rw [hwz s h.le]
    exact (hz s ⟨h, hs.2⟩).2

/-- A solution `z` on `Ioo a t₀`, continuous from the left at `t₀` where `V` is continuous, glues
with a solution through `(t₀, z t₀)` on an open interval around `t₀` into a solution in `U` on an
open interval from `a` around `t₀`, agreeing with `z` on `(a, t₀]`. -/
private theorem exists_Ioo_forall_hasDerivAt_eqOn_Ioc
    (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀)) (ha : a < t₀)
    (hz : ∀ t ∈ Ioo a t₀, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Iio t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    ∃ b > t₀, ∃ w : ℝ → E, (∀ s ∈ Ioo a b, HasDerivAt w (V (s, w s)) s ∧ (s, w s) ∈ U) ∧
      EqOn w z (Ioc a t₀) := by
  obtain ⟨y, c, b, hy, hy₀, h₀', -⟩ := h₀
  have hz₀ : HasDerivWithinAt z (V (t₀, z t₀)) (Iic t₀) t₀ :=
    ode_hasDerivWithinAt_Iic_of_continuousWithinAt ha (fun t ht ↦ (hz t ht).1) hzc hV
  -- Glue `z` before `t₀` to `y` after `t₀` across the degenerate window `[t₀, t₀]`.
  obtain ⟨w, hwz, -, hwy, hw⟩ := exists_eq_hasDerivAt_of_hasDerivWithinAt_Icc
    (v := fun t x ↦ V (t, x)) (E₀ := z) (W := z) (E₁ := y) (I := Ioo a b) le_rfl rfl hy₀.symm
    (fun t ht htt₀ ↦ by
      rcases htt₀.eq_or_lt with rfl | h
      · exact hz₀
      · exact (hz t ⟨ht.1, h⟩).1.hasDerivWithinAt)
    (fun t ht ↦ by
      obtain rfl : t = t₀ := le_antisymm ht.2 ht.1
      exact hz₀.mono Icc_subset_Iic_self)
    (fun t ht htt₀ ↦ (hy t ⟨h₀'.1.trans_le htt₀, ht.2⟩).1.hasDerivWithinAt)
  refine ⟨b, h₀'.2, w, fun s hs ↦ ⟨hw s hs, ?_⟩, fun s hs ↦ hwz s hs.2⟩
  rcases lt_or_ge s t₀ with h | h
  · rw [hwz s h.le]
    exact (hz s ⟨hs.1, h⟩).2
  · rw [hwy s h]
    exact (hy s ⟨h₀'.1.trans_le h, hs.2⟩).2

/-- **Solutions starting at `t₀` lie in the maximal interval.** If `z` solves
`z' t = V (t, z t)` in `U` on `Ioo t₀ b`, is continuous from the right at `t₀`, `V` is continuous
at `(t₀, z t₀)`, and some solution passes through `(t₀, z t₀)` (that is, `t₀` lies in the maximal
interval through `z t₀` at time `t₀`), then `[t₀, b)` lies in that maximal interval. -/
theorem Ico_subset_odeMaximalInterval (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀))
    (hb : t₀ < b) (hz : ∀ t ∈ Ioo t₀ b, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Ioi t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    Ico t₀ b ⊆ odeMaximalInterval V U t₀ (z t₀) := by
  obtain ⟨a, ha, w, hw, hwz⟩ := exists_Ioo_forall_hasDerivAt_eqOn_Ico h₀ hb hz hzc hV
  exact (Ico_subset_Ioo_left ha).trans
    (Ioo_subset_odeMaximalInterval hw ⟨ha, hb⟩ (hwz ⟨le_rfl, hb⟩))

/-- **Solutions ending at `t₀` lie in the maximal interval.** If `z` solves `z' t = V (t, z t)`
in `U` on `Ioo a t₀`, is continuous from the left at `t₀`, `V` is continuous at `(t₀, z t₀)`, and
`t₀` lies in the maximal interval through `z t₀` at time `t₀`, then `(a, t₀]` lies in that
maximal interval. -/
theorem Ioc_subset_odeMaximalInterval (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀))
    (ha : a < t₀) (hz : ∀ t ∈ Ioo a t₀, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Iio t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    Ioc a t₀ ⊆ odeMaximalInterval V U t₀ (z t₀) := by
  obtain ⟨b, hb, w, hw, hwz⟩ := exists_Ioo_forall_hasDerivAt_eqOn_Ioc h₀ ha hz hzc hV
  exact (Ioc_subset_Ioo_right hb).trans
    (Ioo_subset_odeMaximalInterval hw ⟨ha, hb⟩ (hwz ⟨ha, le_rfl⟩))

variable (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
  ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
include hVL

/-- **The maximal solution extends every solution through `(t₀, x₀)`.** If `V` is Lipschitz in the
state, locally uniformly in time, on `U`, a solution in `U` on an open interval around `t₀` with
value `x₀` at `t₀` is the restriction of `TauCeti.odeMaximalSolution V U t₀ x₀` to that
interval. -/
theorem eqOn_odeMaximalSolution
    (hz : ∀ s ∈ Ioo a b, HasDerivAt z (V (s, z s)) s ∧ (s, z s) ∈ U) (h₀ : t₀ ∈ Ioo a b)
    (hx : z t₀ = x₀) : EqOn (odeMaximalSolution V U t₀ x₀) z (Ioo a b) := by
  intro t ht
  obtain ⟨δ, c, d, hδ, hδx, hc₀, htcd, heq⟩ :=
    exists_odeMaximalSolution_eq (Ioo_subset_odeMaximalInterval hz h₀ hx ht)
  -- Both solutions solve the equation on the common interval `J`, which contains `t₀` and `t`.
  set J := Ioo (max a c) (min b d)
  have hJδ : J ⊆ Ioo c d := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  have hJz : J ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  rw [heq]
  exact isPreconnected_Ioo.ode_eqOn (fun s hs ↦ hVL _ (hδ s (hJδ hs)).2)
    ⟨max_lt h₀.1 hc₀.1, lt_min h₀.2 hc₀.2⟩ (hδx.trans hx.symm)
    (fun s hs ↦ (hδ s (hJδ hs)).1.hasDerivWithinAt)
    (fun s hs ↦ (hz s (hJz hs)).1.hasDerivWithinAt) ⟨max_lt ht.1 htcd.1, lt_min ht.2 htcd.2⟩

/-- **The maximal solution is a solution** of `z' t = V (t, z t)` on the maximal interval of
existence, if `V` is Lipschitz in the state, locally uniformly in time, on `U`. -/
theorem hasDerivAt_odeMaximalSolution (h : t ∈ odeMaximalInterval V U t₀ x₀) :
    HasDerivAt (odeMaximalSolution V U t₀ x₀) (V (t, odeMaximalSolution V U t₀ x₀ t)) t := by
  obtain ⟨z, a, b, hz, hx, h₀, ht⟩ := h
  have heq := eqOn_odeMaximalSolution hVL hz h₀ hx
  rw [heq ht]
  exact (hz t ht).1.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2))

/-- **Time reversal of the maximal solution.** If `V` is Lipschitz in the state, locally uniformly
in time, on `U`, then `t ↦ TauCeti.odeMaximalSolution V U t₀ x₀ (-t)` is the maximal solution of
`z' t = -V (-t, z t)` in the reflected set `{(t, x) | (-t, x) ∈ U}` through `x₀` at time `-t₀`. -/
theorem odeMaximalSolution_neg (t : ℝ) :
    odeMaximalSolution V U t₀ x₀ (-t) =
      odeMaximalSolution (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ t := by
  by_cases h : -t ∈ odeMaximalInterval V U t₀ x₀
  · obtain ⟨z, a, b, hz, hx, h₀, ht, heq⟩ := exists_odeMaximalSolution_eq h
    rw [heq]
    exact (eqOn_odeMaximalSolution (fun _ hp ↦ ode_lipschitzOnWith_neg (hVL _ hp))
      (z := fun u ↦ z (-u)) (hasDerivAt_neg_and_mem hz) ⟨neg_lt_neg h₀.2, neg_lt_neg h₀.1⟩
      (by simpa using hx) ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm
  · have h' : t ∉ odeMaximalInterval (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ := by
      rwa [← neg_odeMaximalInterval, Set.mem_neg]
    rw [odeMaximalSolution_of_notMem h, odeMaximalSolution_of_notMem h']

/-- Any two times of the maximal interval lie in an open interval inside it, on which the maximal
solution is a solution in `U`. -/
private theorem exists_Ioo_forall_hasDerivAt_odeMaximalSolution {t₁ t₂ : ℝ}
    (h₁ : t₁ ∈ odeMaximalInterval V U t₀ x₀) (h₂ : t₂ ∈ odeMaximalInterval V U t₀ x₀) :
    ∃ a b : ℝ, t₁ ∈ Ioo a b ∧ t₂ ∈ Ioo a b ∧ ∀ s ∈ Ioo a b,
      HasDerivAt (odeMaximalSolution V U t₀ x₀) (V (s, odeMaximalSolution V U t₀ x₀ s)) s ∧
        (s, odeMaximalSolution V U t₀ x₀ s) ∈ U := by
  obtain ⟨a, b, hab, hsub⟩ := isOpen_odeMaximalInterval.exists_Ioo_subset_of_uIcc_subset
    (ordConnected_odeMaximalInterval.uIcc_subset h₁ h₂)
  exact ⟨a, b, hab left_mem_uIcc, hab right_mem_uIcc, fun s hs ↦
    ⟨hasDerivAt_odeMaximalSolution hVL (hsub hs),
      prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval (hsub hs)⟩⟩

private theorem odeMaximalInterval_subset_odeMaximalInterval_odeMaximalSolution {t₁ : ℝ}
    (h₁ : t₁ ∈ odeMaximalInterval V U t₀ x₀) :
    odeMaximalInterval V U t₀ x₀ ⊆
      odeMaximalInterval V U t₁ (odeMaximalSolution V U t₀ x₀ t₁) := fun _ ht ↦ by
  obtain ⟨a, b, h₁', ht', hz⟩ := exists_Ioo_forall_hasDerivAt_odeMaximalSolution hVL h₁ ht
  exact Ioo_subset_odeMaximalInterval hz h₁' rfl ht'

/-- **Restarting the maximal solution.** If `V` is Lipschitz in the state, locally uniformly in
time, on `U`, the maximal solution through its own value at a time `t₁` of its maximal interval
agrees with it on that interval. -/
theorem eqOn_odeMaximalSolution_odeMaximalSolution {t₁ : ℝ}
    (h₁ : t₁ ∈ odeMaximalInterval V U t₀ x₀) :
    EqOn (odeMaximalSolution V U t₁ (odeMaximalSolution V U t₀ x₀ t₁))
      (odeMaximalSolution V U t₀ x₀) (odeMaximalInterval V U t₀ x₀) := fun _ ht ↦ by
  obtain ⟨a, b, h₁', ht', hz⟩ := exists_Ioo_forall_hasDerivAt_odeMaximalSolution hVL h₁ ht
  exact eqOn_odeMaximalSolution hVL hz h₁' rfl ht'

/-- **Restarting the maximal interval.** If `V` is Lipschitz in the state, locally uniformly in
time, on `U`, the maximal interval through the value of the maximal solution at a time `t₁` of its
maximal interval is that same interval: the maximal solution through `(t₁, z t₁)` is the maximal
solution through `(t₀, x₀)` (`TauCeti.eqOn_odeMaximalSolution_odeMaximalSolution`). -/
theorem odeMaximalInterval_odeMaximalSolution {t₁ : ℝ}
    (h₁ : t₁ ∈ odeMaximalInterval V U t₀ x₀) :
    odeMaximalInterval V U t₁ (odeMaximalSolution V U t₀ x₀ t₁) =
      odeMaximalInterval V U t₀ x₀ := by
  refine (odeMaximalInterval_subset_odeMaximalInterval_odeMaximalSolution hVL h₁).antisymm' ?_
  have h₀ := self_mem_odeMaximalInterval_of_nonempty ⟨t₁, h₁⟩
  have hx := eqOn_odeMaximalSolution_odeMaximalSolution hVL h₁ h₀
  rw [odeMaximalSolution_self] at hx
  simpa only [hx] using odeMaximalInterval_subset_odeMaximalInterval_odeMaximalSolution hVL
    (odeMaximalInterval_subset_odeMaximalInterval_odeMaximalSolution hVL h₁ h₀)

/-- **Shrinking the domain.** If `V` is Lipschitz in the state, locally uniformly in time, on `U`,
and `U' ⊆ U`, the maximal solution in `U'` is the restriction of the maximal solution in `U` to
the maximal interval in `U'`, which is contained in the maximal interval in `U`
(`TauCeti.odeMaximalInterval_mono`). -/
theorem eqOn_odeMaximalSolution_of_subset {U' : Set (ℝ × E)} (hU' : U' ⊆ U) :
    EqOn (odeMaximalSolution V U' t₀ x₀) (odeMaximalSolution V U t₀ x₀)
      (odeMaximalInterval V U' t₀ x₀) := fun _ ht ↦ by
  obtain ⟨w, a, b, hw, hx, h₀, ht', heq⟩ := exists_odeMaximalSolution_eq ht
  rw [heq, eqOn_odeMaximalSolution hVL (fun s hs ↦ ⟨(hw s hs).1, hU' (hw s hs).2⟩) h₀ hx ht']

/-- **The maximal solution extends every solution starting at `t₀`.** If `V` is Lipschitz in the
state, locally uniformly in time, on `U`, and `z` solves `z' t = V (t, z t)` in `U` on
`Ioo t₀ b`, is continuous from the right at `t₀`, where `V` is continuous, and `t₀` lies in the
maximal interval through `z t₀` at time `t₀`, then the maximal solution through `(t₀, z t₀)`
agrees with `z` on `[t₀, b)`. -/
theorem eqOn_odeMaximalSolution_Ico (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀))
    (hb : t₀ < b) (hz : ∀ t ∈ Ioo t₀ b, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Ioi t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    EqOn (odeMaximalSolution V U t₀ (z t₀)) z (Ico t₀ b) := fun t ht ↦ by
  obtain ⟨a, ha, w, hw, hwz⟩ := exists_Ioo_forall_hasDerivAt_eqOn_Ico h₀ hb hz hzc hV
  rw [← hwz ht, ← hwz ⟨le_rfl, hb⟩]
  exact eqOn_odeMaximalSolution hVL hw ⟨ha, hb⟩ rfl (Ico_subset_Ioo_left ha ht)

/-- **The maximal solution extends every solution ending at `t₀`.** If `V` is Lipschitz in the
state, locally uniformly in time, on `U`, and `z` solves `z' t = V (t, z t)` in `U` on
`Ioo a t₀`, is continuous from the left at `t₀`, where `V` is continuous, and `t₀` lies in the
maximal interval through `z t₀` at time `t₀`, then the maximal solution through `(t₀, z t₀)`
agrees with `z` on `(a, t₀]`. -/
theorem eqOn_odeMaximalSolution_Ioc (h₀ : t₀ ∈ odeMaximalInterval V U t₀ (z t₀))
    (ha : a < t₀) (hz : ∀ t ∈ Ioo a t₀, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U)
    (hzc : ContinuousWithinAt z (Iio t₀) t₀) (hV : ContinuousAt V (t₀, z t₀)) :
    EqOn (odeMaximalSolution V U t₀ (z t₀)) z (Ioc a t₀) := fun t ht ↦ by
  obtain ⟨b, hb, w, hw, hwz⟩ := exists_Ioo_forall_hasDerivAt_eqOn_Ioc h₀ ha hz hzc hV
  rw [← hwz ht, ← hwz ⟨ha, le_rfl⟩]
  exact eqOn_odeMaximalSolution hVL hw ⟨ha, hb⟩ rfl (Ioc_subset_Ioo_right hb ht)

variable [CompleteSpace E] (hU : IsOpen U) (hVc : ContinuousOn V U)
include hU hVc

/-- **The maximal solution has no cluster point over `U` at a finite right endpoint.** If the
maximal interval of existence has least upper bound `b`, then as `t → b⁻` the maximal solution does
not accumulate at any state `y` with `(b, y) ∈ U`. -/
theorem not_mapClusterPt_nhdsLT_odeMaximalSolution
    (hb : IsLUB (odeMaximalInterval V U t₀ x₀) b) {y : E} (hy : (b, y) ∈ U) :
    ¬ MapClusterPt y (𝓝[<] b) (odeMaximalSolution V U t₀ x₀) := by
  intro hcl
  obtain ⟨a, ha, hb₀, hsub⟩ := exists_Ioo_subset_odeMaximalInterval_of_isLUB hb
  obtain ⟨c, hbc, δ, hδ, hδeq⟩ := ode_exists_gt_of_mapClusterPt
    (hVc.eventually_continuousAt (hU.mem_nhds hy)) (hVL _ hy)
    (fun t ht ↦ hasDerivAt_odeMaximalSolution hVL (hsub ht)) hcl
  obtain ⟨s, hbs, hs⟩ := exists_gt_mem_odeMaximalInterval hU hy ⟨ha, hb₀⟩ hsub hbc hδ
    hδeq hcl
  exact (hb.1 hs).not_gt hbs

/-- **The escape lemma at a finite right endpoint.** If the maximal interval of existence has
least upper bound `b`, the graph `t ↦ (t, z t)` of the maximal solution eventually leaves every
compact subset of `U` as `t → b⁻`. -/
theorem eventually_notMem_nhdsLT_odeMaximalSolution
    (hb : IsLUB (odeMaximalInterval V U t₀ x₀) b) {C : Set (ℝ × E)} (hC : IsCompact C)
    (hCU : C ⊆ U) : ∀ᶠ t in 𝓝[<] b, (t, odeMaximalSolution V U t₀ x₀ t) ∉ C := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨y, hyC, hy⟩ := hC.exists_mem_mapClusterPt_of_frequently_prodMk_mem nhdsWithin_le_nhds h
  exact not_mapClusterPt_nhdsLT_odeMaximalSolution hVL hU hVc hb (hCU hyC) hy

/-- **The maximal solution has no cluster point over `U` at a finite left endpoint.** If the
maximal interval of existence has greatest lower bound `a`, then as `t → a⁺` the maximal solution
does not accumulate at any state `y` with `(a, y) ∈ U`. -/
theorem not_mapClusterPt_nhdsGT_odeMaximalSolution
    (ha : IsGLB (odeMaximalInterval V U t₀ x₀) a) {y : E} (hy : (a, y) ∈ U) :
    ¬ MapClusterPt y (𝓝[>] a) (odeMaximalSolution V U t₀ x₀) := by
  -- Reverse time and apply the result at the finite right endpoint `-a`.
  intro hcl
  rw [← isLUB_neg', neg_odeMaximalInterval] at ha
  refine not_mapClusterPt_nhdsLT_odeMaximalSolution (V := fun p ↦ -V (-p.1, p.2))
    (U := {p | (-p.1, p.2) ∈ U}) (fun _ hp ↦ ode_lipschitzOnWith_neg (hVL _ hp))
    (ode_isOpen_neg hU) (ode_continuousOn_neg hVc) ha (y := y)
    (by simpa using hy) ?_
  refine MapClusterPt.of_comp (φ := Neg.neg) (p := 𝓝[>] a)
    (by simpa using tendsto_neg_nhdsGT_neg (a := -a)) ?_
  simpa [Function.comp_def, ← odeMaximalSolution_neg hVL] using hcl

/-- **The escape lemma at a finite left endpoint.** If the maximal interval of existence has
greatest lower bound `a`, the graph `t ↦ (t, z t)` of the maximal solution eventually leaves every
compact subset of `U` as `t → a⁺`. -/
theorem eventually_notMem_nhdsGT_odeMaximalSolution
    (ha : IsGLB (odeMaximalInterval V U t₀ x₀) a) {C : Set (ℝ × E)} (hC : IsCompact C)
    (hCU : C ⊆ U) : ∀ᶠ t in 𝓝[>] a, (t, odeMaximalSolution V U t₀ x₀ t) ∉ C := by
  refine not_frequently.1 fun h ↦ ?_
  obtain ⟨y, hyC, hy⟩ := hC.exists_mem_mapClusterPt_of_frequently_prodMk_mem nhdsWithin_le_nhds h
  exact not_mapClusterPt_nhdsGT_odeMaximalSolution hVL hU hVc ha (hCU hyC) hy

/-- **Compact containment forces extension through a finite time.** Let `(t₀, x₀) ∈ U` and
`t₀ ≤ b`. If, at the times of `[t₀, b)` where it is defined, the graph of the maximal solution lies
in one compact subset `C` of `U`, then the maximal solution is defined at the finite time `b`. -/
theorem mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico (h₀ : (t₀, x₀) ∈ U) (hb : t₀ ≤ b)
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hmaps : MapsTo (fun t ↦ (t, odeMaximalSolution V U t₀ x₀ t))
      (odeMaximalInterval V U t₀ x₀ ∩ Ico t₀ b) C) :
    b ∈ odeMaximalInterval V U t₀ x₀ := by
  have hself := (self_mem_odeMaximalInterval_iff hU hVc hVL).2 h₀
  by_contra hbJ
  -- The maximal interval lies below `b`, so it has a least upper bound `b' ≤ b`.
  have hub : b ∈ upperBounds (odeMaximalInterval V U t₀ x₀) := fun u hu ↦ le_of_not_ge fun hbu ↦
    hbJ (ordConnected_odeMaximalInterval.out hself hu ⟨hb, hbu⟩)
  have hlub := isLUB_csSup ⟨t₀, hself⟩ ⟨b, hub⟩
  obtain ⟨_, ha', ht₀b', hsub⟩ := exists_Ioo_subset_odeMaximalInterval_of_isLUB hlub
  -- Before `b'` the graph stays in `C`, which it must eventually leave.
  have hin : ∀ᶠ t in 𝓝[<] sSup (odeMaximalInterval V U t₀ x₀),
      (t, odeMaximalSolution V U t₀ x₀ t) ∈ C := by
    filter_upwards [Ioo_mem_nhdsLT ht₀b'] with t ht
    exact hmaps ⟨hsub ⟨ha'.trans ht.1, ht.2⟩, ht.1.le, ht.2.trans_le (csSup_le ⟨t₀, hself⟩ hub)⟩
  exact (hin.and (eventually_notMem_nhdsLT_odeMaximalSolution hVL hU hVc hlub hC hCU)).exists.elim
    fun _ h ↦ h.2 h.1

/-- **Compact containment forces extension through a finite time in the past.** Let
`(t₀, x₀) ∈ U` and `a ≤ t₀`. If, at the times of `(a, t₀]` where it is defined, the graph of the
maximal solution lies in one compact subset `C` of `U`, then the maximal solution is defined at the
finite time `a`. -/
theorem mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc (h₀ : (t₀, x₀) ∈ U) (ha : a ≤ t₀)
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hmaps : MapsTo (fun t ↦ (t, odeMaximalSolution V U t₀ x₀ t))
      (odeMaximalInterval V U t₀ x₀ ∩ Ioc a t₀) C) :
    a ∈ odeMaximalInterval V U t₀ x₀ := by
  -- Reverse time: on `[-t₀, -a)` the reversed graph lies in the reflection of `C`.
  have hσ : Continuous fun p : ℝ × E ↦ (-p.1, p.2) := by fun_prop
  rw [← Set.neg_mem_neg, neg_odeMaximalInterval]
  refine mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico (V := fun p ↦ -V (-p.1, p.2))
    (U := {p | (-p.1, p.2) ∈ U}) (fun _ hp ↦ ode_lipschitzOnWith_neg (hVL _ hp))
    (ode_isOpen_neg hU) (ode_continuousOn_neg hVc) (by simpa using h₀) (neg_le_neg ha)
    (hC.image hσ) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    simpa using hCU hp
  · rintro t ⟨ht, ht'⟩
    rw [← neg_odeMaximalInterval, Set.mem_neg] at ht
    refine ⟨(-t, odeMaximalSolution V U t₀ x₀ (-t)),
      hmaps ⟨ht, by linarith [ht'.2], by linarith [ht'.1]⟩, ?_⟩
    simp [odeMaximalSolution_neg hVL]

omit [CompleteSpace E] hU hVc in
/-- A solution in `U` on an order-connected set of times containing `t₀` agrees with the maximal
solution through its value at `t₀` wherever both are defined. -/
private theorem eqOn_odeMaximalSolution_inter {J : Set ℝ} (hJ : J.OrdConnected) (h₀ : t₀ ∈ J)
    (hz : ∀ t ∈ J, HasDerivWithinAt z (V (t, z t)) J t ∧ (t, z t) ∈ U) :
    EqOn (odeMaximalSolution V U t₀ (z t₀)) z (odeMaximalInterval V U t₀ (z t₀) ∩ J) := by
  intro t ht
  refine IsPreconnected.ode_eqOn (ordConnected_odeMaximalInterval.inter hJ).isPreconnected
    (fun r hr ↦ hVL _ (prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval hr.1))
    ⟨self_mem_odeMaximalInterval_of_nonempty ⟨t, ht.1⟩, h₀⟩ odeMaximalSolution_self
    (fun r hr ↦ (hasDerivAt_odeMaximalSolution hVL hr.1).hasDerivWithinAt)
    (fun r hr ↦ (hz r hr.2).1.mono inter_subset_right) ht

/-- **The maximal interval contains every interval of existence.** If `z` solves
`z' t = V (t, z t)` in `U` on an order-connected set `J` containing `t₀`, which need not be open and
on which derivatives are taken within `J`, then `J` lies in the maximal interval through
`(t₀, z t₀)`. -/
theorem subset_odeMaximalInterval {J : Set ℝ} (hJ : J.OrdConnected) (h₀ : t₀ ∈ J)
    (hz : ∀ t ∈ J, HasDerivWithinAt z (V (t, z t)) J t ∧ (t, z t) ∈ U) :
    J ⊆ odeMaximalInterval V U t₀ (z t₀) := by
  have heq := eqOn_odeMaximalSolution_inter hVL hJ h₀ hz
  have hc : ContinuousOn (fun t ↦ (t, z t)) J :=
    continuousOn_id.prodMk fun t ht ↦ (hz t ht).1.continuousWithinAt
  -- Up to a time `b ∈ J` the graph stays in the compact graph of `z` over `[[t₀, b]] ⊆ J`.
  intro b hb
  have hsub : uIcc t₀ b ⊆ J := hJ.uIcc_subset h₀ hb
  have hC := isCompact_uIcc.image_of_continuousOn (hc.mono hsub)
  have hCU : (fun t ↦ (t, z t)) '' uIcc t₀ b ⊆ U :=
    image_subset_iff.2 fun t ht ↦ (hz t (hsub ht)).2
  have hmem {t : ℝ} (ht : t ∈ odeMaximalInterval V U t₀ (z t₀)) (htb : t ∈ uIcc t₀ b) :
      (t, odeMaximalSolution V U t₀ (z t₀) t) ∈ (fun t ↦ (t, z t)) '' uIcc t₀ b :=
    ⟨t, htb, by rw [heq ⟨ht, hsub htb⟩]⟩
  rcases le_total t₀ b with h | h
  · exact mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico hVL hU hVc (hz t₀ h₀).2 h hC hCU
      fun t ht ↦ hmem ht.1 (Icc_subset_uIcc (Ico_subset_Icc_self ht.2))
  · exact mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc hVL hU hVc (hz t₀ h₀).2 h hC hCU
      fun t ht ↦ hmem ht.1 (Icc_subset_uIcc' (Ioc_subset_Icc_self ht.2))

/-- **The maximal solution extends every solution.** If `z` solves `z' t = V (t, z t)` in `U` on an
order-connected set `J` containing `t₀`, which need not be open and on which derivatives are taken
within `J`, then the maximal solution through `(t₀, z t₀)` agrees with `z` on `J`. -/
theorem eqOn_odeMaximalSolution_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) (h₀ : t₀ ∈ J)
    (hz : ∀ t ∈ J, HasDerivWithinAt z (V (t, z t)) J t ∧ (t, z t) ∈ U) :
    EqOn (odeMaximalSolution V U t₀ (z t₀)) z J := fun _ ht ↦
  eqOn_odeMaximalSolution_inter hVL hJ h₀ hz
    ⟨subset_odeMaximalInterval hVL hU hVc hJ h₀ hz ht, ht⟩

end TauCeti

namespace TauCeti

/-! ### Autonomous equations

A field `V : E → E` on a set `D` of states is the time-dependent field `fun p ↦ V p.2` on
`Prod.snd ⁻¹' D`, which is open when `D` is. If `V` is Lipschitz near every point of `D`, the
following two lemmas give the Lipschitz and continuity hypotheses of this file. -/

omit [NormedSpace ℝ E] in
/-- If `V` is Lipschitz near the state of `p`, the autonomous field `fun p ↦ V p.2` is Lipschitz in
the state, uniformly in time, near `p`. -/
theorem ode_lipschitzOnWith_comp_snd {V : E → E} {p : ℝ × E}
    (hV : ∃ K, ∃ s ∈ 𝓝 p.2, LipschitzOnWith K V s) :
    ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V x) {x | (r, x) ∈ s} := by
  obtain ⟨K, s, hs, hK⟩ := hV
  exact ⟨K, Prod.snd ⁻¹' s, continuousAt_snd hs, fun _ ↦ hK⟩

omit [NormedSpace ℝ E] in
/-- If `V` is Lipschitz near every point of `D`, the autonomous field `fun p ↦ V p.2` is continuous
on the times and states with state in `D`. -/
theorem ode_continuousOn_comp_snd {V : E → E} {D : Set E}
    (hV : ∀ x ∈ D, ∃ K, ∃ s ∈ 𝓝 x, LipschitzOnWith K V s) :
    ContinuousOn (fun p : ℝ × E ↦ V p.2) (Prod.snd ⁻¹' D) := fun p hp ↦ by
  obtain ⟨K, s, hs, hK⟩ := hV p.2 hp
  exact ((hK.continuousOn.continuousAt hs).comp continuousAt_snd).continuousWithinAt

/-! ### Maximal solutions as a predicate

`TauCeti.odeMaximalSolution` constructs the maximal solution through a given point. Here being
maximal is a property of a curve and an interval, with no initial time singled out; the two agree by
`TauCeti.IsODEMaximalSolution.odeMaximalInterval_eq` and
`TauCeti.IsODEMaximalSolution.eqOn_odeMaximalSolution`. -/

/-- `z` is a maximal solution of `z' t = V (t, z t)` in `U`, and `I` is its interval of existence:
`z` is a solution in `U` on the nonempty interval `I`, which need not be assumed open and on which
derivatives are taken within `I`, and no solution in `U` on a larger interval extends it. Values of
`z` outside `I` play no role (`TauCeti.IsODEMaximalSolution.congr`). -/
structure IsODEMaximalSolution (V : ℝ × E → E) (U : Set (ℝ × E)) (z : ℝ → E) (I : Set ℝ) :
    Prop where
  /-- A maximal solution solves the equation in `U`. -/
  hasDerivWithinAt_and_mem : ∀ t ∈ I, HasDerivWithinAt z (V (t, z t)) I t ∧ (t, z t) ∈ U
  /-- The times of existence form an interval. -/
  ordConnected : I.OrdConnected
  /-- The interval of existence is nonempty. -/
  nonempty : I.Nonempty
  /-- No solution on a larger interval extends a maximal solution. -/
  eq_of_subset : ∀ (J : Set ℝ) (w : ℝ → E), J.OrdConnected → I ⊆ J →
    (∀ t ∈ J, HasDerivWithinAt w (V (t, w t)) J t ∧ (t, w t) ∈ U) → EqOn w z I → J = I

section IsODEMaximalSolution

variable {V : ℝ × E → E} {U : Set (ℝ × E)} {t₀ : ℝ} {x₀ : E} {z w : ℝ → E} {I J : Set ℝ}
  {a b : ℝ}

/-- A curve which agrees with a maximal solution on its interval of existence is a maximal solution
with the same interval. -/
theorem IsODEMaximalSolution.congr (h : IsODEMaximalSolution V U z I) (hw : EqOn w z I) :
    IsODEMaximalSolution V U w I where
  hasDerivWithinAt_and_mem t ht := by
    rw [hw ht]
    exact ⟨(h.hasDerivWithinAt_and_mem t ht).1.congr hw (hw ht),
      (h.hasDerivWithinAt_and_mem t ht).2⟩
  ordConnected := h.ordConnected
  nonempty := h.nonempty
  eq_of_subset J y hJ hIJ hy hyw := h.eq_of_subset J y hJ hIJ hy (hyw.trans hw)

/-- A solution for all times is maximal. -/
theorem isODEMaximalSolution_univ (hz : ∀ t, HasDerivAt z (V (t, z t)) t ∧ (t, z t) ∈ U) :
    IsODEMaximalSolution V U z univ where
  hasDerivWithinAt_and_mem t _ := ⟨(hz t).1.hasDerivWithinAt, (hz t).2⟩
  ordConnected := ordConnected_univ
  nonempty := univ_nonempty
  eq_of_subset _ _ _ hJ _ _ := univ_subset_iff.1 hJ

/-- **Symmetries map maximal solutions to maximal solutions.** Let `e` map states to states, of
possibly another equation `y' t = V' (t, y t)` in `U'`, with left inverse `e'`, and let `φ` be a
homeomorphism of the time axis. If `w ↦ e ∘ w ∘ φ` maps solutions of the first equation to solutions
of the second, and `w ↦ e' ∘ w ∘ φ⁻¹` maps solutions of the second to solutions of the first, then
`w ↦ e ∘ w ∘ φ` maps maximal solutions to maximal solutions. -/
theorem IsODEMaximalSolution.comp_homeomorph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V' : ℝ × F → F} {U' : Set (ℝ × F)} (h : IsODEMaximalSolution V U z I) (φ : ℝ ≃ₜ ℝ)
    {e : E → F} {e' : F → E} (hee' : Function.LeftInverse e' e)
    (he : ∀ (w : ℝ → E) (s : Set ℝ),
      (∀ t ∈ s, HasDerivWithinAt w (V (t, w t)) s t ∧ (t, w t) ∈ U) →
        ∀ t ∈ φ ⁻¹' s, HasDerivWithinAt (fun t ↦ e (w (φ t))) (V' (t, e (w (φ t)))) (φ ⁻¹' s) t ∧
          (t, e (w (φ t))) ∈ U')
    (he' : ∀ (w : ℝ → F) (s : Set ℝ),
      (∀ t ∈ s, HasDerivWithinAt w (V' (t, w t)) s t ∧ (t, w t) ∈ U') →
        ∀ t ∈ φ.symm ⁻¹' s, HasDerivWithinAt (fun t ↦ e' (w (φ.symm t)))
          (V (t, e' (w (φ.symm t)))) (φ.symm ⁻¹' s) t ∧ (t, e' (w (φ.symm t))) ∈ U) :
    IsODEMaximalSolution V' U' (fun t ↦ e (z (φ t))) (φ ⁻¹' I) := by
  have hord (ψ : ℝ ≃ₜ ℝ) {s : Set ℝ} (hs : s.OrdConnected) : (ψ ⁻¹' s).OrdConnected :=
    (ψ.isPreconnected_preimage.2 hs.isPreconnected).ordConnected
  refine ⟨he z I h.hasDerivWithinAt_and_mem, hord φ h.ordConnected,
    h.nonempty.preimage φ.surjective, fun J w hJ hIJ hw hwz ↦ ?_⟩
  -- Carry the larger solution back, and use the maximality of `z`.
  have hback := h.eq_of_subset _ _ (hord φ.symm hJ) (fun t ht ↦ hIJ (by simpa using ht))
    (he' w J hw) fun t ht ↦ by
      simp only [hwz (x := φ.symm t) (by simpa using ht), φ.apply_symm_apply, hee' _]
  rw [← hback, ← preimage_comp]
  simp

variable [CompleteSpace E]
  (hVL : ∀ p ∈ U, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
    ∀ r, LipschitzOnWith K (fun x ↦ V (r, x)) {x | (r, x) ∈ s})
  (hU : IsOpen U) (hVc : ContinuousOn V U)
include hVL hU hVc

/-- **Existence of maximal solutions.** The curve `TauCeti.odeMaximalSolution V U t₀ x₀` through a
point `(t₀, x₀)` of `U` is a maximal solution, with interval of existence
`TauCeti.odeMaximalInterval V U t₀ x₀`. -/
theorem isODEMaximalSolution_odeMaximalSolution (h₀ : (t₀, x₀) ∈ U) :
    IsODEMaximalSolution V U (odeMaximalSolution V U t₀ x₀) (odeMaximalInterval V U t₀ x₀) := by
  have hself := (self_mem_odeMaximalInterval_iff hU hVc hVL).2 h₀
  refine ⟨fun t ht ↦ ⟨(hasDerivAt_odeMaximalSolution hVL ht).hasDerivWithinAt,
    prodMk_odeMaximalSolution_mem_of_mem_odeMaximalInterval ht⟩, ordConnected_odeMaximalInterval,
    ⟨t₀, hself⟩, fun J w hJ hIJ hw hwz ↦ hIJ.antisymm' ?_⟩
  have hw₀ : w t₀ = x₀ := (hwz hself).trans odeMaximalSolution_self
  simpa only [hw₀] using subset_odeMaximalInterval hVL hU hVc hJ (hIJ hself) hw

namespace IsODEMaximalSolution

/-- A maximal solution agrees on its interval of existence with the maximal solution constructed
through any of its points. -/
theorem eqOn_odeMaximalSolution (h : IsODEMaximalSolution V U z I) (ht₀ : t₀ ∈ I) :
    EqOn (odeMaximalSolution V U t₀ (z t₀)) z I :=
  eqOn_odeMaximalSolution_of_ordConnected hVL hU hVc h.ordConnected ht₀ h.hasDerivWithinAt_and_mem

/-- The interval of existence of a maximal solution is the maximal interval through any of its
points. -/
theorem odeMaximalInterval_eq (h : IsODEMaximalSolution V U z I) (ht₀ : t₀ ∈ I) :
    odeMaximalInterval V U t₀ (z t₀) = I :=
  h.eq_of_subset _ _ ordConnected_odeMaximalInterval
    (subset_odeMaximalInterval hVL hU hVc h.ordConnected ht₀ h.hasDerivWithinAt_and_mem)
    (isODEMaximalSolution_odeMaximalSolution hVL hU hVc
      (h.hasDerivWithinAt_and_mem t₀ ht₀).2).hasDerivWithinAt_and_mem
    (h.eqOn_odeMaximalSolution hVL hU hVc ht₀)

/-- The interval of existence of a maximal solution is open. -/
theorem isOpen (h : IsODEMaximalSolution V U z I) : IsOpen I := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  rw [← h.odeMaximalInterval_eq hVL hU hVc ht₀]
  exact isOpen_odeMaximalInterval

/-- **A maximal solution extends every solution.** A solution in `U` on an interval `J` that meets a
maximal solution at some time lives within its interval of existence, and agrees with it. -/
theorem subset_and_eqOn (h : IsODEMaximalSolution V U z I)
    (hw : ∀ t ∈ J, HasDerivWithinAt w (V (t, w t)) J t ∧ (t, w t) ∈ U) (hJ : J.OrdConnected)
    (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) : J ⊆ I ∧ EqOn w z J := by
  have hsub := subset_odeMaximalInterval hVL hU hVc hJ ht₀' hw
  have heq := eqOn_odeMaximalSolution_of_ordConnected hVL hU hVc hJ ht₀' hw
  rw [h₀] at hsub heq
  rw [h.odeMaximalInterval_eq hVL hU hVc ht₀] at hsub
  exact ⟨hsub, heq.symm.trans ((h.eqOn_odeMaximalSolution hVL hU hVc ht₀).mono hsub)⟩

/-- **Uniqueness of the maximal solution.** Two maximal solutions which agree at one time have the
same interval of existence and agree on it. -/
theorem eq_and_eqOn (h : IsODEMaximalSolution V U z I) (hw : IsODEMaximalSolution V U w J)
    (ht₀ : t₀ ∈ I) (ht₀' : t₀ ∈ J) (h₀ : w t₀ = z t₀) : J = I ∧ EqOn w z I := by
  have hJI := h.subset_and_eqOn hVL hU hVc hw.hasDerivWithinAt_and_mem hw.ordConnected ht₀ ht₀' h₀
  have hIJ := hw.subset_and_eqOn hVL hU hVc h.hasDerivWithinAt_and_mem h.ordConnected ht₀' ht₀
    h₀.symm
  exact ⟨hJI.1.antisymm hIJ.1, hIJ.2.symm⟩

/-- **Escape at a finite final time.** If the interval of existence of a maximal solution ends at
the finite time `b`, its graph eventually leaves every compact subset of `U` as `t → b⁻`. -/
theorem eventually_notMem_nhdsLT (h : IsODEMaximalSolution V U z I) (hb : IsLUB I b)
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) : ∀ᶠ t in 𝓝[<] b, (t, z t) ∉ C := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  have heq := h.eqOn_odeMaximalSolution hVL hU hVc ht₀
  rw [← h.odeMaximalInterval_eq hVL hU hVc ht₀] at hb heq
  obtain ⟨a, ha, hlt, hsub⟩ := exists_Ioo_subset_odeMaximalInterval_of_isLUB hb
  filter_upwards [eventually_notMem_nhdsLT_odeMaximalSolution hVL hU hVc hb hC hCU,
    Ioo_mem_nhdsLT (ha.trans hlt)] with t ht htb
  rwa [heq (hsub htb)] at ht

/-- **Escape at a finite initial time.** If the interval of existence of a maximal solution begins
at the finite time `a`, its graph eventually leaves every compact subset of `U` as `t → a⁺`. -/
theorem eventually_notMem_nhdsGT (h : IsODEMaximalSolution V U z I) (ha : IsGLB I a)
    {C : Set (ℝ × E)} (hC : IsCompact C) (hCU : C ⊆ U) : ∀ᶠ t in 𝓝[>] a, (t, z t) ∉ C := by
  obtain ⟨t₀, ht₀⟩ := h.nonempty
  have heq := h.eqOn_odeMaximalSolution hVL hU hVc ht₀
  rw [← h.odeMaximalInterval_eq hVL hU hVc ht₀] at ha heq
  obtain ⟨b, hb, hlt, hsub⟩ := exists_Ioo_subset_odeMaximalInterval_of_isGLB ha
  filter_upwards [eventually_notMem_nhdsGT_odeMaximalSolution hVL hU hVc ha hC hCU,
    Ioo_mem_nhdsGT (hlt.trans hb)] with t ht hta
  rwa [heq (hsub hta)] at ht

/-- **Escape from compact sets of states at a finite final time.** If the interval of existence of a
maximal solution ends at the finite time `b`, then as `t → b⁻` the state `z t` eventually leaves
every compact set `C` of states with `{b} × C ⊆ U`. When `U` does not depend on time, these are the
compact sets of admissible states. -/
theorem eventually_apply_notMem_nhdsLT (h : IsODEMaximalSolution V U z I) (hb : IsLUB I b)
    {C : Set E} (hC : IsCompact C) (hCU : ∀ y ∈ C, (b, y) ∈ U) : ∀ᶠ t in 𝓝[<] b, z t ∉ C := by
  -- By compactness of `C`, a compact neighbourhood `K` of `b` satisfies `K ×ˢ C ⊆ U`.
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds
    (hC.eventually_forall_of_forall_eventually (P := fun t y ↦ (t, y) ∈ U)
      fun y hy ↦ hU.mem_nhds (hCU y hy))
  filter_upwards [h.eventually_notMem_nhdsLT hVL hU hVc hb (hKc.prod hC)
    fun p hp ↦ hKU hp.1 p.2 hp.2, nhdsWithin_le_nhds hK] with t ht htK htC using ht ⟨htK, htC⟩

/-- **Escape from compact sets of states at a finite initial time.** If the interval of existence of
a maximal solution begins at the finite time `a`, then as `t → a⁺` the state `z t` eventually leaves
every compact set `C` of states with `{a} × C ⊆ U`. When `U` does not depend on time, these are the
compact sets of admissible states. -/
theorem eventually_apply_notMem_nhdsGT (h : IsODEMaximalSolution V U z I) (ha : IsGLB I a)
    {C : Set E} (hC : IsCompact C) (hCU : ∀ y ∈ C, (a, y) ∈ U) : ∀ᶠ t in 𝓝[>] a, z t ∉ C := by
  -- By compactness of `C`, a compact neighbourhood `K` of `a` satisfies `K ×ˢ C ⊆ U`.
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds
    (hC.eventually_forall_of_forall_eventually (P := fun t y ↦ (t, y) ∈ U)
      fun y hy ↦ hU.mem_nhds (hCU y hy))
  filter_upwards [h.eventually_notMem_nhdsGT hVL hU hVc ha (hKc.prod hC)
    fun p hp ↦ hKU hp.1 p.2 hp.2, nhdsWithin_le_nhds hK] with t ht htK htC using ht ⟨htK, htC⟩

end IsODEMaximalSolution

end IsODEMaximalSolution

/-! ### Concatenation

A solution which follows one field `V₁` in `U₁` up to a time `s` and another field `V₂` in `U₂`
after `s`, continuously at `s`, is the concatenation of two maximal solutions: the maximal
solution of `V₁` through `(t₀, x₀)` up to `s`, followed by the maximal solution of `V₂` through
its value at `s`. Such solutions arise as horizontal lifts of a path made of two `C¹` pieces,
whose velocity jumps at `s`. -/

variable {V₁ V₂ : ℝ × E → E} {U₁ U₂ : Set (ℝ × E)} {t₀ s a b t : ℝ} {x₀ : E} {z : ℝ → E}

/-- **The concatenation of maximal solutions solves the first equation before the junction.** At a
time `t < s` of the maximal interval of `V₁` in `U₁` through `(t₀, x₀)`, the curve following that
maximal solution up to `s` and then any curve `z₂` solves `z' t = V₁ (t, z t)`. -/
theorem hasDerivAt_ite_odeMaximalSolution_of_lt
    (hVL₁ : ∀ p ∈ U₁, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₁ (r, x)) {x | (r, x) ∈ s})
    {z₂ : ℝ → E} (ht : t ∈ odeMaximalInterval V₁ U₁ t₀ x₀) (hts : t < s) :
    HasDerivAt (fun r ↦ if r ≤ s then odeMaximalSolution V₁ U₁ t₀ x₀ r else z₂ r)
      (V₁ (t, odeMaximalSolution V₁ U₁ t₀ x₀ t)) t :=
  (hasDerivAt_odeMaximalSolution hVL₁ ht).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds hts] with r hr using ite_eq_left (le_of_lt hr)

/-- **The concatenation of maximal solutions solves the second equation after the junction.** At a
time `t > s` of the maximal interval of `V₂` in `U₂` through `(s, y)`, the curve following any
curve `z₁` up to `s` and then that maximal solution solves `z' t = V₂ (t, z t)`. -/
theorem hasDerivAt_ite_odeMaximalSolution_of_gt
    (hVL₂ : ∀ p ∈ U₂, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₂ (r, x)) {x | (r, x) ∈ s})
    {z₁ : ℝ → E} {y : E} (ht : t ∈ odeMaximalInterval V₂ U₂ s y) (hst : s < t) :
    HasDerivAt (fun r ↦ if r ≤ s then z₁ r else odeMaximalSolution V₂ U₂ s y r)
      (V₂ (t, odeMaximalSolution V₂ U₂ s y t)) t :=
  (hasDerivAt_odeMaximalSolution hVL₂ ht).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hst] with r hr using ite_eq_right (not_le.2 hr)

/-- **The concatenation of maximal solutions is continuous at the junction.** If the maximal
solution of `V₁` in `U₁` through `(t₀, x₀)` is defined at `s`, and the maximal solution of `V₂`
in `U₂` through its value there is defined at `s`, then the curve following the first up to `s`
and the second after `s` is continuous at `s`. -/
theorem continuousAt_ite_odeMaximalSolution
    (hVL₁ : ∀ p ∈ U₁, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₁ (r, x)) {x | (r, x) ∈ s})
    (hVL₂ : ∀ p ∈ U₂, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₂ (r, x)) {x | (r, x) ∈ s})
    (hs₁ : s ∈ odeMaximalInterval V₁ U₁ t₀ x₀)
    (hs₂ : s ∈ odeMaximalInterval V₂ U₂ s (odeMaximalSolution V₁ U₁ t₀ x₀ s)) :
    ContinuousAt (fun r ↦ if r ≤ s then odeMaximalSolution V₁ U₁ t₀ x₀ r else
      odeMaximalSolution V₂ U₂ s (odeMaximalSolution V₁ U₁ t₀ x₀ s) r) s := by
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · refine (hasDerivAt_odeMaximalSolution hVL₁ hs₁).continuousAt.continuousWithinAt.congr
      (fun r hr ↦ ite_eq_left hr) (ite_eq_left le_rfl)
  · refine (hasDerivAt_odeMaximalSolution hVL₂ hs₂).continuousAt.continuousWithinAt.congr
      (fun r hr ↦ ?_) (by rw [ite_eq_left le_rfl, odeMaximalSolution_self])
    rcases hr.eq_or_lt with rfl | h
    · rw [ite_eq_left le_rfl, odeMaximalSolution_self]
    · exact ite_eq_right (not_le.2 h)

/-- **Uniqueness of concatenated solutions.** Let `V₁` and `V₂` be Lipschitz in the state, locally
uniformly in time, on `U₁` and `U₂`, and let `a < t₀ < s < b`. Suppose that the maximal solution
`z₁` of `V₁` in `U₁` through `(t₀, x₀)` is defined at `s`, that some solution of `V₂` in `U₂`
passes through `(s, z₁ s)`, and that `V₂` is continuous at `(s, z₁ s)`. Then a curve `z` with
`z t₀ = x₀`, continuous at `s`, solving `z' t = V₁ (t, z t)` in `U₁` on `Ioo a s` and
`z' t = V₂ (t, z t)` in `U₂` on `Ioo s b`, is on `Ioo a b` the concatenation of `z₁` up to `s`
with the maximal solution of `V₂` in `U₂` through `(s, z₁ s)`. -/
theorem eqOn_ite_odeMaximalSolution
    (hVL₁ : ∀ p ∈ U₁, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₁ (r, x)) {x | (r, x) ∈ s})
    (hVL₂ : ∀ p ∈ U₂, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ V₂ (r, x)) {x | (r, x) ∈ s})
    (hs₁ : s ∈ odeMaximalInterval V₁ U₁ t₀ x₀)
    (hs₂ : s ∈ odeMaximalInterval V₂ U₂ s (odeMaximalSolution V₁ U₁ t₀ x₀ s))
    (hV₂ : ContinuousAt V₂ (s, odeMaximalSolution V₁ U₁ t₀ x₀ s))
    (ha : a < t₀) (ht₀ : t₀ < s) (hb : s < b)
    (hz₁ : ∀ t ∈ Ioo a s, HasDerivAt z (V₁ (t, z t)) t ∧ (t, z t) ∈ U₁) (hx : z t₀ = x₀)
    (hzc : ContinuousAt z s)
    (hz₂ : ∀ t ∈ Ioo s b, HasDerivAt z (V₂ (t, z t)) t ∧ (t, z t) ∈ U₂) :
    EqOn z (fun r ↦ if r ≤ s then odeMaximalSolution V₁ U₁ t₀ x₀ r else
      odeMaximalSolution V₂ U₂ s (odeMaximalSolution V₁ U₁ t₀ x₀ s) r) (Ioo a b) := by
  have h₁ : EqOn (odeMaximalSolution V₁ U₁ t₀ x₀) z (Ioo a s) :=
    eqOn_odeMaximalSolution hVL₁ hz₁ ⟨ha, ht₀⟩ hx
  -- Both `z` and the first maximal solution are continuous at `s` and agree before `s`.
  have hzs : z s = odeMaximalSolution V₁ U₁ t₀ x₀ s := by
    refine tendsto_nhds_unique (f := z) (l := 𝓝[<] s) (hzc.tendsto.mono_left nhdsWithin_le_nhds)
      (((hasDerivAt_odeMaximalSolution hVL₁ hs₁).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (ha.trans ht₀)] with r hr using h₁ hr
  rw [← hzs] at hs₂ hV₂ ⊢
  have h₂ := eqOn_odeMaximalSolution_Ico hVL₂ hs₂ hb hz₂ hzc.continuousWithinAt hV₂
  intro t ht
  rcases lt_or_ge s t with h | h
  · simp only [not_le.2 h, ↓reduceIte]
    exact (h₂ ⟨h.le, ht.2⟩).symm
  · simp only [h, ↓reduceIte]
    rcases h.eq_or_lt with rfl | h
    · exact hzs
    · exact (h₁ ⟨ht.1, h⟩).symm

end TauCeti
