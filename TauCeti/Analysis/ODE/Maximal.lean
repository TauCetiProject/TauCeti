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
import TauCeti.Analysis.ODE.UniformTime
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.ContinuousOn.NhdsWithin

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

The construction and its API follow `TauCeti.maximalIntegralCurve`
(`TauCeti/Geometry/Manifold/IntegralCurve/Maximal.lean`), adapted to time-dependent fields on a
set `U ⊆ ℝ × E` of times and states.

## Main definitions

* `TauCeti.odeMaximalInterval V U t₀ x₀`: the maximal interval of existence of a solution in `U`
  through `x₀` at time `t₀`.
* `TauCeti.odeMaximalSolution V U t₀ x₀`: the maximal solution, junk-valued at `x₀` outside the
  maximal interval.

## Main results

* `TauCeti.isOpen_odeMaximalInterval`, `TauCeti.ordConnected_odeMaximalInterval` and
  `TauCeti.self_mem_odeMaximalInterval_iff`: the maximal interval is an open interval, containing
  `t₀` exactly when `(t₀, x₀) ∈ U`.
* `TauCeti.eqOn_odeMaximalSolution`: every solution in `U` through `(t₀, x₀)` on an open interval
  around `t₀` is a restriction of the maximal solution, whose interval contains its own
  (`TauCeti.Ioo_subset_odeMaximalInterval`).
* `TauCeti.hasDerivAt_odeMaximalSolution` and `TauCeti.mem_of_mem_odeMaximalInterval`: the
  maximal solution is a solution in `U` on its interval.
* `TauCeti.neg_odeMaximalInterval` and `TauCeti.odeMaximalSolution_neg`: time reversal maps the
  maximal interval and solution to those of the time-reversed equation in the reflected set.
* `TauCeti.not_mapClusterPt_nhdsLT_odeMaximalSolution` and
  `TauCeti.eventually_notMem_nhdsLT_odeMaximalSolution`: at a finite right endpoint the maximal
  solution accumulates at no state over `U`, and its graph leaves every compact subset of `U`;
  `TauCeti.not_mapClusterPt_nhdsGT_odeMaximalSolution` and
  `TauCeti.eventually_notMem_nhdsGT_odeMaximalSolution` at a finite left endpoint.
* `TauCeti.mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ico` and
  `TauCeti.mem_odeMaximalInterval_of_isCompact_of_mapsTo_Ioc`: compact containment of the graph
  on `[t₀, b)`, respectively `(a, t₀]`, forces existence at the finite time `b`, respectively
  `a`.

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
    ∀ s ∈ Ioo (-b) (-a), HasDerivAt (fun u ↦ z (-u)) (-V (-s, z (-s))) s ∧ (-s, z (-s)) ∈ U := by
  intro s hs
  have h := hz (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd := h.1.scomp s (hasDerivAt_neg s)
  rw [neg_one_smul] at hd
  exact ⟨hd, h.2⟩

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
  exact ⟨_, a, b, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, dite_eq_left h⟩

/-- At the initial time, the maximal solution takes its prescribed initial value. -/
@[simp]
theorem odeMaximalSolution_self : odeMaximalSolution V U t₀ x₀ t₀ = x₀ := by
  by_cases h : t₀ ∈ odeMaximalInterval V U t₀ x₀
  · obtain ⟨z, _, _, _, hx, _, _, heq⟩ := exists_odeMaximalSolution_eq h
    rw [heq, hx]
  · exact odeMaximalSolution_of_notMem h

/-- On the maximal interval of existence, the graph of the maximal solution lies in `U`. -/
theorem mem_of_mem_odeMaximalInterval (h : t ∈ odeMaximalInterval V U t₀ x₀) :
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
      exact mem_of_mem_odeMaximalInterval (hsub ⟨ht.1, htb⟩)
    · refine hεU t ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.2.trans_le (min_le_right c (b + ε))]
  have hδ₀ : δ t₀ = x₀ := by rw [hδeq h₀, odeMaximalSolution_self]
  obtain ⟨s, hbs, hsc⟩ := exists_between (lt_min hbc (by linarith) : b < c')
  exact ⟨s, hbs, Ioo_subset_odeMaximalInterval hδU ⟨h₀.1, h₀.2.trans (hbs.trans hsc)⟩ hδ₀
    ⟨h₀.1.trans (h₀.2.trans hbs), hsc⟩⟩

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

omit [NormedSpace ℝ E] in
/-- The time-reversed field inherits the Lipschitz bound in the state on the reflected set. -/
private theorem exists_lipschitzOnWith_neg :
    ∀ p ∈ {p : ℝ × E | (-p.1, p.2) ∈ U}, ∃ (K : ℝ≥0) (s : Set (ℝ × E)), s ∈ 𝓝 p ∧
      ∀ r, LipschitzOnWith K (fun x ↦ -V (-r, x)) {x | (r, x) ∈ s} := by
  intro p hp
  obtain ⟨K, s, hs, hK⟩ := hVL _ hp
  exact ⟨K, (fun q : ℝ × E ↦ (-q.1, q.2)) ⁻¹' s,
    (by fun_prop : Continuous fun q : ℝ × E ↦ (-q.1, q.2)).continuousAt.preimage_mem_nhds hs,
    fun r ↦ (hK (-r)).neg⟩

/-- **Time reversal of the maximal solution.** If `V` is Lipschitz in the state, locally uniformly
in time, on `U`, then `t ↦ TauCeti.odeMaximalSolution V U t₀ x₀ (-t)` is the maximal solution of
`z' t = -V (-t, z t)` in the reflected set `{(t, x) | (-t, x) ∈ U}` through `x₀` at time `-t₀`. -/
theorem odeMaximalSolution_neg (t : ℝ) :
    odeMaximalSolution V U t₀ x₀ (-t) =
      odeMaximalSolution (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ t := by
  by_cases h : -t ∈ odeMaximalInterval V U t₀ x₀
  · obtain ⟨z, a, b, hz, hx, h₀, ht, heq⟩ := exists_odeMaximalSolution_eq h
    rw [heq]
    exact (eqOn_odeMaximalSolution (exists_lipschitzOnWith_neg hVL) (z := fun u ↦ z (-u))
      (hasDerivAt_neg_and_mem hz) ⟨neg_lt_neg h₀.2, neg_lt_neg h₀.1⟩ (by simpa using hx)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm
  · have h' : t ∉ odeMaximalInterval (fun p ↦ -V (-p.1, p.2)) {p | (-p.1, p.2) ∈ U} (-t₀) x₀ := by
      rwa [← neg_odeMaximalInterval, Set.mem_neg]
    rw [odeMaximalSolution_of_notMem h, odeMaximalSolution_of_notMem h']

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
  have hσ : Continuous fun p : ℝ × E ↦ (-p.1, p.2) := by fun_prop
  rw [← isLUB_neg', neg_odeMaximalInterval] at ha
  refine not_mapClusterPt_nhdsLT_odeMaximalSolution (V := fun p ↦ -V (-p.1, p.2))
    (U := {p | (-p.1, p.2) ∈ U}) (exists_lipschitzOnWith_neg hVL)
    (hU.preimage hσ) (hVc.comp hσ.continuousOn fun _ hp ↦ hp).neg ha (y := y)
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
    (U := {p | (-p.1, p.2) ∈ U}) (exists_lipschitzOnWith_neg hVL)
    (hU.preimage hσ) (hVc.comp hσ.continuousOn fun _ hp ↦ hp).neg (by simpa using h₀)
    (neg_le_neg ha) (hC.image hσ) ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    simpa using hCU hp
  · rintro t ⟨ht, ht'⟩
    rw [← neg_odeMaximalInterval, Set.mem_neg] at ht
    refine ⟨(-t, odeMaximalSolution V U t₀ x₀ (-t)),
      hmaps ⟨ht, by linarith [ht'.2], by linarith [ht'.1]⟩, ?_⟩
    simp [odeMaximalSolution_neg hVL]

end TauCeti
