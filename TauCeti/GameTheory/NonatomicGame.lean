/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonatomic congestion games

Each commodity splits its demand among routes. A route can use any finite set of resources.
At a Wardrop equilibrium, each commodity sends flow only along routes of least latency.
The resulting variational inequality compares the equilibrium with any feasible flow while
keeping resource prices fixed at their equilibrium values.

There are finitely many commodities and each has finitely many routes, possibly none.
The resources used by these routes form the finite set `NonatomicGame.resources`.
The variational inequality, equilibrium existence and uniqueness of resource and route
latencies therefore apply even when the resource type is infinite.
The sums defining total latency and Beckmann's potential use a finite resource type.

## Main results

* `NonatomicGame.totalLatency_eq_sum_mul_routeLatency` equates the resource and route accounts
  of total latency. `NonatomicGame.IsWardrop.sum_latency_mul_sub_nonneg_of_subset` gives the
  variational inequality over any finite set containing the resources of every route, without
  regularity assumptions. `NonatomicGame.IsWardrop.sum_latency_mul_sub_nonneg` sums over
  all resources when the resource type is finite.
* `NonatomicGame.hasDerivWithinAt_beckmann_of_load` computes the derivative of Beckmann's
  potential from load derivatives. Linearity of the loads makes this apply to route transfers.
* `NonatomicGame.isWardrop_of_isLocalMinOn` and `NonatomicGame.isWardrop_of_isMinOn` show
  that feasible local and global minimizers of Beckmann's potential are equilibria for
  continuous latencies. Under the same continuity assumption, `NonatomicGame.exists_isWardrop`
  gives an equilibrium whenever there is a feasible flow.
* `NonatomicGame.exists_isFeasible_iff` says when there is a feasible flow: no demand is negative
  and every commodity with positive demand has a route. By `NonatomicGame.exists_isWardrop_iff`,
  for continuous latencies this is also exactly when there is an equilibrium.
* `NonatomicGame.isMinOn_of_isWardrop` and `NonatomicGame.latency_load_eq_of_isWardrop`:
  for nondecreasing latencies, even with jumps, equilibria minimize the potential and
  agree on resource, route and total latencies. Strict increase also gives equal loads.
* `NonatomicGame.totalLatency_le_of_affine` bounds the total latency of a Wardrop equilibrium
  by `4/3` times that of any feasible flow for affine latencies with nonnegative coefficients.
  `NonatomicGame.totalLatency_le_of_affine_on_loads` only requires this formula at the two
  loads of each resource appearing on a route.

Regularity is needed only for resources appearing on some route and only between zero
and aggregate demand.

## References

* J. G. Wardrop, *Some theoretical aspects of road traffic research* (1952), first principle.
* M. Beckmann, C. B. McGuire and C. B. Winsten, *Studies in the Economics of Transportation*
  (1956), for the potential formulation.
* T. Roughgarden, *Selfish Routing* (2002), Propositions 2.2.2, 2.2.4 and 2.5.1 and
  Corollary 2.5.3. We use the least-latency condition directly, which can differ from the
  small-shift condition for discontinuous latencies.
* T. Roughgarden, *CS364A: Algorithmic Game Theory* (2013), Lecture 11, §§4–5 and Lecture 13, §2.
* T. Roughgarden and É. Tardos, *How Bad Is Selfish Routing?* (2002), for the affine bound.
  See also Roughgarden, *Selfish Routing*, Theorem 3.2.6.
-/

public section

noncomputable section

namespace TauCeti

/-- A nonatomic congestion game with commodities `K`, resources `E` and routes `P k`. -/
@[ext]
structure NonatomicGame (K E : Type*) (P : K → Type*) where
  /-- Resources traversed by each route. -/
  uses : ∀ k, P k → Finset E
  /-- Amount to be routed for each commodity. -/
  demand : K → ℝ
  /-- Cost per unit of flow as a function of resource and load. -/
  latency : E → ℝ → ℝ

namespace NonatomicGame

open Finset
open Set (Ici)
open MeasureTheory

variable {K E : Type*} {P : K → Type*} [∀ k, Fintype (P k)]
  (G : NonatomicGame K E P) (f g : ∀ k, P k → ℝ)

/-- A feasible flow allocates each demand among its routes in nonnegative amounts. -/
structure IsFeasible : Prop where
  /-- Every route carries a nonnegative amount. -/
  nonneg : ∀ k p, 0 ≤ f k p
  /-- The route flows sum to the demand. -/
  sum_eq : ∀ k, ∑ p, f k p = G.demand k

/-- Feasibility is nonnegativity together with the demand equations. -/
theorem isFeasible_iff :
    G.IsFeasible f ↔ (∀ k p, 0 ≤ f k p) ∧ ∀ k, ∑ p, f k p = G.demand k :=
  ⟨fun h ↦ ⟨h.nonneg, h.sum_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {G f} in
/-- Every demand met by a feasible flow is nonnegative. -/
theorem IsFeasible.demand_nonneg (hf : G.IsFeasible f) (k : K) : 0 ≤ G.demand k := by
  rw [← hf.sum_eq k]
  exact sum_nonneg fun p _ ↦ hf.nonneg k p

variable {G f} in
/-- A single route carries at most its commodity's demand. -/
theorem IsFeasible.apply_le_demand (hf : G.IsFeasible f) (k : K) (p : P k) :
    f k p ≤ G.demand k := by
  rw [← hf.sum_eq k]
  exact single_le_sum (fun q _ ↦ hf.nonneg k q) (mem_univ p)

variable {G f} in
/-- In a feasible flow, a commodity sends no flow exactly when it has no demand. -/
theorem IsFeasible.apply_eq_zero_iff (hf : G.IsFeasible f) {k : K} :
    f k = 0 ↔ G.demand k = 0 := by
  rw [← hf.sum_eq k, Fintype.sum_eq_zero_iff_of_nonneg (hf.nonneg k)]

/-- The demands can be met exactly when none of them is negative and every commodity with positive
demand has a route. -/
theorem exists_isFeasible_iff :
    (∃ f, G.IsFeasible f) ↔
      (∀ k, 0 ≤ G.demand k) ∧ ∀ k, 0 < G.demand k → Nonempty (P k) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨hf.demand_nonneg, fun k hk ↦ ?_⟩, fun ⟨h0, hne⟩ ↦ ?_⟩
  · by_contra h
    rw [not_nonempty_iff] at h
    exact hk.ne' (hf.apply_eq_zero_iff.1 (Subsingleton.elim _ _))
  · -- Each commodity splits its demand equally among its routes.
    refine ⟨fun k _ ↦ G.demand k / Fintype.card (P k),
      fun k _ ↦ div_nonneg (h0 k) (Nat.cast_nonneg _), fun k ↦ ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine mul_div_cancel_of_imp' fun hcard ↦ ?_
    by_contra hk
    have := hne k ((h0 k).lt_of_ne' hk)
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hcard)

/-- The feasible set is compact, including when some demands cannot be met. -/
theorem isCompact_setOf_isFeasible : IsCompact {f | G.IsFeasible f} := by
  apply (isCompact_Icc (a := (0 : ∀ k, P k → ℝ)) (b := fun k _ ↦ G.demand k)).of_isClosed_subset
  · simp only [isFeasible_iff, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun k ↦ isClosed_iInter fun p ↦ ?_)
      (isClosed_iInter fun k ↦ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
  exact fun _ hf ↦ ⟨hf.nonneg, hf.apply_le_demand⟩

variable {G f} in
/-- Transferring any amount from zero to `f k p` from route `p` to route `q` of the same
commodity preserves feasibility. -/
theorem IsFeasible.add_smul_single_sub_single [DecidableEq K] (hf : G.IsFeasible f)
    {k : K} [DecidableEq (P k)] {p : P k} (q : P k) {t : ℝ} (ht : t ∈ Set.Icc 0 (f k p)) :
    G.IsFeasible (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) := by
  refine ⟨fun i r ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i = k
    · subst i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        Pi.sub_apply, Pi.single_apply]
      have := hf.nonneg k r
      split_ifs <;> grind
    · simpa [Pi.single_eq_of_ne hi] using hf.nonneg i r
  · by_cases hi : i = k
    · subst i
      simp [sum_add_distrib, ← mul_sum, sum_sub_distrib, hf.sum_eq]
    · simp [Pi.single_eq_of_ne hi, hf.sum_eq]

variable [Fintype K] [DecidableEq E]

/-- Total flow on routes using resource `e`. -/
def load (e : E) : ℝ :=
  ∑ k, ∑ p with e ∈ G.uses k p, f k p

/-- Compute a load by summing over routes containing the resource. -/
theorem load_def (e : E) : G.load f e = ∑ k, ∑ p with e ∈ G.uses k p, f k p := (rfl)

/-- Zero flow gives zero load on every resource. -/
@[simp]
theorem load_zero (e : E) : G.load 0 e = 0 := by
  simp [load_def]

/-- Adding flows adds their loads on each resource. -/
@[simp]
theorem load_add (e : E) : G.load (f + g) e = G.load f e + G.load g e := by
  simp [load_def, sum_add_distrib]

/-- Negating a flow negates its load on each resource. -/
@[simp]
theorem load_neg (e : E) : G.load (-f) e = -G.load f e := by
  simp [load_def, sum_neg_distrib]

/-- The load of a difference of flows is the difference of their loads. -/
@[simp]
theorem load_sub (e : E) : G.load (f - g) e = G.load f e - G.load g e := by
  simp [sub_eq_add_neg]

/-- Scaling a flow scales its load on each resource by the same factor. -/
@[simp]
theorem load_smul (c : ℝ) (e : E) : G.load (c • f) e = c * G.load f e := by
  simp [load_def, mul_sum]

/-- A flow on a single route loads exactly the resources of that route, each by its amount. -/
@[simp]
theorem load_single [DecidableEq K] (k : K) [DecidableEq (P k)] (p : P k) (c : ℝ) (e : E) :
    G.load (Pi.single k (Pi.single p c)) e = if e ∈ G.uses k p then c else 0 := by
  rw [load_def, sum_eq_single_of_mem k (mem_univ k) fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi]]
  simp [Pi.single_apply]

/-- Moving the amount `t` from the route `p` to the route `q` raises the load by `t` on the
resources that only `q` uses and lowers it by `t` on those that only `p` uses. All other loads, in
particular those of the resources common to `p` and `q`, stay the same. -/
theorem load_add_smul_single_sub_single [DecidableEq K] {k : K} [DecidableEq (P k)] (p q : P k)
    (t : ℝ) (e : E) :
    G.load (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) e =
      G.load f e + t * ((if e ∈ G.uses k q then 1 else 0) - if e ∈ G.uses k p then 1 else 0) := by
  simp [Pi.single_sub]

variable {G} in
/-- Moving a nonnegative amount of flow to the route `q` does not lower the load of any resource
of `q`. -/
theorem load_le_load_add_smul_single_sub_single [DecidableEq K] {k : K} [DecidableEq (P k)]
    (p : P k) {q : P k} {t : ℝ} (ht : 0 ≤ t) {e : E} (he : e ∈ G.uses k q) :
    G.load f e ≤
      G.load (f + t • (Pi.single k (Pi.single q 1 - Pi.single p 1) : ∀ i, P i → ℝ)) e := by
  rw [load_add_smul_single_sub_single, ite_eq_left he]
  split_ifs <;> linarith

/-- Resource loads vary continuously with the flow. -/
@[fun_prop]
theorem continuous_load (e : E) : Continuous (fun f ↦ G.load f e) := by
  simp only [load_def]
  fun_prop

/-- A resource's load has derivative equal to the load of the velocity field.
Only the routes using this resource need derivatives. -/
theorem hasDerivWithinAt_load (e : E)
    {F : ℝ → ∀ k, P k → ℝ} {v : ∀ k, P k → ℝ} {s : Set ℝ} {t : ℝ}
    (hv : ∀ k p, e ∈ G.uses k p → HasDerivWithinAt (fun u ↦ F u k p) (v k p) s t) :
    HasDerivWithinAt (fun u ↦ G.load (F u) e) (G.load v e) s t := by
  simp only [load_def]
  exact HasDerivWithinAt.fun_sum fun k _ ↦ HasDerivWithinAt.fun_sum fun p hp ↦
    hv k p (mem_filter.mp hp).2

/-- The sum of the latencies of the resources on a route. -/
def routeLatency (k : K) (p : P k) : ℝ :=
  ∑ e ∈ G.uses k p, G.latency e (G.load f e)

/-- Expand a route latency as a sum over its resources. -/
theorem routeLatency_def (k : K) (p : P k) :
    G.routeLatency f k p = ∑ e ∈ G.uses k p, G.latency e (G.load f e) := (rfl)

/-- A Wardrop equilibrium routes each commodity along routes of least latency. -/
structure IsWardrop : Prop extends G.IsFeasible f where
  /-- A used route costs no more than any alternative for the same commodity. -/
  routeLatency_le : ∀ k (p q : P k), 0 < f k p → G.routeLatency f k p ≤ G.routeLatency f k q

/-- The Wardrop condition combines feasibility with optimality on each used route. -/
theorem isWardrop_iff :
    G.IsWardrop f ↔ G.IsFeasible f ∧
      ∀ k (p q : P k), 0 < f k p → G.routeLatency f k p ≤ G.routeLatency f k q :=
  ⟨fun h ↦ ⟨h.toIsFeasible, h.routeLatency_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

variable {G f g}

/-- Feasible loads lie between zero and the aggregate demand. -/
theorem IsFeasible.load_mem_Icc (hf : G.IsFeasible f) (e : E) :
    G.load f e ∈ Set.Icc 0 (∑ k, G.demand k) := by
  simp only [load_def]
  refine ⟨sum_nonneg fun k _ ↦ sum_nonneg fun p _ ↦ hf.nonneg k p, sum_le_sum fun k _ ↦ ?_⟩
  rw [← hf.sum_eq k]
  exact sum_le_univ_sum_of_nonneg (hf.nonneg k)

/-- Every used route attains the minimum latency for its commodity. -/
theorem IsWardrop.routeLatency_eq_ciInf (hf : G.IsWardrop f) {k : K} {p : P k} (hp : 0 < f k p) :
    G.routeLatency f k p = ⨅ q, G.routeLatency f k q := by
  let : Nonempty (P k) := ⟨p⟩
  exact le_antisymm (le_ciInf fun q ↦ hf.routeLatency_le k p q hp) (Finite.ciInf_le _ p)

section Costs

variable [Fintype E]

/-- Total latency, accounting for each unit of flow on every resource it uses. -/
def totalLatency (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) : ℝ :=
  ∑ e, G.load f e * G.latency e (G.load f e)

/-- Expand total latency as a sum over resources. -/
theorem totalLatency_def (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) :
    G.totalLatency f = ∑ e, G.load f e * G.latency e (G.load f e) := (rfl)

/-- Zero flow incurs no total latency. -/
@[simp]
theorem totalLatency_zero (G : NonatomicGame K E P) : G.totalLatency 0 = 0 := by
  simp [totalLatency_def]

/-- The cost of a flow at fixed resource prices can be summed by route. -/
theorem sum_load_mul (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) (w : E → ℝ) :
    ∑ e, G.load f e * w e = ∑ k, ∑ p, f k p * ∑ e ∈ G.uses k p, w e := by
  simp only [load_def, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ ↦ sum_comm' fun e p ↦ by simp

/-- Total latency is also the sum of route latencies weighted by their flows. -/
theorem totalLatency_eq_sum_mul_routeLatency (G : NonatomicGame K E P) (f : ∀ k, P k → ℝ) :
    G.totalLatency f = ∑ k, ∑ p, f k p * G.routeLatency f k p := by
  simp only [totalLatency_def, routeLatency_def]
  exact G.sum_load_mul f fun e ↦ G.latency e (G.load f e)

/-- At equilibrium each commodity pays its demand times its least route latency.
Zero demand contributes zero, even when the commodity has no routes. -/
theorem IsWardrop.totalLatency_eq_sum_demand_mul_ciInf (hf : G.IsWardrop f) :
    G.totalLatency f = ∑ k, G.demand k * ⨅ p, G.routeLatency f k p := by
  rw [totalLatency_eq_sum_mul_routeLatency]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← hf.sum_eq k, sum_mul]
  refine sum_congr rfl fun p _ ↦ ?_
  rcases (hf.nonneg k p).eq_or_lt with h | h
  · simp [← h]
  · rw [hf.routeLatency_eq_ciInf h]

/-- Only commodities of positive demand contribute to equilibrium total latency. -/
theorem IsWardrop.totalLatency_eq_sum_filter_demand_mul_ciInf (hf : G.IsWardrop f) :
    G.totalLatency f = ∑ k with 0 < G.demand k, G.demand k * ⨅ p, G.routeLatency f k p := by
  rw [hf.totalLatency_eq_sum_demand_mul_ciInf]
  exact (sum_filter_of_ne fun k _ h ↦
    lt_of_le_of_ne (hf.demand_nonneg k) (left_ne_zero_of_mul h).symm).symm

/-- A Wardrop flow minimizes the cost at its own fixed resource prices. -/
theorem IsWardrop.totalLatency_le_sum_load_mul (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.totalLatency f ≤ ∑ e, G.load g e * G.latency e (G.load f e) := by
  rw [hf.totalLatency_eq_sum_demand_mul_ciInf, sum_load_mul]
  simp only [routeLatency_def]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← hg.sum_eq k, sum_mul]
  exact sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left (Finite.ciInf_le _ p) (hg.nonneg k p)

end Costs

/-! ## Reduction to finitely many resources

Only finitely many resources appear on routes. This lets us use finite sums even for
existence and uniqueness statements that do not require the ambient type to be finite.
-/

variable (G)

/-- The resources appearing on at least one route. -/
def resources : Finset E :=
  univ.biUnion fun k ↦ univ.biUnion (G.uses k)

/-- The resources of the game form the union of the resource sets of its routes. -/
theorem resources_def : G.resources = univ.biUnion fun k ↦ univ.biUnion (G.uses k) := (rfl)

/-- A resource belongs to the game exactly when some route uses it. -/
@[simp]
theorem mem_resources {e : E} : e ∈ G.resources ↔ ∃ k p, e ∈ G.uses k p := by
  simp [resources_def]

/-- A set covers the game's resources exactly when it covers every route. -/
@[simp]
theorem resources_subset_iff {s : Finset E} :
    G.resources ⊆ s ↔ ∀ k p, G.uses k p ⊆ s := by
  simp [resources_def, biUnion_subset_iff_forall_subset]

/-- Every resource used by a route belongs to the game's resource set. -/
theorem uses_subset_resources (k : K) (p : P k) : G.uses k p ⊆ G.resources :=
  G.resources_subset_iff.mp (Subset.refl _) k p

/-- Loads vanish outside the union of all routes. -/
@[simp]
theorem load_eq_zero_of_notMem_resources (f : ∀ k, P k → ℝ) {e : E} (he : e ∉ G.resources) :
    G.load f e = 0 := by
  simp_all [load_def]

@[simps -fullyApplied]
private def restrict (s : Finset E) : NonatomicGame K s P where
  uses k p := (G.uses k p).subtype (· ∈ s)
  demand := G.demand
  latency e := G.latency e

private theorem load_restrict (s : Finset E) (f : ∀ k, P k → ℝ) (e : s) :
    (G.restrict s).load f e = G.load f e := by
  simp [load_def, restrict_uses]

omit [Fintype K] in
private theorem isFeasible_restrict_iff (s : Finset E) :
    (G.restrict s).IsFeasible f ↔ G.IsFeasible f := by
  simp only [isFeasible_iff, restrict_demand]

private theorem isWardrop_restrict_iff {s : Finset E} (hs : G.resources ⊆ s) :
    (G.restrict s).IsWardrop f ↔ G.IsWardrop f := by
  have hr (k : K) (p : P k) : (G.restrict s).routeLatency f k p = G.routeLatency f k p := by
    simp only [routeLatency_def, restrict_uses, restrict_latency, load_restrict]
    exact sum_subtype_of_mem (fun e ↦ G.latency e (G.load f e)) fun e he ↦
      hs (G.uses_subset_resources k p he)
  simp only [isWardrop_iff, isFeasible_restrict_iff, hr]

variable {G} in
/-- Wardrop's variational inequality holds over any finite set containing every resource
used by a route. It requires no regularity of the latencies. -/
theorem IsWardrop.sum_latency_mul_sub_nonneg_of_subset (hf : G.IsWardrop f)
    (hg : G.IsFeasible g) {s : Finset E} (hs : G.resources ⊆ s) :
    0 ≤ ∑ e ∈ s, G.latency e (G.load f e) * (G.load g e - G.load f e) := by
  rw [← sum_coe_sort s]
  simp only [mul_comm (G.latency _ _), sub_mul, sum_sub_distrib, sub_nonneg]
  simpa only [totalLatency_def, restrict_latency, load_restrict] using
    ((G.isWardrop_restrict_iff hs).mpr hf).totalLatency_le_sum_load_mul
      ((G.isFeasible_restrict_iff s).mpr hg)

variable {G} in
/-- Wardrop's variational inequality summed over all resources of a finite resource type. -/
theorem IsWardrop.sum_latency_mul_sub_nonneg [Fintype E] (hf : G.IsWardrop f)
    (hg : G.IsFeasible g) :
    0 ≤ ∑ e, G.latency e (G.load f e) * (G.load g e - G.load f e) :=
  hf.sum_latency_mul_sub_nonneg_of_subset hg (subset_univ _)

/-! ## Price of anarchy -/

/-- A Wardrop equilibrium `f` costs at most `4/3` times as much as a feasible flow `g` if,
for each resource appearing on a route, an affine function with nonnegative coefficients
agrees with its latency at both the load of `f` and the load of `g`. -/
theorem totalLatency_le_of_affine_on_loads [Fintype E] (α β : E → ℝ)
    (hα : ∀ e ∈ G.resources, 0 ≤ α e) (hβ : ∀ e ∈ G.resources, 0 ≤ β e)
    (hG : ∀ e ∈ G.resources, ∀ x ∈ ({G.load f e, G.load g e} : Set ℝ),
      G.latency e x = α e * x + β e)
    (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.totalLatency f ≤ 4 / 3 * G.totalLatency g := by
  have h : G.totalLatency f ≤ G.totalLatency g + G.totalLatency f / 4 := by
    refine (hf.totalLatency_le_sum_load_mul hg).trans ?_
    simp only [totalLatency_def, Finset.sum_div, ← sum_add_distrib]
    refine sum_le_sum fun e _ ↦ ?_
    by_cases he : e ∈ G.resources
    case neg => simp [G.load_eq_zero_of_notMem_resources _ he]
    rw [hG e he (G.load f e) (by simp), hG e he (G.load g e) (by simp)]
    linarith only [mul_le_mul_of_nonneg_left
      (two_mul_le_add_sq (G.load f e / 2) (G.load g e)) (hα e he),
      mul_nonneg (hf.load_mem_Icc e).1 (hβ e he)]
  linarith only [h]

/-- The Roughgarden–Tardos bound. For affine latencies with nonnegative coefficients, the
total latency of a Wardrop equilibrium is at most `4/3` times that of any feasible flow. -/
theorem totalLatency_le_of_affine {K E : Type*} {P : K → Type*} [Fintype K]
    [∀ k, Fintype (P k)] [Fintype E] [DecidableEq E] (G : NonatomicGame K E P)
    (α β : E → ℝ) (hα : ∀ e, 0 ≤ α e) (hβ : ∀ e, 0 ≤ β e)
    (hG : ∀ e x, G.latency e x = α e * x + β e) {f g : ∀ k, P k → ℝ}
    (hf : G.IsWardrop f) (hg : G.IsFeasible g) :
    G.totalLatency f ≤ 4 / 3 * G.totalLatency g :=
  G.totalLatency_le_of_affine_on_loads α β (fun e _ ↦ hα e) (fun e _ ↦ hβ e)
    (fun e _ x _ ↦ hG e x) hf hg

/-! ## Uniqueness -/

/-- Nondecreasing latencies agree at any two Wardrop equilibria, even at jumps. -/
theorem latency_load_eq_of_isWardrop
    (hG : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) (hg : G.IsWardrop g) (e : E) :
    G.latency e (G.load f e) = G.latency e (G.load g e) := by
  by_cases he : e ∈ G.resources
  case neg =>
    rw [G.load_eq_zero_of_notMem_resources f he, G.load_eq_zero_of_notMem_resources g he]
  let d (i : E) := (G.latency i (G.load g i) - G.latency i (G.load f i)) *
    (G.load g i - G.load f i)
  have hd (i : E) (hi : i ∈ G.resources) : 0 ≤ d i := by
    simpa only [d, id_eq] using (monovaryOn_id_iff.mpr (hG i hi)).sub_mul_sub_nonneg
      (hf.load_mem_Icc i) (hg.load_mem_Icc i)
  have hsum : ∑ i ∈ G.resources, d i ≤ 0 := by
    have h := add_nonneg
      (hf.sum_latency_mul_sub_nonneg_of_subset hg.toIsFeasible (Subset.refl _))
      (hg.sum_latency_mul_sub_nonneg_of_subset hf.toIsFeasible (Subset.refl _))
    rw [← sum_add_distrib] at h
    refine neg_nonneg.mp (h.trans_eq ?_)
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by dsimp [d]; ring
  have hzero := le_antisymm ((single_le_sum hd he).trans hsum) (hd e he)
  simp only [d, mul_eq_zero, sub_eq_zero] at hzero
  rcases hzero with h | h
  · exact h.symm
  · rw [h]

/-- For nondecreasing resource latencies, each route costs the same at every equilibrium. -/
theorem routeLatency_eq_of_isWardrop
    (hG : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) (hg : G.IsWardrop g) :
    G.routeLatency f = G.routeLatency g := by
  funext k p
  rw [routeLatency_def, routeLatency_def]
  exact sum_congr rfl fun e _ ↦ G.latency_load_eq_of_isWardrop hG hf hg e

/-- Total latency is independent of the equilibrium for nondecreasing latencies. -/
theorem totalLatency_eq_of_isWardrop [Fintype E]
    (hG : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) (hg : G.IsWardrop g) :
    G.totalLatency f = G.totalLatency g := by
  rw [hf.totalLatency_eq_sum_demand_mul_ciInf, hg.totalLatency_eq_sum_demand_mul_ciInf,
    G.routeLatency_eq_of_isWardrop hG hf hg]

/-- Strictly increasing latencies determine the equilibrium loads uniquely. -/
theorem load_eq_of_isWardrop
    (hG : ∀ e ∈ G.resources, StrictMonoOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) (hg : G.IsWardrop g) : G.load f = G.load g := by
  funext e
  by_cases he : e ∈ G.resources
  · exact (hG e he).injOn (hf.load_mem_Icc e) (hg.load_mem_Icc e)
      (G.latency_load_eq_of_isWardrop (fun i hi ↦ (hG i hi).monotoneOn) hf hg e)
  · rw [G.load_eq_zero_of_notMem_resources f he, G.load_eq_zero_of_notMem_resources g he]

/-! ## Beckmann's potential -/

section Beckmann

variable [Fintype E]

/-- Beckmann's potential sums the primitives of the resource latencies at the current loads. -/
def beckmann (f : ∀ k, P k → ℝ) : ℝ :=
  ∑ e, ∫ x in (0 : ℝ)..G.load f e, G.latency e x

/-- Expand Beckmann's potential as a sum of interval integrals. -/
theorem beckmann_def (f : ∀ k, P k → ℝ) :
    G.beckmann f = ∑ e, ∫ x in (0 : ℝ)..G.load f e, G.latency e x := (rfl)

/-- Beckmann's potential vanishes at zero flow. -/
@[simp]
theorem beckmann_zero : G.beckmann 0 = 0 := by
  simp [beckmann_def]

/-- For nondecreasing latencies every Wardrop equilibrium minimizes Beckmann's potential.
Jump discontinuities are allowed. -/
theorem isMinOn_of_isWardrop
    (hG : ∀ e ∈ G.resources, MonotoneOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsWardrop f) : IsMinOn G.beckmann {g | G.IsFeasible g} f := by
  refine isMinOn_iff.mpr fun g (hg : G.IsFeasible g) ↦ ?_
  rw [← sub_nonneg, beckmann_def, beckmann_def, ← sum_sub_distrib]
  refine (hf.sum_latency_mul_sub_nonneg hg).trans (sum_le_sum fun e _ ↦ ?_)
  by_cases he : e ∈ G.resources
  case neg =>
    simp [G.load_eq_zero_of_notMem_resources f he, G.load_eq_zero_of_notMem_resources g he]
  have hx := hf.load_mem_Icc e
  have hy := hg.load_mem_Icc e
  have hzero := Set.left_mem_Icc.mpr (hx.1.trans hx.2)
  have hmono {a b : ℝ} (ha : a ∈ Set.Icc 0 (∑ k, G.demand k))
      (hb : b ∈ Set.Icc 0 (∑ k, G.demand k)) :=
    (hG e he).mono (Set.uIcc_subset_Icc ha hb)
  rw [intervalIntegral.integral_interval_sub_left (hmono hzero hy).intervalIntegrable
    (hmono hzero hx).intervalIntegrable]
  exact (hmono hx hy).mul_sub_le_intervalIntegral

/-- Suppose the loads on resources used by routes stay between zero and aggregate demand
and the corresponding latencies are continuous there. If the loads have derivatives given by
`G.load v`, the derivative of Beckmann's potential pairs `v` with the current route latencies.
Individual route flows need not be differentiable. -/
theorem hasDerivWithinAt_beckmann_of_load
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    {F : ℝ → ∀ k, P k → ℝ} {v : ∀ k, P k → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ∀ e ∈ G.resources, Set.MapsTo (fun u ↦ G.load (F u) e) s (Set.Icc 0 (∑ k, G.demand k)))
    (hv : ∀ e ∈ G.resources, HasDerivWithinAt (fun u ↦ G.load (F u) e) (G.load v e) s t) :
    HasDerivWithinAt (fun u ↦ G.beckmann (F u))
      (∑ k, ∑ p, v k p * G.routeLatency (F t) k p) s t := by
  -- The load bound extends to limit points of the time set by continuity.
  by_cases ht : t ∈ closure s
  case neg => exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr (.of_notMem_closure ht)
  simp only [routeLatency_def, beckmann_def]
  rw [← G.sum_load_mul v (fun e ↦ G.latency e (G.load (F t) e))]
  refine HasDerivWithinAt.fun_sum fun e _ ↦ ?_
  by_cases he : e ∈ G.resources
  case neg =>
    simp only [G.load_eq_zero_of_notMem_resources _ he, intervalIntegral.integral_same, zero_mul]
    exact hasDerivWithinAt_const _ _ _
  have hd := hv e he
  have hx := hd.continuousWithinAt.mem_closure ht (hF e he)
  rw [closure_Icc] at hx
  simpa only [Function.comp_def, smul_eq_mul] using
    ((hG e he).hasDerivWithinAt_integral
      (Set.left_mem_Icc.mpr (hx.1.trans hx.2)) hx).scomp t hd (hF e he)

/-- The derivative of Beckmann's potential is the sum of route velocities weighted by
current route latency. Only routes using a resource need a derivative. For each resource on
such a route, it suffices that the load stay between zero and aggregate demand and the latency
be continuous on this interval. -/
theorem hasDerivWithinAt_beckmann
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    {F : ℝ → ∀ k, P k → ℝ} {v : ∀ k, P k → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ∀ e ∈ G.resources, Set.MapsTo (fun u ↦ G.load (F u) e) s (Set.Icc 0 (∑ k, G.demand k)))
    (hv : ∀ k p, (G.uses k p).Nonempty → HasDerivWithinAt (fun u ↦ F u k p) (v k p) s t) :
    HasDerivWithinAt (fun u ↦ G.beckmann (F u))
      (∑ k, ∑ p, v k p * G.routeLatency (F t) k p) s t :=
  G.hasDerivWithinAt_beckmann_of_load hG hF fun e _ ↦
    G.hasDerivWithinAt_load e fun k p he ↦ hv k p ⟨e, he⟩

/-- A feasible local minimizer of Beckmann's potential is a Wardrop equilibrium when latencies
are continuous between zero and aggregate demand. -/
theorem isWardrop_of_isLocalMinOn
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsFeasible f) (hmin : IsLocalMinOn G.beckmann {g | G.IsFeasible g} f) :
    G.IsWardrop f := by
  classical
  refine ⟨hf, fun k p q hp ↦ ?_⟩
  -- Transfer t units within commodity k from p to q.
  let v : ∀ i, P i → ℝ := Pi.single k (Pi.single q 1 - Pi.single p 1)
  let F := fun t : ℝ ↦ f + t • v
  have hF (t : ℝ) (ht : t ∈ Set.Icc 0 (f k p)) : G.IsFeasible (F t) :=
    hf.add_smul_single_sub_single q ht
  have hv (e : E) :
      HasDerivWithinAt (fun t ↦ G.load (F t) e) (G.load v e) (Set.Icc 0 (f k p)) 0 := by
    simpa only [F, load_add, load_smul, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (G.load v e)).const_add
        (G.load f e)).hasDerivWithinAt (s := Set.Icc 0 (f k p))
  have hd := G.hasDerivWithinAt_beckmann_of_load hG (fun e _ t ht ↦ (hF t ht).load_mem_Icc e)
    (fun e _ ↦ hv e)
  have h0 : IsLocalMinOn G.beckmann {g | G.IsFeasible g} (F 0) := by simpa [F] using hmin
  have hm : IsLocalMinOn (G.beckmann ∘ F) (Ici 0) 0 :=
    (h0.comp_continuousOn (s := Set.Icc 0 (f k p)) (fun _ ht ↦ hF _ ht)
      (by unfold F; fun_prop) (Set.left_mem_Icc.mpr hp.le)).filter_mono
        (nhdsWithin_Icc_eq_nhdsGE hp).ge
  simp only [Function.comp_def] at hm
  have h := hm.hasDerivWithinAt_Ici_nonneg (hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hp))
  have hc : ∑ i, ∑ r, v i r * G.routeLatency (F 0) i r =
      G.routeLatency f k q - G.routeLatency f k p := by
    rw [sum_eq_single_of_mem k (mem_univ k)]
    · simp [F, v, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul]
    · intro i _ hi
      simp [v, Pi.single_eq_of_ne hi]
  rw [hc] at h
  exact sub_nonneg.mp h

/-- A feasible minimizer of Beckmann's potential is a Wardrop equilibrium when latencies
are continuous between zero and aggregate demand. -/
theorem isWardrop_of_isMinOn
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hf : G.IsFeasible f) (hmin : IsMinOn G.beckmann {g | G.IsFeasible g} f) :
    G.IsWardrop f :=
  G.isWardrop_of_isLocalMinOn hG hf hmin.isLocalMinOn

/-- If the latency of each resource on a route is integrable between zero and aggregate
demand, Beckmann's potential is continuous on the feasible flows. -/
theorem continuousOn_beckmann
    (hG : ∀ e ∈ G.resources, IntegrableOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k))) :
    ContinuousOn G.beckmann {f | G.IsFeasible f} := by
  rw [funext G.beckmann_def]
  refine continuousOn_finsetSum _ fun e _ ↦ ?_
  by_cases he : e ∈ G.resources
  case neg =>
    simp only [G.load_eq_zero_of_notMem_resources _ he, intervalIntegral.integral_same]
    exact continuousOn_const
  refine ((intervalIntegral.continuousOn_primitive (hG e he)).comp (s := {f | G.IsFeasible f})
    (G.continuous_load e).continuousOn (fun _ hf ↦ hf.load_mem_Icc e)).congr
      fun f (hf : G.IsFeasible f) ↦ ?_
  exact intervalIntegral.integral_of_le (hf.load_mem_Icc e).1

end Beckmann

/-- If latencies are continuous between zero and aggregate demand, a Wardrop equilibrium
exists whenever the demands can be met. -/
theorem exists_isWardrop
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k)))
    (hfeas : ∃ g, G.IsFeasible g) : ∃ f, G.IsWardrop f := by
  let H := G.restrict G.resources
  have hH (e : G.resources) : ContinuousOn (H.latency e) (Set.Icc 0 (∑ k, H.demand k)) := by
    simpa only [H, restrict_latency, restrict_demand] using hG e e.property
  have hne : Set.Nonempty {f | H.IsFeasible f} := by
    obtain ⟨f, hf⟩ := hfeas
    exact ⟨f, (G.isFeasible_restrict_iff _).mpr hf⟩
  obtain ⟨f, hf, hmin⟩ := H.isCompact_setOf_isFeasible.exists_isMinOn hne
    (H.continuousOn_beckmann fun e _ ↦ (hH e).integrableOn_Icc)
  exact ⟨f, (G.isWardrop_restrict_iff (Subset.refl _)).mp
    (H.isWardrop_of_isMinOn (fun e _ ↦ hH e) hf hmin)⟩

/-- If latencies are continuous between zero and aggregate demand, a Wardrop equilibrium exists
exactly when no demand is negative and every commodity with positive demand has a route. -/
theorem exists_isWardrop_iff
    (hG : ∀ e ∈ G.resources, ContinuousOn (G.latency e) (Set.Icc 0 (∑ k, G.demand k))) :
    (∃ f, G.IsWardrop f) ↔
      (∀ k, 0 ≤ G.demand k) ∧ ∀ k, 0 < G.demand k → Nonempty (P k) := by
  rw [← exists_isFeasible_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.toIsFeasible⟩, G.exists_isWardrop hG⟩

end NonatomicGame

end TauCeti
