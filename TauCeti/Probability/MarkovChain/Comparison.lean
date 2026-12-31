/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Algebra.Order.BigOperators.Ring.List
public import TauCeti.Data.List.Chain
public import TauCeti.Algebra.BigOperators.Finprod

/-!
# Comparison of Dirichlet forms by paths

A path follows directed transitions of positive conductance. A flow assigns finitely supported,
nonnegative weights of total mass one to paths for every charged transition of the target kernel.
Its load weights each path contribution by the target pair's conductance and the flow weight,
counts every passage through an edge, and multiplies by the number of transitions in the path.
Repeated passages are counted with multiplicity. Singleton paths have length zero.

`dirichletForm_le_of_edgeLoad_le` bounds the target Dirichlet form by `B` times the source
form when an admissible flow has load at most `B` times each positive source conductance
between distinct states. The direct paths `TauCeti.Probability.directPaths` route every
transition between distinct states along itself; they form a flow when every charged target
transition is an edge of the source chain (`isPathFlow_directPaths`), and their load on a pair of
distinct states is its target conductance (`edgeLoad_directPaths`). In these terms the comparison
of conductances `dirichletForm_le_of_conductance_le` is the case of direct paths.

The comparison holds for a nonnegative cost `F` on pairs of states in place of the squared
increment of a real function (`IsPathFlow.sum_conductance_mul_le_of_weightedEdgeLoad_le`). If `F`
between the ends of a path with `n` transitions is at most `c n` times the sum of `F` along them
(so that `F` vanishes on the diagonal), the relevant load is `weightedEdgeLoad c`, in which a
traversal by a path with `n` transitions counts with the weight `c n`; `edgeLoad` is the case
`c n = n`.

On a finite space with measurable singletons, suppose a probability measure `π` charges
two distinct states. When both measures are `π` and the target kernel redraws from `π`,
the same load bound gives a lower bound of `B⁻¹` on the source kernel's spectral gap
(`inv_le_spectralGap_of_edgeLoad_le`).

The definitions require no Markov, stationarity, reversibility, or probability hypotheses.

## References

* P. Diaconis and L. Saloff-Coste, *Comparison theorems for reversible Markov chains*,
  Annals of Applied Probability 3 (1993), 696–730, Theorem 2.3: the flow comparison theorem.
* M. Dyer, L. A. Goldberg, M. Jerrum and R. Martin, *Markov chain comparison*, Probability
  Surveys 3 (2006), 89–111, Section 2.1 and Theorem 1: the multiplicity-weighted path comparison.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017, Theorem 13.20 and Corollary 13.23: deterministic and randomized paths.
  Corollary 13.21 gives the canonical paths bound for reversible irreducible chains.
  The notes on p. 199 trace the method to the following two papers.
* M. Jerrum and A. Sinclair, *Approximating the permanent*, SIAM Journal on Computing 18
  (1989), 1149–1178, introduced the method of canonical paths.
* P. Diaconis and D. Stroock, *Geometric bounds for eigenvalues of Markov chains*,
  Annals of Applied Probability 1 (1991), 36–61, developed the method further.
-/

public section

open MeasureTheory

namespace TauCeti.Probability

/-- The flow that routes every transition between distinct states along itself, and every state
to itself through the one-point path. -/
noncomputable def directPaths {S : Type*} [DecidableEq S] (x y : S) : List S →₀ ℝ :=
  Finsupp.single (if x = y then [x] else [x, y]) 1

/-- The direct paths route `(x, y)` through `[x]` if `x = y` and through `[x, y]` otherwise. -/
theorem directPaths_def {S : Type*} [DecidableEq S] :
    (directPaths : S → S → List S →₀ ℝ) =
      fun x y => Finsupp.single (if x = y then [x] else [x, y]) 1 := (rfl)

end TauCeti.Probability

open TauCeti.Probability

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- A list joining `x` to `y` whose consecutive transitions have positive conductance. -/
def IsChainPath (κ : Kernel S S) (π : Measure S) (x y : S) (l : List S) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v})

/-- The endpoint and admissibility conditions defining a chain path. -/
theorem isChainPath_iff {κ : Kernel S S} {π : Measure S} {x y : S} {l : List S} :
    IsChainPath κ π x y l ↔ l.head? = some x ∧ l.getLast? = some y ∧
      l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}) := Iff.rfl

/-- The first vertex of a chain path is its initial endpoint. -/
theorem IsChainPath.head?_eq {κ : Kernel S S} {π : Measure S} {x y : S} {l : List S}
    (hl : IsChainPath κ π x y l) : l.head? = some x := (isChainPath_iff.mp hl).1

/-- The last vertex of a chain path is its terminal endpoint. -/
theorem IsChainPath.getLast?_eq {κ : Kernel S S} {π : Measure S} {x y : S} {l : List S}
    (hl : IsChainPath κ π x y l) : l.getLast? = some y := (isChainPath_iff.mp hl).2.1

/-- Every transition of a chain path has positive source conductance. -/
theorem IsChainPath.isChain {κ : Kernel S S} {π : Measure S} {x y : S} {l : List S}
    (hl : IsChainPath κ π x y l) :
    l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}) := (isChainPath_iff.mp hl).2.2

/-- An empty list cannot join two endpoints. -/
@[simp]
theorem not_isChainPath_nil (κ : Kernel S S) (π : Measure S) (x y : S) :
    ¬ IsChainPath κ π x y [] := by
  simp [isChainPath_iff]

/-- A singleton path has equal endpoints, both given by its only vertex. -/
@[simp]
theorem isChainPath_singleton (κ : Kernel S S) (π : Measure S) (x y z : S) :
    IsChainPath κ π x y [z] ↔ z = x ∧ z = y := by
  simp [isChainPath_iff]

/-- A path with at least two vertices consists of its first transition and an admissible tail. -/
@[simp]
theorem isChainPath_cons_cons (κ : Kernel S S) (π : Measure S) (x z u v : S)
    (t : List S) :
    IsChainPath κ π x z (u :: v :: t) ↔ u = x ∧
      0 < π.real {u} * (κ u).real {v} ∧ IsChainPath κ π v z (v :: t) := by
  simp [isChainPath_iff, List.isChain_cons_cons, and_left_comm]

/-- A singleton is a path from its vertex to itself, with no transition conditions. -/
theorem IsChainPath.singleton (κ : Kernel S S) (π : Measure S) (x : S) :
    IsChainPath κ π x x [x] := by
  simp [isChainPath_iff]

/-- Prepending a positive-conductance transition extends a chain path. -/
theorem IsChainPath.cons {κ : Kernel S S} {π : Measure S} {x y z : S} {l : List S}
    (hxy : 0 < π.real {x} * (κ x).real {y}) (hl : IsChainPath κ π y z l) :
    IsChainPath κ π x z (x :: l) := by
  obtain ⟨hfirst, hlast, hchain⟩ := isChainPath_iff.mp hl
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hfirst
  rw [isChainPath_iff]
  exact ⟨rfl, by simpa using hlast, List.isChain_cons_cons.mpr ⟨hxy, hchain⟩⟩

/-- A finitely supported probability distribution on admissible paths for each charged target
transition. No condition is imposed on pairs of zero target conductance. -/
def IsPathFlow (κ : Kernel S S) (π : Measure S) (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) : Prop :=
  ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
    (∀ l ∈ (ν x y).support, IsChainPath κ π x y l ∧ 0 ≤ ν x y l) ∧
      (ν x y).sum (fun _ r => r) = 1

/-- A path flow has admissible nonnegative supported paths and unit mass on charged pairs. -/
theorem isPathFlow_iff {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} :
    IsPathFlow κ π κ' π' ν ↔ ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      (∀ l ∈ (ν x y).support, IsChainPath κ π x y l ∧ 0 ≤ ν x y l) ∧
        (ν x y).sum (fun _ r => r) = 1 := Iff.rfl

/-- Supported paths on charged target pairs are admissible chain paths. -/
theorem IsPathFlow.isChainPath {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {x y : S}
    (hxy : 0 < π'.real {x} * (κ' x).real {y}) {l : List S} (hl : l ∈ (ν x y).support) :
    IsChainPath κ π x y l := ((isPathFlow_iff.mp hν x y hxy).1 l hl).1

/-- Supported flow weights on charged target pairs are nonnegative. -/
theorem IsPathFlow.nonneg {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {x y : S}
    (hxy : 0 < π'.real {x} * (κ' x).real {y}) {l : List S} (hl : l ∈ (ν x y).support) :
    0 ≤ ν x y l := ((isPathFlow_iff.mp hν x y hxy).1 l hl).2

/-- The flow has total mass one on each charged target pair. -/
theorem IsPathFlow.sum_eq_one {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {x y : S}
    (hxy : 0 < π'.real {x} * (κ' x).real {y}) : (ν x y).sum (fun _ r => r) = 1 :=
  (isPathFlow_iff.mp hν x y hxy).2

/-- Choosing one admissible path for each charged pair gives a unit-mass path flow. -/
theorem IsPathFlow.single {κ κ' : Kernel S S} {π π' : Measure S}
    (paths : S → S → List S)
    (hpaths : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} → IsChainPath κ π x y (paths x y)) :
    IsPathFlow κ π κ' π' (fun x y => Finsupp.single (paths x y) 1) := by
  classical
  rw [isPathFlow_iff]
  intro x y hxy
  constructor
  · intro l hl
    have heq : l = paths x y := by simpa using hl
    subst l
    exact ⟨hpaths x y hxy, by simp⟩
  · simp

/-- Direct paths form a flow as soon as every charged transition of the target chain between
distinct states is an edge of the source chain. -/
theorem isPathFlow_directPaths [DecidableEq S] {κ κ' : Kernel S S} {π π' : Measure S}
    (h : ∀ x y, x ≠ y → 0 < π'.real {x} * (κ' x).real {y} → 0 < π.real {x} * (κ x).real {y}) :
    IsPathFlow κ π κ' π' directPaths := by
  refine IsPathFlow.single _ fun x y hxy => ?_
  split_ifs with hne
  · subst hne
    exact IsChainPath.singleton κ π x
  · exact (isChainPath_cons_cons κ π x y x y []).2 ⟨rfl, h x y hne hxy, IsChainPath.singleton κ π y⟩

/-- The directed-edge load of a flow, for the length weight `c`. Every contribution is weighted by
the target conductance and the flow weight, and every traversal of the edge by a path with `n`
transitions counts with the weight `c n`. Repeated passages count separately; the source kernel is
not needed. -/
noncomputable def weightedEdgeLoad [Fintype S] (c : ℕ → ℝ) (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) : ℝ := by
  classical
  exact ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
    (ν x y).sum (fun l r =>
      r * (l.consecutivePairs.count (z, w) : ℝ) * c l.consecutivePairs.length)

/-- The formula for the edge load with the length weight `c`. -/
theorem weightedEdgeLoad_def [Fintype S] [DecidableEq S] (c : ℕ → ℝ) (κ' : Kernel S S)
    (π' : Measure S) (ν : S → S → List S →₀ ℝ) (z w : S) :
    weightedEdgeLoad c κ' π' ν z w = ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
      (ν x y).sum (fun l r =>
        r * (l.consecutivePairs.count (z, w) : ℝ) * c l.consecutivePairs.length) := by
  unfold weightedEdgeLoad
  congr!

/-- The directed-edge load weights every contribution by the target conductance and flow weight,
and multiplies the number of traversals by the path length. Repeated passages count separately;
the source kernel is not needed. This is `weightedEdgeLoad c` for the length weight `c n = n`. -/
noncomputable def edgeLoad [Fintype S] (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) : ℝ :=
  weightedEdgeLoad (fun n => (n : ℝ)) κ' π' ν z w

/-- For the weight `c n = n`, the weighted edge load is the edge load. -/
@[simp]
theorem weightedEdgeLoad_natCast [Fintype S] (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) :
    weightedEdgeLoad (fun n => (n : ℝ)) κ' π' ν z w = edgeLoad κ' π' ν z w := (rfl)

/-- The length-weighted edge-load formula, with every repeated traversal counted. -/
theorem edgeLoad_def [Fintype S] [DecidableEq S] (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) :
    edgeLoad κ' π' ν z w = ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
      (ν x y).sum (fun l r =>
        r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)) := by
  rw [← weightedEdgeLoad_natCast, weightedEdgeLoad_def]

/-- The load of a unit-mass single-path flow, for the length weight `c`, sums each traversal count
times the target conductance times the weight of the chosen path's number of transitions. -/
theorem weightedEdgeLoad_single [Fintype S] [DecidableEq S] (c : ℕ → ℝ) (κ' : Kernel S S)
    (π' : Measure S) (paths : S → S → List S) (z w : S) :
    weightedEdgeLoad c κ' π' (fun x y => Finsupp.single (paths x y) 1) z w =
      ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
        ((paths x y).consecutivePairs.count (z, w) : ℝ) *
          c (paths x y).consecutivePairs.length := by
  simp [weightedEdgeLoad_def, mul_assoc]

/-- The load of a unit-mass single-path flow sums each traversal count times the target
conductance times the chosen path's number of transitions. -/
theorem edgeLoad_single [Fintype S] [DecidableEq S] (κ' : Kernel S S) (π' : Measure S)
    (paths : S → S → List S) (z w : S) :
    edgeLoad κ' π' (fun x y => Finsupp.single (paths x y) 1) z w =
      ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
        ((paths x y).consecutivePairs.count (z, w) : ℝ) *
          ((paths x y).consecutivePairs.length : ℝ) := by
  rw [← weightedEdgeLoad_natCast, weightedEdgeLoad_single]

/-- Zero routing has zero load on every edge, for every length weight and without restrictions on
the target data. -/
@[simp]
theorem weightedEdgeLoad_zero [Fintype S] (c : ℕ → ℝ) (κ' : Kernel S S) (π' : Measure S)
    (z w : S) : weightedEdgeLoad c κ' π' (fun _ _ => 0) z w = 0 := by
  classical
  simp [weightedEdgeLoad_def]

/-- Zero routing has zero load on every edge, without restrictions on the target data. -/
@[simp]
theorem edgeLoad_zero [Fintype S] (κ' : Kernel S S) (π' : Measure S) (z w : S) :
    edgeLoad κ' π' (fun _ _ => 0) z w = 0 := by
  rw [← weightedEdgeLoad_natCast, weightedEdgeLoad_zero]

private theorem conductance_eq_zero_or_pos (κ : Kernel S S) (π : Measure S) (x y : S) :
    0 = π.real {x} * (κ x).real {y} ∨ 0 < π.real {x} * (κ x).real {y} :=
  (mul_nonneg measureReal_nonneg measureReal_nonneg).eq_or_lt

/-- Routing changes on uncharged target pairs leave every directed-edge load unchanged, for every
length weight. -/
theorem weightedEdgeLoad_congr [Fintype S] (c : ℕ → ℝ) {κ' : Kernel S S} {π' : Measure S}
    {ν μ : S → S → List S →₀ ℝ}
    (h : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} → ν x y = μ x y) (z w : S) :
    weightedEdgeLoad c κ' π' ν z w = weightedEdgeLoad c κ' π' μ z w := by
  classical
  simp only [weightedEdgeLoad_def]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rcases conductance_eq_zero_or_pos κ' π' x y with hzero | hpos
  · simp [← hzero]
  · rw [h x y hpos]

/-- Routing changes on uncharged target pairs leave every directed-edge load unchanged. -/
theorem edgeLoad_congr [Fintype S] {κ' : Kernel S S} {π' : Measure S}
    {ν μ : S → S → List S →₀ ℝ}
    (h : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} → ν x y = μ x y) (z w : S) :
    edgeLoad κ' π' ν z w = edgeLoad κ' π' μ z w := by
  simpa only [weightedEdgeLoad_natCast] using weightedEdgeLoad_congr (fun n => (n : ℝ)) h z w

section Finite

variable [Fintype S]

/-- Nonnegative supported weights on charged target pairs give nonnegative edge load, for every
nonnegative length weight. Endpoints, admissibility and total mass are unrestricted. -/
theorem weightedEdgeLoad_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {κ' : Kernel S S}
    {π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hnonneg : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, 0 ≤ ν x y l) (z w : S) :
    0 ≤ weightedEdgeLoad c κ' π' ν z w := by
  classical
  rw [weightedEdgeLoad_def]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  rcases conductance_eq_zero_or_pos κ' π' x y with hxy | hpos
  · simp [← hxy]
  · apply mul_nonneg hpos.le
    exact Finsupp.sum_nonneg fun l hl => mul_nonneg
      (mul_nonneg (hnonneg x y hpos l hl) (Nat.cast_nonneg _)) (hc _)

/-- Nonnegative supported weights on charged target pairs give nonnegative edge load.
Endpoints, admissibility and total mass are unrestricted. -/
theorem edgeLoad_nonneg {κ' : Kernel S S} {π' : Measure S}
    {ν : S → S → List S →₀ ℝ}
    (hnonneg : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, 0 ≤ ν x y l) (z w : S) :
    0 ≤ edgeLoad κ' π' ν z w := by
  rw [← weightedEdgeLoad_natCast]
  exact weightedEdgeLoad_nonneg Nat.cast_nonneg hnonneg z w

/-- If every supported path on a charged target pair follows positive-conductance source
transitions, its load vanishes on zero-conductance source edges, for every length weight. Flow data
on uncharged target pairs are arbitrary; neither endpoints, nonnegative weights nor total mass are
required. -/
theorem weightedEdgeLoad_eq_zero_of_isChain_of_conductance_eq_zero (c : ℕ → ℝ)
    {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hchain : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}))
    {z w : S}
    (hzw : π.real {z} * (κ z).real {w} = 0) : weightedEdgeLoad c κ' π' ν z w = 0 := by
  classical
  rw [weightedEdgeLoad_def]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  rcases conductance_eq_zero_or_pos κ' π' x y with hxy | hpos
  · simp [← hxy]
  · have hsum : (ν x y).sum (fun l r =>
        r * (l.consecutivePairs.count (z, w) : ℝ) * c l.consecutivePairs.length) = 0 := by
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro l hl
      have hnot : (z, w) ∉ l.consecutivePairs := fun he => by
        have h := (hchain x y hpos l hl).rel_of_mem_consecutivePairs he
        simp only [hzw, lt_self_iff_false] at h
      simp [List.count_eq_zero_of_not_mem hnot]
    rw [hsum, mul_zero]

/-- If every supported path on a charged target pair follows positive-conductance source
transitions, its load vanishes on zero-conductance source edges. Flow data on uncharged target
pairs are arbitrary; neither endpoints, nonnegative weights nor total mass are required. -/
theorem edgeLoad_eq_zero_of_isChain_of_conductance_eq_zero {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ}
    (hchain : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}))
    {z w : S}
    (hzw : π.real {z} * (κ z).real {w} = 0) : edgeLoad κ' π' ν z w = 0 := by
  rw [← weightedEdgeLoad_natCast]
  exact weightedEdgeLoad_eq_zero_of_isChain_of_conductance_eq_zero _ hchain hzw

/-- Every path flow has nonnegative edge load, for every nonnegative length weight. -/
theorem IsPathFlow.weightedEdgeLoad_nonneg {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (z w : S) : 0 ≤ weightedEdgeLoad c κ' π' ν z w :=
  ProbabilityTheory.Kernel.weightedEdgeLoad_nonneg hc (fun _ _ hxy _ hl => hν.nonneg hxy hl) z w

/-- Every path flow has nonnegative edge load. -/
theorem IsPathFlow.edgeLoad_nonneg {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) (z w : S) :
    0 ≤ edgeLoad κ' π' ν z w :=
  ProbabilityTheory.Kernel.edgeLoad_nonneg (fun _ _ hxy _ hl => hν.nonneg hxy hl) z w

/-- A path flow has zero load on every zero-conductance source edge, for every length weight. -/
theorem IsPathFlow.weightedEdgeLoad_eq_zero_of_conductance_eq_zero
    {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hν : IsPathFlow κ π κ' π' ν) (c : ℕ → ℝ) {z w : S}
    (hzw : π.real {z} * (κ z).real {w} = 0) : weightedEdgeLoad c κ' π' ν z w = 0 :=
  weightedEdgeLoad_eq_zero_of_isChain_of_conductance_eq_zero c
    (fun _ _ hxy _ hl => (hν.isChainPath hxy hl).isChain) hzw

/-- A path flow has zero load on every zero-conductance source edge. -/
theorem IsPathFlow.edgeLoad_eq_zero_of_conductance_eq_zero
    {κ κ' : Kernel S S} {π π' : Measure S} {ν : S → S → List S →₀ ℝ}
    (hν : IsPathFlow κ π κ' π' ν) {z w : S}
    (hzw : π.real {z} * (κ z).real {w} = 0) : edgeLoad κ' π' ν z w = 0 := by
  rw [← weightedEdgeLoad_natCast, hν.weightedEdgeLoad_eq_zero_of_conductance_eq_zero _ hzw]

/-- The load of the direct paths on a pair of distinct states, for the length weight `c`, is `c 1`
times the target weight of that pair. -/
theorem weightedEdgeLoad_directPaths [DecidableEq S] (c : ℕ → ℝ) (κ' : Kernel S S)
    (π' : Measure S) {z w : S} (hzw : z ≠ w) :
    weightedEdgeLoad c κ' π' directPaths z w = c 1 * (π'.real {z} * (κ' z).real {w}) := by
  rw [directPaths_def, weightedEdgeLoad_single, Finset.sum_eq_single z, Finset.sum_eq_single w]
  · simp [hzw, List.consecutivePairs, mul_comm]
  · intro y _ hy
    by_cases hzy : z = y <;> simp [hzy, hy, List.consecutivePairs]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hxy : x = y <;> simp [hxy, hx, List.consecutivePairs]
  · simp

/-- The load of the direct paths on a pair of distinct states is the target weight of that
pair. -/
theorem edgeLoad_directPaths [DecidableEq S] (κ' : Kernel S S) (π' : Measure S)
    {z w : S} (hzw : z ≠ w) :
    edgeLoad κ' π' directPaths z w = π'.real {z} * (κ' z).real {w} := by
  rw [← weightedEdgeLoad_natCast, weightedEdgeLoad_directPaths _ κ' π' hzw, Nat.cast_one, one_mul]

private theorem sum_conductance_mul_sum_eq_sum_mul_weightedEdgeLoad (c : ℕ → ℝ)
    (κ' : Kernel S S) (π' : Measure S) (ν : S → S → List S →₀ ℝ) (F : S → S → ℝ) :
    (∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
      (ν x y).sum (fun l r => r * (c l.consecutivePairs.length *
        (l.consecutivePairs.map (fun e => F e.1 e.2)).sum))) =
      ∑ z, ∑ w, F z w * weightedEdgeLoad c κ' π' ν z w := by
  classical
  have hpath (l : List S) (r : ℝ) :
      r * (c l.consecutivePairs.length * (l.consecutivePairs.map (fun e => F e.1 e.2)).sum) =
        ∑ e : S × S, F e.1 e.2 *
          (r * (l.consecutivePairs.count e : ℝ) * c l.consecutivePairs.length) := by
    have hcount := Multiset.finsum_count_nsmul_eq_sum_map
      (↑l.consecutivePairs : Multiset (S × S)) (fun e => F e.1 e.2)
    simp only [finsum_eq_sum_of_fintype, Multiset.coe_count, nsmul_eq_mul,
      Multiset.map_coe, Multiset.sum_coe] at hcount
    simp only [← hcount, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hxy (x y : S) (q : ℝ) :
      q * (ν x y).sum (fun l r => r * (c l.consecutivePairs.length *
        (l.consecutivePairs.map (fun e => F e.1 e.2)).sum)) =
      ∑ e : S × S, F e.1 e.2 * (q * (ν x y).sum (fun l r =>
        r * (l.consecutivePairs.count e : ℝ) * c l.consecutivePairs.length)) := by
    simp only [hpath, Finsupp.sum_finsetSum_comm (N := ℝ), Finset.mul_sum, ← Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  calc
    _ = ∑ e' : S × S, ∑ e : S × S, F e.1 e.2 * (π'.real {e'.1} * (κ' e'.1).real {e'.2} *
        (ν e'.1 e'.2).sum (fun l r =>
          r * (l.consecutivePairs.count e : ℝ) * c l.consecutivePairs.length)) := by
      simp only [hxy, Fintype.sum_prod_type (α₁ := S) (α₂ := S)]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [weightedEdgeLoad_def, Fintype.sum_prod_type, Finset.mul_sum]

/-- **Comparison by paths, for a general cost.** Let `F` be a nonnegative cost on pairs of states,
and suppose that along every list from `x` to `y` with `n` transitions `F x y` is at most `c n`
times the sum of the costs of the transitions; for one-point lists this says that `F` is zero on the
diagonal. If an admissible flow has load at most `B` times each positive source conductance between
distinct states, for the length weight `c`, then the mean cost of a target transition is at most `B`
times the mean cost of a source transition. -/
theorem IsPathFlow.sum_conductance_mul_le_of_weightedEdgeLoad_le {κ κ' : Kernel S S}
    {π π' : Measure S} {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {c : ℕ → ℝ}
    {F : S → S → ℝ} (hF : ∀ x y, 0 ≤ F x y)
    (hF_path : ∀ (x y : S) (l : List S), l.head? = some x → l.getLast? = some y →
      F x y ≤ c l.consecutivePairs.length * (l.consecutivePairs.map (fun e => F e.1 e.2)).sum)
    {B : ℝ} (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      weightedEdgeLoad c κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w})) :
    ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} * F x y ≤
      B * ∑ x, ∑ y, π.real {x} * (κ x).real {y} * F x y := by
  have hF_self (x : S) : F x x = 0 :=
    le_antisymm (by simpa [List.consecutivePairs] using hF_path x x [x] rfl rfl) (hF x x)
  calc ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} * F x y
      ≤ ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
          (ν x y).sum (fun l r => r * (c l.consecutivePairs.length *
            (l.consecutivePairs.map (fun e => F e.1 e.2)).sum)) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rcases conductance_eq_zero_or_pos κ' π' x y with hxy | hpos
        · simp [← hxy]
        refine mul_le_mul_of_nonneg_left ?_ hpos.le
        rw [← one_mul (F x y), ← hν.sum_eq_one hpos, Finsupp.sum_mul]
        exact Finsupp.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
          (hF_path x y l (hν.isChainPath hpos hl).head?_eq (hν.isChainPath hpos hl).getLast?_eq)
          (hν.nonneg hpos hl)
    _ = ∑ z, ∑ w, F z w * weightedEdgeLoad c κ' π' ν z w :=
        sum_conductance_mul_sum_eq_sum_mul_weightedEdgeLoad c κ' π' ν F
    _ ≤ B * ∑ x, ∑ y, π.real {x} * (κ x).real {y} * F x y := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
        rcases eq_or_ne z w with rfl | hne
        · simp [hF_self]
        rcases conductance_eq_zero_or_pos κ π z w with hzw | hpos
        · rw [hν.weightedEdgeLoad_eq_zero_of_conductance_eq_zero c hzw.symm]
          simp [← hzw]
        · linarith [mul_le_mul_of_nonneg_left (hB z w hne hpos) (hF z w)]

/-- **Comparison by paths.** An admissible flow whose load is at most `B` times each positive
source conductance between distinct states bounds the target Dirichlet form by `B` times the
source form. This holds for arbitrary kernels and measures on a finite measurable state space
and for every real `B`, including degenerate negative bounds. -/
theorem dirichletForm_le_of_edgeLoad_le {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w})) (f : S → ℝ) :
    κ'.dirichletForm π' f ≤ B * κ.dirichletForm π f := by
  have h := hν.sum_conductance_mul_le_of_weightedEdgeLoad_le (c := fun n => (n : ℝ))
    (F := fun x y => (f y - f x) ^ 2) (fun _ _ => sq_nonneg _)
    (fun _ _ _ hx hy => List.sub_sq_le_length_consecutivePairs_mul_sum f hx hy)
    (by simpa only [weightedEdgeLoad_natCast] using hB)
  simp only [sub_sq_comm (f _) (f _), sum_sum_mul_sub_sq_eq_two_mul_dirichletForm] at h
  linarith

/-- **Canonical paths.** Let `π` be a probability measure on a finite space with measurable
singletons that gives positive mass to two distinct states. If a flow routes pairs of
independent draws from `π` along paths of `κ` with load at most `B` times each positive
conductance between distinct states, then the spectral gap of `κ` under `π` is at least
`B⁻¹`. The kernel `κ` need not be Markov or preserve `π`. -/
theorem inv_le_spectralGap_of_edgeLoad_le [MeasurableSingletonClass S] (κ : Kernel S S)
    (π : Measure S) [IsProbabilityMeasure π] (htwo : ∃ x y, x ≠ y ∧ 0 < π {x} ∧ 0 < π {y})
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π (Kernel.const S π) π ν) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad (Kernel.const S π) π ν z w ≤ B * (π.real {z} * (κ z).real {w})) :
    B⁻¹ ≤ κ.spectralGap π := by
  obtain ⟨x, y, hxy, hx, hy⟩ := htwo
  refine le_spectralGap ⟨({x} : Set S).indicator 1, ?_⟩ fun f hf => ?_
  · intro h
    have hconst := ae_iff_of_countable.mp (ae_eq_integral_of_variance_eq_zero MemLp.of_discrete h)
    simpa [hxy.symm] using (hconst x hx.ne').trans (hconst y hy.ne').symm
  · have hvar := (variance_nonneg f π).lt_of_ne' hf
    have hle := dirichletForm_le_of_edgeLoad_le hν hB f
    rw [dirichletForm_const_kernel] at hle
    have hBpos := pos_of_mul_pos_left (hvar.trans_le hle) (κ.dirichletForm_nonneg π f)
    exact (le_div_iff₀ hvar).2 ((inv_mul_le_iff₀ hBpos).2 hle)

end Finite

end ProbabilityTheory.Kernel
