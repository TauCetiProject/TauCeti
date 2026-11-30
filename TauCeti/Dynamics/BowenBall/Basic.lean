/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Topology.Homeomorph.Semiconj
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Topology.MetricSpace.Isometry.Group

/-!
# Dynamical distances, Bowen balls, and two-sided sets for maps

For a map `T : X → X` on a pseudometric space `(X, d)`, the `n`-step dynamical distance is

```text
d_n(x, y) = max_{0 ≤ k < n} d(T^[k] x, T^[k] y)   (and d_0 = 0),
```

implemented by `TauCeti.dynDist` (with `ℝ≥0`-valued version `TauCeti.dynNndist`). The open and
closed `(n, ε)`-Bowen balls `TauCeti.bowenBall` and `TauCeti.closedBowenBall` are the open and
closed `ε`-balls of `d_n` whenever `ε > 0` (respectively `ε ≥ 0`), and `TauCeti.bowenBall T n x ε`
coincides with the ball at `x` of Mathlib's dynamical entourage
`Dynamics.dynEntourage T {p | dist p.1 p.2 < ε} n`.

For a permutation `T : Equiv.Perm X` (in particular a homeomorphism `X ≃ₜ X`), the two-sided set
`TauCeti.twoSidedBowenSet T x ε` consists of all `y` with `dist ((T ^ k) x) ((T ^ k) y) ≤ ε` for
every `k : ℤ`. It equals
`⋂ n : ℕ, (T ^ (n : ℤ)) '' closedBowenBall T (2 * n + 1) ((T ^ (-n : ℤ)) x) ε`,
so it is closed when `T` and `T.symm` are continuous and compact when `X` is compact.

## Main definitions

* `TauCeti.dynNndist`, `TauCeti.dynDist`: the `n`-step dynamical distance on a pseudometric space.
* `TauCeti.bowenBall`, `TauCeti.closedBowenBall`: open and closed `(n, ε)`-Bowen balls.
* `TauCeti.twoSidedBowenSet`: the two-sided `ε`-close orbit set `Γ_ε(x)` of a permutation.

## References

* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), 745–799.
-/

public section

open Dynamics Set Filter
open scoped NNReal Uniformity

namespace TauCeti

section DynDist

variable {X : Type*} [PseudoMetricSpace X]

/-- The `n`-step dynamical distance in `ℝ≥0` for a map `T : X → X`: the supremum of
`nndist (T^[k] x) (T^[k] y)` over `k < n`, equal to `0` at `n = 0`. -/
def dynNndist (T : X → X) (n : ℕ) (x y : X) : ℝ≥0 :=
  (Finset.range n).sup fun k ↦ nndist (T^[k] x) (T^[k] y)

/-- The `n`-step dynamical distance for a map `T : X → X`: `max_{k < n} dist (T^[k] x) (T^[k] y)`,
and `0` for `n = 0`. -/
def dynDist (T : X → X) (n : ℕ) (x y : X) : ℝ :=
  dynNndist T n x y

/-- Unfolding lemma for `TauCeti.dynNndist`. -/
theorem dynNndist_def (T : X → X) (n : ℕ) (x y : X) :
    dynNndist T n x y = (Finset.range n).sup fun k ↦ nndist (T^[k] x) (T^[k] y) :=
  (rfl)

/-- Coercion from `TauCeti.dynNndist` to `TauCeti.dynDist`. -/
theorem dynDist_eq_coe_dynNndist (T : X → X) (n : ℕ) (x y : X) :
    dynDist T n x y = (dynNndist T n x y : ℝ) :=
  (rfl)

/-- Unfolding lemma for `TauCeti.dynDist`. -/
theorem dynDist_def (T : X → X) (n : ℕ) (x y : X) :
    dynDist T n x y = ((Finset.range n).sup fun k ↦ nndist (T^[k] x) (T^[k] y) : ℝ≥0) :=
  (rfl)

theorem dynDist_nonneg (T : X → X) (n : ℕ) (x y : X) : 0 ≤ dynDist T n x y :=
  (dynNndist T n x y).coe_nonneg

@[simp]
theorem dynNndist_zero (T : X → X) (x y : X) : dynNndist T 0 x y = 0 := by
  simp [dynNndist]

@[simp]
theorem dynDist_zero (T : X → X) (x y : X) : dynDist T 0 x y = 0 := by
  simp [dynDist]

@[simp]
theorem dynNndist_one (T : X → X) (x y : X) : dynNndist T 1 x y = nndist x y := by
  simp [dynNndist]

@[simp]
theorem dynDist_one (T : X → X) (x y : X) : dynDist T 1 x y = dist x y := by
  simp [dynDist, coe_nndist]

@[simp]
theorem dynNndist_self (T : X → X) (n : ℕ) (x : X) : dynNndist T n x x = 0 := by
  simp [dynNndist]

@[simp]
theorem dynDist_self (T : X → X) (n : ℕ) (x : X) : dynDist T n x x = 0 := by
  simp [dynDist]

theorem dynNndist_comm (T : X → X) (n : ℕ) (x y : X) : dynNndist T n x y = dynNndist T n y x := by
  simp only [dynNndist, nndist_comm]

theorem dynDist_comm (T : X → X) (n : ℕ) (x y : X) : dynDist T n x y = dynDist T n y x := by
  simp only [dynDist, dynNndist_comm]

theorem dynNndist_le_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ≥0} :
    dynNndist T n x y ≤ ε ↔ ∀ k < n, nndist (T^[k] x) (T^[k] y) ≤ ε := by
  simp [dynNndist, Finset.sup_le_iff]

theorem dynDist_le_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    dynDist T n x y ≤ ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε := by
  lift ε to ℝ≥0 using hε
  simp only [dynDist, NNReal.coe_le_coe, dynNndist_le_iff, dist_nndist]

theorem dynNndist_lt_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ≥0} (hε : 0 < ε) :
    dynNndist T n x y < ε ↔ ∀ k < n, nndist (T^[k] x) (T^[k] y) < ε := by
  rw [dynNndist, Finset.sup_lt_iff hε]
  simp only [Finset.mem_range]

theorem dynDist_lt_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 < ε) :
    dynDist T n x y < ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) < ε := by
  lift ε to ℝ≥0 using hε.le
  simp only [dynDist, NNReal.coe_lt_coe, dynNndist_lt_iff (T := T) (by exact_mod_cast hε),
    dist_nndist]

theorem dist_iterate_le_dynDist {T : X → X} {n k : ℕ} (hk : k < n) (x y : X) :
    dist (T^[k] x) (T^[k] y) ≤ dynDist T n x y :=
  (dynDist_le_iff (dynDist_nonneg T n x y)).1 le_rfl k hk

theorem dynNndist_triangle (T : X → X) (n : ℕ) (x y z : X) :
    dynNndist T n x z ≤ dynNndist T n x y + dynNndist T n y z := by
  rw [dynNndist_le_iff]
  intro k hk
  refine (nndist_triangle (T^[k] x) (T^[k] y) (T^[k] z)).trans (add_le_add ?_ ?_)
  · exact Finset.le_sup (f := fun j ↦ nndist (T^[j] x) (T^[j] y)) (Finset.mem_range.2 hk)
  · exact Finset.le_sup (f := fun j ↦ nndist (T^[j] y) (T^[j] z)) (Finset.mem_range.2 hk)

/-- Triangle inequality for the `n`-step dynamical distance. -/
theorem dynDist_triangle (T : X → X) (n : ℕ) (x y z : X) :
    dynDist T n x z ≤ dynDist T n x y + dynDist T n y z := by
  exact_mod_cast dynNndist_triangle T n x y z

theorem dynDist_mono {T : X → X} {m n : ℕ} (hmn : m ≤ n) (x y : X) :
    dynDist T m x y ≤ dynDist T n x y :=
  (dynDist_le_iff (dynDist_nonneg T n x y)).2 fun _ hk ↦
    dist_iterate_le_dynDist (hk.trans_le hmn) x y

theorem dynDist_succ_right (T : X → X) (n : ℕ) (x y : X) :
    dynDist T (n + 1) x y = max (dynDist T n x y) (dist (T^[n] x) (T^[n] y)) := by
  simp only [dynDist, dynNndist, Finset.range_add_one, Finset.sup_insert, sup_comm,
    NNReal.coe_max, coe_nndist]

theorem dynDist_succ_left (T : X → X) (n : ℕ) (x y : X) :
    dynDist T (n + 1) x y = max (dist x y) (dynDist T n (T x) (T y)) := by
  apply le_antisymm
  · rw [dynDist_le_iff (le_max_iff.2 (.inl dist_nonneg))]
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
      simpa only [Function.iterate_succ_apply] using
        (dist_iterate_le_dynDist (Nat.succ_lt_succ_iff.1 hk) (T x) (T y)).trans (le_max_right _ _)
  · refine max_le (dist_iterate_le_dynDist (Nat.succ_pos n) x y) ?_
    rw [dynDist_le_iff (dynDist_nonneg _ _ _ _)]
    intro k hk
    simpa only [← Function.iterate_succ_apply] using
      dist_iterate_le_dynDist (Nat.succ_lt_succ hk) x y

/-- Concatenation formula: `d_{m + n}(x, y) = max (d_m(x, y)) (d_n(T^[m] x, T^[m] y))`. -/
theorem dynDist_add (T : X → X) (m n : ℕ) (x y : X) :
    dynDist T (m + n) x y = max (dynDist T m x y) (dynDist T n (T^[m] x) (T^[m] y)) := by
  induction m generalizing x y with
  | zero => simp [max_eq_right (dynDist_nonneg T n x y)]
  | succ m ih =>
    rw [Nat.succ_add, dynDist_succ_left, ih (T x) (T y), dynDist_succ_left,
      Function.iterate_succ_apply, Function.iterate_succ_apply, max_assoc]

/-- On a metric space, the `n`-step dynamical distance for `n > 0` separates distinct points. -/
theorem dynDist_eq_zero_iff_of_pos {X : Type*} [MetricSpace X] {T : X → X} {n : ℕ}
    (hn : 0 < n) {x y : X} : dynDist T n x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h0 := dist_iterate_le_dynDist (T := T) hn x y
    rw [Function.iterate_zero_apply, h] at h0
    exact dist_le_zero.1 h0
  · rintro rfl
    exact dynDist_self T n x

/-- For an isometry and `n > 0`, the `n`-step dynamical distance equals `dist`. -/
theorem _root_.Isometry.dynDist_eq {T : X → X} (hT : Isometry T) {n : ℕ} (hn : 0 < n) (x y : X) :
    dynDist T n x y = dist x y := by
  apply le_antisymm
  · refine (dynDist_le_iff dist_nonneg).2 fun k _ ↦ ?_
    rw [(hT.iterate k).dist_eq]
  · simpa using dist_iterate_le_dynDist (T := T) hn x y

/-- A `LipschitzWith L` semiconjugacy scales `dynDist` by at most `L`. -/
theorem _root_.Function.Semiconj.dynDist_le_of_lipschitzWith {Y : Type*} [PseudoMetricSpace Y]
    {S : X → X} {T : Y → Y} {h : X → Y} (hconj : Function.Semiconj h S T) {L : ℝ≥0}
    (hL : LipschitzWith L h) (n : ℕ) (x y : X) :
    dynDist T n (h x) (h y) ≤ L * dynDist S n x y := by
  refine (dynDist_le_iff (mul_nonneg L.coe_nonneg (dynDist_nonneg S n x y))).2 fun k hk ↦ ?_
  rw [← (hconj.iterate_right k).eq, ← (hconj.iterate_right k).eq]
  exact (hL.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_iterate_le_dynDist hk x y) L.coe_nonneg)

end DynDist

section BowenBall

variable {X : Type*} [PseudoMetricSpace X]

/-- The open `(n, ε)`-Bowen ball of a map `T` around `x`: the points `y` with
`dist (T^[k] x) (T^[k] y) < ε` for every `k < n`. -/
def bowenBall (T : X → X) (n : ℕ) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ k < n, dist (T^[k] x) (T^[k] y) < ε}

/-- The closed `(n, ε)`-Bowen ball of a map `T` around `x`: the points `y` with
`dist (T^[k] x) (T^[k] y) ≤ ε` for every `k < n`. -/
def closedBowenBall (T : X → X) (n : ℕ) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε}

/-- Membership characterization for `TauCeti.bowenBall`. -/
@[simp]
theorem mem_bowenBall_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} :
    y ∈ bowenBall T n x ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) < ε :=
  (Iff.rfl)

/-- Membership characterization for `TauCeti.closedBowenBall`. -/
@[simp]
theorem mem_closedBowenBall_iff {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} :
    y ∈ closedBowenBall T n x ε ↔ ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε :=
  (Iff.rfl)

/-- For `ε > 0`, the open `(n, ε)`-Bowen ball is the open `ε`-ball of `dynDist T n`. -/
theorem bowenBall_eq_setOf_dynDist_lt (T : X → X) (n : ℕ) (x : X) {ε : ℝ} (hε : 0 < ε) :
    bowenBall T n x ε = {y | dynDist T n x y < ε} := by
  ext y
  exact (dynDist_lt_iff hε).symm

theorem mem_bowenBall_iff_dynDist_lt {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 < ε) :
    y ∈ bowenBall T n x ε ↔ dynDist T n x y < ε :=
  (dynDist_lt_iff hε).symm

/-- For `ε ≥ 0`, the closed `(n, ε)`-Bowen ball is the closed `ε`-ball of `dynDist T n`. -/
theorem closedBowenBall_eq_setOf_dynDist_le (T : X → X) (n : ℕ) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    closedBowenBall T n x ε = {y | dynDist T n x y ≤ ε} := by
  ext y
  exact (dynDist_le_iff hε).symm

theorem mem_closedBowenBall_iff_dynDist_le {T : X → X} {n : ℕ} {x y : X} {ε : ℝ} (hε : 0 ≤ ε) :
    y ∈ closedBowenBall T n x ε ↔ dynDist T n x y ≤ ε :=
  (dynDist_le_iff hε).symm

/-- The open `(n, ε)`-Bowen ball coincides with the ball of Mathlib's dynamical entourage
`dynEntourage T {p | dist p.1 p.2 < ε} n`. -/
theorem bowenBall_eq_ball_dynEntourage (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T n x ε = (dynEntourage T {p | dist p.1 p.2 < ε} n).ball x := by
  ext y
  simp [mem_dynEntourage, dist_comm]

/-- The open `(n, ε)`-Bowen ball coincides with `.inv.ball x` of Mathlib's dynamical entourage
`dynEntourage T {p | dist p.1 p.2 < ε} n`. -/
theorem bowenBall_eq_inv_ball_dynEntourage (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T n x ε = (dynEntourage T {p | dist p.1 p.2 < ε} n).inv.ball x := by
  ext y
  simp [mem_dynEntourage]

/-- The closed `(n, ε)`-Bowen ball coincides with the ball of the closed dynamical entourage
`dynEntourage T {p | dist p.1 p.2 ≤ ε} n`. -/
theorem closedBowenBall_eq_ball_dynEntourage (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    closedBowenBall T n x ε = (dynEntourage T {p | dist p.1 p.2 ≤ ε} n).ball x := by
  ext y
  simp [mem_dynEntourage, dist_comm]

/-- The closed `(n, ε)`-Bowen ball coincides with `.inv.ball x` of the closed dynamical entourage
`dynEntourage T {p | dist p.1 p.2 ≤ ε} n`. -/
theorem closedBowenBall_eq_inv_ball_dynEntourage (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    closedBowenBall T n x ε = (dynEntourage T {p | dist p.1 p.2 ≤ ε} n).inv.ball x := by
  ext y
  simp [mem_dynEntourage]

@[simp]
theorem bowenBall_zero (T : X → X) (x : X) (ε : ℝ) : bowenBall T 0 x ε = univ := by
  ext y
  simp

@[simp]
theorem closedBowenBall_zero (T : X → X) (x : X) (ε : ℝ) : closedBowenBall T 0 x ε = univ := by
  ext y
  simp

@[simp]
theorem bowenBall_one (T : X → X) (x : X) (ε : ℝ) : bowenBall T 1 x ε = Metric.ball x ε := by
  ext y
  simp [Metric.mem_ball, dist_comm]

@[simp]
theorem closedBowenBall_one (T : X → X) (x : X) (ε : ℝ) :
    closedBowenBall T 1 x ε = Metric.closedBall x ε := by
  ext y
  simp [Metric.mem_closedBall, dist_comm]

theorem bowenBall_succ (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T (n + 1) x ε = Metric.ball x ε ∩ T ⁻¹' bowenBall T n (T x) ε := by
  ext y
  simp only [mem_bowenBall_iff, mem_inter_iff, Metric.mem_ball, mem_preimage, dist_comm]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos n), fun k hk ↦ ?_⟩
    simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨h0, hn⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k => simpa [Function.iterate_succ_apply] using hn k (Nat.succ_lt_succ_iff.1 hk)

theorem closedBowenBall_succ (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    closedBowenBall T (n + 1) x ε =
      Metric.closedBall x ε ∩ T ⁻¹' closedBowenBall T n (T x) ε := by
  ext y
  simp only [mem_closedBowenBall_iff, mem_inter_iff, Metric.mem_closedBall, mem_preimage, dist_comm]
  constructor
  · intro h
    refine ⟨by simpa using h 0 (Nat.succ_pos n), fun k hk ↦ ?_⟩
    simpa [Function.iterate_succ_apply] using h (k + 1) (Nat.succ_lt_succ hk)
  · rintro ⟨h0, hn⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k => simpa [Function.iterate_succ_apply] using hn k (Nat.succ_lt_succ_iff.1 hk)

theorem self_mem_bowenBall {T : X → X} {n : ℕ} {x : X} {ε : ℝ} (hε : 0 < ε) :
    x ∈ bowenBall T n x ε :=
  fun _ _ ↦ by simpa using hε

theorem self_mem_closedBowenBall {T : X → X} {n : ℕ} {x : X} {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ closedBowenBall T n x ε :=
  fun _ _ ↦ by simpa using hε

theorem bowenBall_subset_closedBowenBall (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    bowenBall T n x ε ⊆ closedBowenBall T n x ε := by
  intro _ h k hk
  exact (mem_bowenBall_iff.1 h k hk).le

@[gcongr]
theorem bowenBall_mono_radius (T : X → X) (n : ℕ) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    bowenBall T n x ε₁ ⊆ bowenBall T n x ε₂ := by
  intro _ h k hk
  exact (mem_bowenBall_iff.1 h k hk).trans_le hε

@[gcongr]
theorem bowenBall_anti_time (T : X → X) {m n : ℕ} (hmn : m ≤ n) (x : X) (ε : ℝ) :
    bowenBall T n x ε ⊆ bowenBall T m x ε := by
  intro _ h k hk
  exact mem_bowenBall_iff.1 h k (hk.trans_le hmn)

@[gcongr]
theorem closedBowenBall_mono_radius (T : X → X) (n : ℕ) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    closedBowenBall T n x ε₁ ⊆ closedBowenBall T n x ε₂ := by
  intro _ h k hk
  exact (mem_closedBowenBall_iff.1 h k hk).trans hε

@[gcongr]
theorem closedBowenBall_anti_time (T : X → X) {m n : ℕ} (hmn : m ≤ n) (x : X) (ε : ℝ) :
    closedBowenBall T n x ε ⊆ closedBowenBall T m x ε := by
  intro _ h k hk
  exact mem_closedBowenBall_iff.1 h k (hk.trans_le hmn)

/-- `T` maps `bowenBall T (n + 1) x ε` into `bowenBall T n (T x) ε`. -/
theorem mapsTo_bowenBall_succ (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    MapsTo T (bowenBall T (n + 1) x ε) (bowenBall T n (T x) ε) := by
  rw [bowenBall_succ]
  exact fun _ hy ↦ hy.2

/-- `T` maps `closedBowenBall T (n + 1) x ε` into `closedBowenBall T n (T x) ε`. -/
theorem mapsTo_closedBowenBall_succ (T : X → X) (n : ℕ) (x : X) (ε : ℝ) :
    MapsTo T (closedBowenBall T (n + 1) x ε) (closedBowenBall T n (T x) ε) := by
  rw [closedBowenBall_succ]
  exact fun _ hy ↦ hy.2

/-- A `LipschitzWith L` semiconjugacy with `0 < L` carries `(n, ε)`-Bowen balls into
`(n, L * ε)`-Bowen balls. The positivity hypothesis `0 < (L : ℝ)` is needed because a constant
map has `L = 0` while `bowenBall T 1 (h x) 0 = ∅`. -/
theorem _root_.Function.Semiconj.mapsTo_bowenBall_of_lipschitzWith {Y : Type*} [PseudoMetricSpace Y]
    {S : X → X} {T : Y → Y} {h : X → Y} (hconj : Function.Semiconj h S T) {L : ℝ≥0}
    (hL : 0 < (L : ℝ)) (hLip : LipschitzWith L h) (n : ℕ) (x : X) (ε : ℝ) :
    MapsTo h (bowenBall S n x ε) (bowenBall T n (h x) (L * ε)) := by
  intro y hy k hk
  rw [← (hconj.iterate_right k).eq, ← (hconj.iterate_right k).eq]
  exact (hLip.dist_le_mul _ _).trans_lt (mul_lt_mul_of_pos_left (hy k hk) hL)

/-- A `LipschitzWith L` semiconjugacy carries closed `(n, ε)`-Bowen balls into closed
`(n, L * ε)`-Bowen balls. -/
theorem _root_.Function.Semiconj.mapsTo_closedBowenBall_of_lipschitzWith {Y : Type*}
    [PseudoMetricSpace Y] {S : X → X} {T : Y → Y} {h : X → Y} (hconj : Function.Semiconj h S T)
    {L : ℝ≥0} (hLip : LipschitzWith L h) (n : ℕ) (x : X) (ε : ℝ) :
    MapsTo h (closedBowenBall S n x ε) (closedBowenBall T n (h x) (L * ε)) := by
  intro y hy k hk
  rw [← (hconj.iterate_right k).eq, ← (hconj.iterate_right k).eq]
  exact (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hy k hk) L.coe_nonneg)

/-- Open `(n, ε)`-Bowen balls of a continuous map are open. -/
theorem isOpen_bowenBall {T : X → X} (hT : Continuous T) (n : ℕ) (x : X) (ε : ℝ) :
    IsOpen (bowenBall T n x ε) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [bowenBall_succ]
    exact Metric.isOpen_ball.inter ((ih (T x)).preimage hT)

/-- Closed `(n, ε)`-Bowen balls of a continuous map are closed. -/
theorem isClosed_closedBowenBall {T : X → X} (hT : Continuous T) (n : ℕ) (x : X) (ε : ℝ) :
    IsClosed (closedBowenBall T n x ε) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [closedBowenBall_succ]
    exact Metric.isClosed_closedBall.inter ((ih (T x)).preimage hT)

/-- Closed `(n, ε)`-Bowen balls of a continuous map on a compact space are compact. -/
theorem isCompact_closedBowenBall [CompactSpace X] {T : X → X} (hT : Continuous T) (n : ℕ)
    (x : X) (ε : ℝ) : IsCompact (closedBowenBall T n x ε) :=
  (isClosed_closedBowenBall hT n x ε).isCompact

/-- For an isometry and `n > 0`, open Bowen balls equal ordinary metric balls. -/
theorem _root_.Isometry.bowenBall_eq {T : X → X} (hT : Isometry T) {n : ℕ} (hn : 0 < n) (x : X)
    (ε : ℝ) : bowenBall T n x ε = Metric.ball x ε := by
  ext y
  refine ⟨fun h ↦ by simpa [dist_comm] using mem_bowenBall_iff.1 h 0 hn, fun hy k _ ↦ ?_⟩
  rw [(hT.iterate k).dist_eq, dist_comm]
  exact hy

/-- For an isometry and `n > 0`, closed Bowen balls equal ordinary closed metric balls. -/
theorem _root_.Isometry.closedBowenBall_eq {T : X → X} (hT : Isometry T) {n : ℕ} (hn : 0 < n)
    (x : X) (ε : ℝ) : closedBowenBall T n x ε = Metric.closedBall x ε := by
  ext y
  refine ⟨fun h ↦ by simpa [dist_comm] using mem_closedBowenBall_iff.1 h 0 hn, fun hy k _ ↦ ?_⟩
  rw [(hT.iterate k).dist_eq, dist_comm]
  exact hy

end BowenBall

section TwoSided

variable {X : Type*} [PseudoMetricSpace X]

/-- The two-sided set `Γ_ε(x)` of a permutation `T`: all points whose full `ℤ`-orbit stays
within distance `ε` of that of `x`. -/
def twoSidedBowenSet (T : Equiv.Perm X) (x : X) (ε : ℝ) : Set X :=
  {y | ∀ k : ℤ, dist ((T ^ k) x) ((T ^ k) y) ≤ ε}

/-- Membership characterization for `TauCeti.twoSidedBowenSet`. -/
@[simp]
theorem mem_twoSidedBowenSet_iff {T : Equiv.Perm X} {x y : X} {ε : ℝ} :
    y ∈ twoSidedBowenSet T x ε ↔ ∀ k : ℤ, dist ((T ^ k) x) ((T ^ k) y) ≤ ε :=
  (Iff.rfl)

theorem self_mem_twoSidedBowenSet (T : Equiv.Perm X) (x : X) {ε : ℝ} (hε : 0 ≤ ε) :
    x ∈ twoSidedBowenSet T x ε :=
  fun _ ↦ by simpa using hε

@[gcongr]
theorem twoSidedBowenSet_mono_radius (T : Equiv.Perm X) (x : X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    twoSidedBowenSet T x ε₁ ⊆ twoSidedBowenSet T x ε₂ := by
  intro _ h k
  exact (mem_twoSidedBowenSet_iff.1 h k).trans hε

/-- For an isometric permutation, the two-sided set `Γ_ε(x)` equals `Metric.closedBall x ε`. -/
theorem _root_.Isometry.twoSidedBowenSet_eq {T : Equiv.Perm X} (hT : Isometry T) (x : X)
    (ε : ℝ) : twoSidedBowenSet T x ε = Metric.closedBall x ε := by
  ext y
  refine ⟨fun h ↦ by simpa [dist_comm] using mem_twoSidedBowenSet_iff.1 h 0, fun hy k ↦ ?_⟩
  rw [(hT.zpow k).dist_eq, dist_comm]
  exact hy

/-- A `LipschitzWith L` semiconjugacy between permutations carries two-sided sets into
`L * ε`-scaled two-sided sets. -/
theorem _root_.Function.Semiconj.mapsTo_twoSidedBowenSet_of_lipschitzWith {Y : Type*}
    [PseudoMetricSpace Y] {S : Equiv.Perm X} {T : Equiv.Perm Y} {h : X → Y}
    (hconj : Function.Semiconj h S T) {L : ℝ≥0} (hLip : LipschitzWith L h) (x : X) (ε : ℝ) :
    MapsTo h (twoSidedBowenSet S x ε) (twoSidedBowenSet T (h x) (L * ε)) := by
  intro y hy k
  rw [← (hconj.perm_zpow_right k).eq, ← (hconj.perm_zpow_right k).eq]
  exact (hLip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hy k) L.coe_nonneg)

/-- `twoSidedBowenSet T x ε` is the intersection over `n : ℕ` of the preimages under
`T ^ (-(n : ℤ))` of the closed `(2 * n + 1)`-Bowen ball around `(T ^ (-(n : ℤ))) x`. -/
theorem twoSidedBowenSet_eq_iInter_preimage_closedBowenBall (T : Equiv.Perm X) (x : X) (ε : ℝ) :
    twoSidedBowenSet T x ε =
      ⋂ n : ℕ, (T ^ (-(n : ℤ))) ⁻¹' closedBowenBall T (2 * n + 1) ((T ^ (-(n : ℤ))) x) ε := by
  ext y
  simp only [mem_twoSidedBowenSet_iff, mem_iInter, mem_preimage, mem_closedBowenBall_iff]
  constructor
  · intro h n k _
    rw [Equiv.Perm.iterate_eq_pow]
    simp only [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
    exact h _
  · intro h k
    have hk : (k + k.natAbs).toNat < 2 * k.natAbs + 1 := by omega
    have hspec := h k.natAbs (k + k.natAbs).toNat hk
    rw [Equiv.Perm.iterate_eq_pow] at hspec
    simp only [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] at hspec
    have hidx : ((k + k.natAbs).toNat : ℤ) + -(k.natAbs : ℤ) = k := by omega
    rwa [hidx] at hspec

/-- `twoSidedBowenSet T x ε` is the intersection over `n : ℕ` of
`(T ^ (n : ℤ)) '' closedBowenBall T (2 * n + 1) ((T ^ (-(n : ℤ))) x) ε`, where `y` lies in the
`n`-th set iff the orbits of `x` and `y` stay `ε`-close at times `-n, ..., n`. -/
theorem twoSidedBowenSet_eq_iInter_image_closedBowenBall (T : Equiv.Perm X) (x : X) (ε : ℝ) :
    twoSidedBowenSet T x ε =
      ⋂ n : ℕ, (T ^ (n : ℤ)) '' closedBowenBall T (2 * n + 1) ((T ^ (-(n : ℤ))) x) ε := by
  rw [twoSidedBowenSet_eq_iInter_preimage_closedBowenBall]
  refine iInter_congr fun n ↦ ?_
  ext y
  simp only [mem_preimage, mem_image]
  constructor
  · intro hy
    refine ⟨(T ^ (-(n : ℤ))) y, hy, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
  · rintro ⟨z, hz, rfl⟩
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact hz

/-- Two-sided sets of a permutation with continuous forward and inverse maps are closed. -/
theorem isClosed_twoSidedBowenSet {T : Equiv.Perm X} (hT : Continuous T) (hT' : Continuous T.symm)
    (x : X) (ε : ℝ) : IsClosed (twoSidedBowenSet T x ε) := by
  rw [twoSidedBowenSet_eq_iInter_preimage_closedBowenBall]
  refine isClosed_iInter fun n ↦ ?_
  refine (isClosed_closedBowenBall hT _ _ _).preimage ?_
  simpa only [Homeomorph.coe_zpow] using ((⟨T, hT, hT'⟩ : X ≃ₜ X) ^ (-(n : ℤ))).continuous

/-- Two-sided sets on a compact space for a bicontinuous permutation are compact. -/
theorem isCompact_twoSidedBowenSet [CompactSpace X] {T : Equiv.Perm X} (hT : Continuous T)
    (hT' : Continuous T.symm) (x : X) (ε : ℝ) : IsCompact (twoSidedBowenSet T x ε) :=
  (isClosed_twoSidedBowenSet hT hT' x ε).isCompact

end TwoSided

end TauCeti

namespace Homeomorph

open TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- For a homeomorphism `T`, `twoSidedBowenSet T.toEquiv x ε` is the intersection over `n : ℕ` of
`(T ^ (n : ℤ)) '' closedBowenBall T (2 * n + 1) ((T ^ (-(n : ℤ))) x) ε`. -/
theorem twoSidedBowenSet_eq_iInter_image_closedBowenBall (T : X ≃ₜ X) (x : X) (ε : ℝ) :
    twoSidedBowenSet T.toEquiv x ε =
      ⋂ n : ℕ, (T ^ (n : ℤ)) '' closedBowenBall T (2 * n + 1) ((T ^ (-(n : ℤ))) x) ε := by
  simpa only [Homeomorph.coe_zpow, Homeomorph.coe_toEquiv] using
    TauCeti.twoSidedBowenSet_eq_iInter_image_closedBowenBall T.toEquiv x ε

/-- Two-sided sets of a homeomorphism are closed. -/
theorem isClosed_twoSidedBowenSet (T : X ≃ₜ X) (x : X) (ε : ℝ) :
    IsClosed (twoSidedBowenSet T.toEquiv x ε) :=
  TauCeti.isClosed_twoSidedBowenSet T.continuous T.symm.continuous x ε

/-- Two-sided sets of a homeomorphism on a compact space are compact. -/
theorem isCompact_twoSidedBowenSet [CompactSpace X] (T : X ≃ₜ X) (x : X) (ε : ℝ) :
    IsCompact (twoSidedBowenSet T.toEquiv x ε) :=
  (T.isClosed_twoSidedBowenSet x ε).isCompact

end Homeomorph
