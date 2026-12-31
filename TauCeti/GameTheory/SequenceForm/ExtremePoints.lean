/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.GameTheory.SequenceForm
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.MinkowskiCaratheodory

/-!
# Pure strategies are the vertices of the sequence-form polytope

A pure strategy in a tree-form decision process plays one fixed action `a j` at each decision point
`j`. Its sequence form is the `0`-`1` vector that marks the sequences the strategy can play.

This file shows that the extreme points of the sequence-form polytope
`TauCeti.sequenceFormPolytope` are its points with values in `{0, 1}`, and that for finitely many
decision points the polytope is their convex hull. Action sets may be empty here. If every decision
point has an action, these points are the sequence forms of the pure strategies. So, for finitely
many decision points that each have an action, the sequence form of every behavioral strategy is a
convex combination of sequence forms of pure strategies. If some decision point has no action,
there are no pure strategies, but the polytope may still have extreme points.

Pure strategies that differ only at decision points that they do not reach have the same sequence
form, so there may be fewer vertices than pure strategies.

## Main results

The decision process is a forest, as in `TauCeti.GameTheory.SequenceForm`.

* `TauCeti.mem_extremePoints_sequenceFormPolytope_iff`: the extreme points of the sequence-form
  polytope are its points with values in `{0, 1}`.
* `TauCeti.mem_extremePoints_sequenceFormPolytope_iff_exists_isSequenceForm`: if every decision
  point has an action, they are the sequence forms of the pure strategies.
* `TauCeti.convexHull_setOf_zero_or_one_sequenceFormPolytope`: for finitely many decision points,
  the polytope is the convex hull of its points with values in `{0, 1}`.
* `TauCeti.convexHull_setOf_isSequenceForm_single`: for finitely many decision points, each with an
  action, the polytope is the convex hull of the sequence forms of the pure strategies.

## References

* D. Koller, N. Megiddo and B. von Stengel, *Fast algorithms for finding randomized strategies
  in game trees*, STOC 1994, 750–759.
* B. von Stengel, *Efficient computation of behavior strategies*, Games Econom. Behav. **14**
  (1996), 220–246.
-/

public section

open Finset

namespace TauCeti

variable {J : Type*} {A : J → Type*} {parent : J → Option (Σ j, A j)} {ρ : J → ℕ}

/-- For a forest, a function `t` of the actions at a decision point `j` extends to the sequences:
`d s` is `t a` if the sequence `s` plays `a` at `j`, and `0` if `s` does not pass through `j`. -/
private theorem exists_tilt (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) (j : J)
    (t : A j → ℝ) : ∃ d : Option (Σ j, A j) → ℝ, d none = 0 ∧ d (parent j) = 0 ∧
      (∀ a, d (some ⟨j, a⟩) = t a) ∧ ∀ j' ≠ j, ∀ a, d (some ⟨j', a⟩) = d (parent j') := by
  classical
  -- `1 + d` is the sequence form of the weights `1 + t` at `j` and `1` elsewhere.
  obtain ⟨m, hm⟩ := exists_isSequenceForm hρ (Function.update (fun _ _ ↦ 1) j (1 + t))
  have hne {j' : J} (hj : j' ≠ j) (a : A j') : m (some ⟨j', a⟩) = m (parent j') := by
    simp [hm.apply_some, hj]
  have hbefore (s : Option (Σ j, A j)) : (∀ j' a, s = some ⟨j', a⟩ → ρ j' < ρ j) → m s = 1 := by
    refine sequence_induction hρ (fun _ ↦ hm.apply_none) (fun j' a ih h ↦ ?_) s
    have hj := h j' a rfl
    rw [hne (by rintro rfl; exact hj.false)]
    exact ih fun k b hk ↦ (hρ j' k b hk).trans hj
  have hj : m (parent j) = 1 := hbefore _ fun j' a h ↦ hρ j j' a h
  exact ⟨fun s ↦ m s - 1, by simp [hm.apply_none], by simp [hj],
    fun a ↦ by simp [hm.apply_some, hj], fun j' h a ↦ by simp [hne h]⟩

variable [∀ j, Fintype (A j)]

/-- Reweighting a point `x` of the polytope by `1 + d` gives a point of the polytope, when `d ≥ -1`
only depends on the action played at `j` and has `x`-mean `0` there. -/
private theorem add_mul_mem_sequenceFormPolytope {x d : Option (Σ j, A j) → ℝ}
    (hx : x ∈ sequenceFormPolytope parent) {j : J} (hnone : d none = 0) (hj : d (parent j) = 0)
    (hsum : ∑ a, x (some ⟨j, a⟩) * d (some ⟨j, a⟩) = 0)
    (hne : ∀ j' ≠ j, ∀ a, d (some ⟨j', a⟩) = d (parent j')) (hd : ∀ s, -1 ≤ d s) :
    x + x * d ∈ sequenceFormPolytope parent := by
  obtain ⟨hx1, hx0, hxsum⟩ := mem_sequenceFormPolytope.1 hx
  refine mem_sequenceFormPolytope.2 ⟨by simp [hx1, hnone], fun s ↦ ?_, fun j' ↦ ?_⟩
  · have := mul_nonneg (hx0 s) (neg_le_iff_add_nonneg'.1 (hd s))
    simpa [mul_add] using this
  · simp only [Pi.add_apply, Pi.mul_apply, sum_add_distrib, hxsum]
    obtain rfl | h := eq_or_ne j' j
    · rw [hsum, hj, mul_zero]
    · simp_rw [hne j' h, ← sum_mul, hxsum]

/-- An extreme point of the sequence-form polytope does not randomize: it gives each action at a
decision point `j` either nothing or the whole weight of the sequence leading to `j`. -/
private theorem eq_zero_or_eq_apply_parent_of_mem_extremePoints
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) {x : Option (Σ j, A j) → ℝ}
    (hx : x ∈ (sequenceFormPolytope parent).extremePoints ℝ) (j : J) (a : A j) :
    x (some ⟨j, a⟩) = 0 ∨ x (some ⟨j, a⟩) = x (parent j) := by
  classical
  obtain ⟨hxQ, hext⟩ :=
    (convex_sequenceFormPolytope parent).mem_extremePoints_iff_forall_add_sub.1 hx
  obtain ⟨-, hx0, hxsum⟩ := mem_sequenceFormPolytope.1 hxQ
  set u := x (parent j) with hu
  set v := x (some ⟨j, a⟩) with hv
  have hvu : v ≤ u := (single_le_sum (f := fun a ↦ x (some ⟨j, a⟩))
    (fun a _ ↦ hx0 _) (mem_univ a)).trans_eq (hxsum j)
  by_contra! h
  have hv0 : 0 < v := (hx0 _).lt_of_ne' h.1
  have hvu' : v < u := hvu.lt_of_ne h.2
  have hu0 : 0 < u := hv0.trans hvu'
  -- Tilt the play at `j` towards `a`, by a function of the actions with mean `0`.
  let t : A j → ℝ := fun a' ↦ (Pi.single a 1 : A j → ℝ) a' - v / u
  obtain ⟨d, hd1, hdj, hdt, hdne⟩ := exists_tilt hρ j t
  have hvu0 : 0 < v / u := div_pos hv0 hu0
  have hvu1 : v / u < 1 := (div_lt_one hu0).2 hvu'
  have hdabs (s : Option (Σ j, A j)) : |d s| ≤ 1 := by
    refine sequence_induction hρ (by simp [hd1]) (fun j' a' h ↦ ?_) s
    obtain rfl | hj := eq_or_ne j' j
    · rw [hdt, abs_le]
      by_cases ha : a' = a
      · subst ha; simp only [t, Pi.single_eq_same]; constructor <;> linarith
      · simp only [t, Pi.single_eq_of_ne ha]; constructor <;> linarith
    · rwa [hdne j' hj]
  have hsum : ∑ a', x (some ⟨j, a'⟩) * d (some ⟨j, a'⟩) = 0 := by
    simp only [hdt, t, mul_sub, sum_sub_distrib, ← sum_mul, hxsum, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, ← hu, ← hv]
    rw [mul_div_cancel₀ _ hu0.ne', sub_self]
  have hzero := hext (x * d)
    (add_mul_mem_sequenceFormPolytope hxQ hd1 hdj hsum hdne fun s ↦ (abs_le.1 (hdabs s)).1) (by
      have := add_mul_mem_sequenceFormPolytope (d := -d) (j := j) hxQ (by simp [hd1])
        (by simp [hdj]) (by simpa using hsum) (fun j' h a ↦ by simp [hdne j' h])
        fun s ↦ neg_le_neg (abs_le.1 (hdabs s)).2
      rwa [mul_neg, ← sub_eq_add_neg] at this)
  have := congrFun hzero (some ⟨j, a⟩)
  simp only [Pi.mul_apply, hdt, t, Pi.single_eq_same, Pi.zero_apply] at this
  exact (mul_pos hv0 (sub_pos.2 hvu1)).ne' this

/-- **Vertices of the sequence-form polytope**: for a forest, the extreme points of the
sequence-form polytope are its points with values in `{0, 1}`. -/
theorem mem_extremePoints_sequenceFormPolytope_iff
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) {x : Option (Σ j, A j) → ℝ} :
    x ∈ (sequenceFormPolytope parent).extremePoints ℝ ↔
      x ∈ sequenceFormPolytope parent ∧ ∀ s, x s = 0 ∨ x s = 1 := by
  refine ⟨fun hx ↦ ⟨hx.1, fun s ↦ ?_⟩, fun ⟨hx, h01⟩ ↦ ?_⟩
  · refine sequence_induction hρ (.inr (mem_sequenceFormPolytope.1 hx.1).1) (fun j a h ↦ ?_) s
    rcases eq_zero_or_eq_apply_parent_of_mem_extremePoints hρ hx j a with h' | h'
    exacts [.inl h', h' ▸ h]
  · have hind : {s | x s = 1}.indicator (1 : Option (Σ j, A j) → ℝ) = x := by
      funext s
      rcases h01 s with h | h <;> simp [h]
    rw [← hind] at hx ⊢
    exact indicator_one_mem_extremePoints (sequenceFormPolytope_subset_Icc hρ) hx

/-- For a forest in which every decision point has an action, the extreme points of the
sequence-form polytope are the sequence forms of the pure strategies, which play one action `a j` at
each decision point `j`. -/
theorem mem_extremePoints_sequenceFormPolytope_iff_exists_isSequenceForm
    [∀ j, DecidableEq (A j)] [∀ j, Nonempty (A j)]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) {x : Option (Σ j, A j) → ℝ} :
    x ∈ (sequenceFormPolytope parent).extremePoints ℝ ↔
      ∃ a : ∀ j, A j, IsSequenceForm parent (fun j ↦ Pi.single (a j) 1) x := by
  refine ⟨fun hx ↦ ?_, fun ⟨a, ha⟩ ↦ (mem_extremePoints_sequenceFormPolytope_iff hρ).2
    ⟨ha.mem_sequenceFormPolytope hρ fun j ↦
        Convexity.StdSimplex.pi_single_mem_range_toFun_comp_weights (a j),
      ha.eq_zero_or_eq_one hρ fun j a' ↦ ?_⟩⟩
  · obtain ⟨hx1, hx0, hxsum⟩ := mem_sequenceFormPolytope.1 hx.1
    have key (j : J) : ∃ a : A j, ∀ a', x (some ⟨j, a'⟩) =
        x (parent j) * (Pi.single a 1 : A j → ℝ) a' := by
      by_cases h : ∃ a, x (some ⟨j, a⟩) ≠ 0
      · obtain ⟨a, ha⟩ := h
        have hap := (eq_zero_or_eq_apply_parent_of_mem_extremePoints hρ hx j a).resolve_left ha
        refine ⟨a, fun a' ↦ ?_⟩
        obtain rfl | hne := eq_or_ne a' a
        · simp [hap]
        · have := add_le_sum (f := fun a ↦ x (some ⟨j, a⟩)) (fun a _ ↦ hx0 _) (mem_univ a)
            (mem_univ a') hne.symm
          rw [hxsum, ← hap] at this
          simpa [hne] using le_antisymm (by linarith) (hx0 (some ⟨j, a'⟩))
      · push Not at h
        exact ⟨Classical.arbitrary _, fun a' ↦ by rw [← hxsum j]; simp [h]⟩
    choose a ha using key
    exact ⟨a, hx1, ha⟩
  · obtain rfl | h := eq_or_ne a' (a j) <;> simp [*]

/-- For a forest with finitely many decision points, the sequence-form polytope is the convex hull
of its points with values in `{0, 1}`. -/
theorem convexHull_setOf_zero_or_one_sequenceFormPolytope [Finite J]
    (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) :
    convexHull ℝ {x ∈ sequenceFormPolytope parent | ∀ s, x s = 0 ∨ x s = 1} =
      sequenceFormPolytope parent := by
  simp_rw [← mem_extremePoints_sequenceFormPolytope_iff hρ]
  exact (isCompact_sequenceFormPolytope hρ).convexHull_extremePoints
    (convex_sequenceFormPolytope parent)

/-- For a forest with finitely many decision points, each with an action, the sequence-form polytope
is the convex hull of the sequence forms of the pure strategies. -/
theorem convexHull_setOf_isSequenceForm_single [Finite J] [∀ j, DecidableEq (A j)]
    [∀ j, Nonempty (A j)] (hρ : ∀ j j' a, parent j = some ⟨j', a⟩ → ρ j' < ρ j) :
    convexHull ℝ {x | ∃ a : ∀ j, A j, IsSequenceForm parent (fun j ↦ Pi.single (a j) 1) x} =
      sequenceFormPolytope parent := by
  rw [← convexHull_setOf_zero_or_one_sequenceFormPolytope hρ]
  simp_rw [← mem_extremePoints_sequenceFormPolytope_iff_exists_isSequenceForm hρ,
    mem_extremePoints_sequenceFormPolytope_iff hρ]

/-! ### Examples -/

/-- A process with two consecutive decisions: after the action `true` at the first decision point
`false`, the player reaches the second decision point `true`. The pure strategies that play `false`
first never reach it, so they all have the same sequence form. -/
example (a : Bool → Bool) (ha : a false = false) :
    IsSequenceForm (A := fun _ : Bool ↦ Bool) (fun j ↦ bif j then some ⟨false, true⟩ else none)
      (fun j ↦ Pi.single (a j) 1) (fun s ↦ if s = none ∨ s = some ⟨false, false⟩ then 1 else 0) :=
  ⟨by simp, by simp [ha]⟩

/-- The process has to be a forest: for a decision point that follows its own action `true`, the
vector `(1; 1, 0)` lies in the polytope and has values in `{0, 1}`, but it is the midpoint of
`(1; 0, 0)` and `(1; 2, 0)`. -/
example : ∃ x ∈ sequenceFormPolytope (A := fun _ : Unit ↦ Bool) (fun _ ↦ some ⟨(), true⟩),
    (∀ s, x s = 0 ∨ x s = 1) ∧
      x ∉ (sequenceFormPolytope (A := fun _ : Unit ↦ Bool)
        (fun _ ↦ some ⟨(), true⟩)).extremePoints ℝ := by
  have hmem (r : ℝ) (hr : 0 ≤ r) :
      (fun s ↦ s.elim 1 fun s ↦ bif s.2 then r else 0) ∈
        sequenceFormPolytope (A := fun _ : Unit ↦ Bool) (fun _ ↦ some ⟨(), true⟩) := by
    simpa [Option.forall] using fun s : Σ _ : Unit, Bool ↦ by split_ifs <;> simp [hr]
  refine ⟨_, hmem 1 zero_le_one, by simp [Option.forall], fun h ↦ ?_⟩
  have := h.2 (hmem 0 le_rfl) (hmem 2 zero_le_two)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      funext s
      rcases s with _ | ⟨_, _ | _⟩ <;> norm_num⟩
  simpa using congrFun this (some ⟨(), true⟩)

end TauCeti
