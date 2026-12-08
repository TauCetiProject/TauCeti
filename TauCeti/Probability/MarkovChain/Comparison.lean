/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Algebra.Order.BigOperators.Ring.List
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Comparison of Dirichlet forms by paths

A path follows directed transitions of positive conductance. A flow assigns finitely supported,
nonnegative weights of total mass one to paths for every charged transition of the target kernel.
Its load counts every passage through an edge, including repeated passages, multiplied by the
number of transitions in the path. Singleton paths have length zero.

The definitions require no Markov, stationarity, reversibility, or probability hypotheses.

## References

* M. Dyer, L. A. Goldberg, M. Jerrum and R. Martin, *Markov chain comparison*, Probability
  Surveys 3 (2006), 89–111, Section 2.1 and Theorem 1: the multiplicity-weighted path comparison.
* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, 2017, Theorem 13.20 and Corollary 13.23: deterministic and randomized paths.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S]

/-- A list joining `x` to `y` whose consecutive transitions have positive conductance. -/
@[expose]
def IsChainPath (κ : Kernel S S) (π : Measure S) (x y : S) (l : List S) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧
    l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v})

/-- A finitely supported probability distribution on admissible paths for each charged target
transition. No condition is imposed on pairs of zero target conductance. -/
@[expose]
def IsPathFlow (κ : Kernel S S) (π : Measure S) (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) : Prop :=
  ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
    (∀ l ∈ (ν x y).support, IsChainPath κ π x y l ∧ 0 ≤ ν x y l) ∧
      (ν x y).sum (fun _ r => r) = 1

/-- The length-weighted load of a directed edge, counting repeated passages with multiplicity.
The source kernel is not needed to define the load. -/
@[expose]
noncomputable def edgeLoad [Fintype S] (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (z w : S) : ℝ := by
  classical
  exact ∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
    (ν x y).sum (fun l r =>
      r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ))

omit [MeasurableSpace S] in
private theorem sub_sq_le_path_sum {ν : List S →₀ ℝ} (f : S → ℝ) {x y : S}
    (hpaths : ∀ l ∈ ν.support, l.head? = some x ∧ l.getLast? = some y ∧ 0 ≤ ν l)
    (hmass : ν.sum (fun _ r => r) = 1) :
    (f y - f x) ^ 2 ≤ ν.sum (fun l r => r * (l.consecutivePairs.length : ℝ) *
      (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum) := by
  classical
  calc
    (f y - f x) ^ 2 = ν.sum (fun _ r => r * (f y - f x) ^ 2) := by
      rw [← Finsupp.sum_mul, hmass, one_mul]
    _ ≤ _ := Finsupp.sum_le_sum fun l hl => by
      obtain ⟨hfirst, hlast, hr⟩ := hpaths l hl
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (List.sub_sq_le_length_consecutivePairs_mul_sum f hfirst hlast) hr

private theorem chain_conductance_pos {κ : Kernel S S} {π : Measure S}
    {z w : S} {l : List S}
    (hl : l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}))
    (he : (z, w) ∈ l.consecutivePairs) : 0 < π.real {z} * (κ z).real {w} := by
  have h : ∀ t : List S,
      t.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}) →
      (z, w) ∈ t.consecutivePairs → 0 < π.real {z} * (κ z).real {w} := by
    intro t
    induction t with
    | nil => simp [List.consecutivePairs]
    | cons a t ih =>
      intro hc he
      cases t with
      | nil => simp [List.consecutivePairs] at he
      | cons b t =>
        change (z, w) ∈ (a, b) :: (b :: t).consecutivePairs at he
        rcases List.mem_cons.mp he with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          exact hc.rel
        · exact ih hc.tail he
  exact h l hl he

section Finite

variable [Fintype S]

/-- Nonnegative supported weights on charged target pairs give nonnegative edge load.
Endpoints, admissibility and total mass are unrestricted. -/
theorem edgeLoad_nonneg {κ' : Kernel S S} {π' : Measure S}
    {ν : S → S → List S →₀ ℝ}
    (hnonneg : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, 0 ≤ ν x y l) (z w : S) :
    0 ≤ edgeLoad κ' π' ν z w := by
  classical
  unfold edgeLoad
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases hxy : π'.real {x} * (κ' x).real {y} = 0
  · simp [hxy]
  · have hpos : 0 < π'.real {x} * (κ' x).real {y} :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    apply mul_nonneg hpos.le
    exact Finsupp.sum_nonneg fun l hl => mul_nonneg
      (mul_nonneg (hnonneg x y hpos l hl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The load vanishes away from the source edges, even if flow data on uncharged target pairs
are arbitrary. Neither endpoints, nonnegative weights nor total mass are required. -/
theorem edgeLoad_eq_zero_of_isChain {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ}
    (hchain : ∀ x y, 0 < π'.real {x} * (κ' x).real {y} →
      ∀ l ∈ (ν x y).support, l.IsChain (fun u v => 0 < π.real {u} * (κ u).real {v}))
    {z w : S}
    (hzw : π.real {z} * (κ z).real {w} = 0) : edgeLoad κ' π' ν z w = 0 := by
  classical
  unfold edgeLoad
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hxy : π'.real {x} * (κ' x).real {y} = 0
  · simp [hxy]
  · have hpos : 0 < π'.real {x} * (κ' x).real {y} :=
      lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    have hsum : (ν x y).sum (fun l r =>
        r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      have hnot : (z, w) ∉ l.consecutivePairs := fun he => by
        have h := chain_conductance_pos (hchain x y hpos l hl) he
        simp only [hzw, lt_self_iff_false] at h
      simp [List.count_eq_zero_of_not_mem hnot]
    rw [hsum, mul_zero]

omit [MeasurableSpace S] in
private theorem sum_consecutivePairs_eq [DecidableEq S] (f : S → ℝ) (l : List S) :
    (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum =
      ∑ z, ∑ w, (l.consecutivePairs.count (z, w) : ℝ) * (f w - f z) ^ 2 := by
  classical
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  calc
    _ = ∑ e : S × S, (l.consecutivePairs.count e : ℝ) * (f e.2 - f e.1) ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro e _ he
      rw [List.mem_toFinset] at he
      simp [List.count_eq_zero_of_not_mem he]
    _ = _ := by rw [Fintype.sum_prod_type]

private theorem sum_path_energy_eq (κ' : Kernel S S) (π' : Measure S)
    (ν : S → S → List S →₀ ℝ) (f : S → ℝ) :
    (∑ x, ∑ y, π'.real {x} * (κ' x).real {y} *
      (ν x y).sum (fun l r => r * (l.consecutivePairs.length : ℝ) *
        (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum)) =
      ∑ z, ∑ w, (f w - f z) ^ 2 * edgeLoad κ' π' ν z w := by
  classical
  have hxy (x y : S) :
      π'.real {x} * (κ' x).real {y} *
        (ν x y).sum (fun l r => r * (l.consecutivePairs.length : ℝ) *
          (l.consecutivePairs.map (fun e => (f e.2 - f e.1) ^ 2)).sum) =
      ∑ z, ∑ w, (f w - f z) ^ 2 * (π'.real {x} * (κ' x).real {y} *
        (ν x y).sum (fun l r =>
          r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ))) := by
    simp_rw [sum_consecutivePairs_eq, Finset.mul_sum,
      (Finsupp.sum_finsetSum_comm (N := ℝ)), Finsupp.mul_sum]
    simp_rw [Finset.mul_sum, Finsupp.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro w _
    apply Finsupp.sum_congr
    intro l _
    ring
  -- Swap the two finite pairs of state indices; the path index remains its finite support.
  simp_rw [hxy]
  let F (x y z w : S) : ℝ := (f w - f z) ^ 2 * (π'.real {x} * (κ' x).real {y} *
    (ν x y).sum (fun l r =>
      r * (l.consecutivePairs.count (z, w) : ℝ) * (l.consecutivePairs.length : ℝ)))
  calc
    (∑ x, ∑ y, ∑ z, ∑ w, F x y z w) = ∑ x, ∑ z, ∑ y, ∑ w, F x y z w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ y, ∑ w, F x y z w := Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ w, ∑ y, F x y z w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z, ∑ w, ∑ x, ∑ y, F x y z w :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp only [F, edgeLoad, Finset.mul_sum]

/-- **Comparison by paths.** An admissible flow whose load is at most `B` times each positive
source conductance between distinct states bounds the target Dirichlet form by `B` times the
source form. This holds for arbitrary kernels and measures and for every real `B`, including
degenerate negative bounds. -/
theorem dirichletForm_le_of_edgeLoad_le {κ κ' : Kernel S S} {π π' : Measure S}
    {ν : S → S → List S →₀ ℝ} (hν : IsPathFlow κ π κ' π' ν) {B : ℝ}
    (hB : ∀ z w, z ≠ w → 0 < π.real {z} * (κ z).real {w} →
      edgeLoad κ' π' ν z w ≤ B * (π.real {z} * (κ z).real {w})) (f : S → ℝ) :
    κ'.dirichletForm π' f ≤ B * κ.dirichletForm π f := by
  classical
  have hbound (z w : S) (hne : z ≠ w) : edgeLoad κ' π' ν z w ≤
      B * (π.real {z} * (κ z).real {w}) := by
    by_cases hzw : π.real {z} * (κ z).real {w} = 0
    · rw [edgeLoad_eq_zero_of_isChain
        (fun x y hxy l hl => ((hν x y hxy).1 l hl).1.2.2) hzw, hzw, mul_zero]
    · exact hB z w hne (lt_of_le_of_ne (by positivity) (Ne.symm hzw))
  have hroute : (∑ x, ∑ y, π'.real {x} * (κ' x).real {y} * (f y - f x) ^ 2) ≤
      ∑ z, ∑ w, (f w - f z) ^ 2 * edgeLoad κ' π' ν z w := by
    rw [← sum_path_energy_eq]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : π'.real {x} * (κ' x).real {y} = 0
    · simp [hxy]
    · have hpos : 0 < π'.real {x} * (κ' x).real {y} :=
        lt_of_le_of_ne (by positivity) (Ne.symm hxy)
      obtain ⟨hpaths, hmass⟩ := hν x y hpos
      have hpathbound := sub_sq_le_path_sum f
        (fun l hl => ⟨(hpaths l hl).1.1, (hpaths l hl).1.2.1, (hpaths l hl).2⟩) hmass
      exact mul_le_mul_of_nonneg_left hpathbound hpos.le
  have henergy (κ₀ : Kernel S S) (π₀ : Measure S) :
      (∑ x, ∑ y, π₀.real {x} * (κ₀ x).real {y} * (f y - f x) ^ 2) =
        2 * κ₀.dirichletForm π₀ f := by
    calc
      _ = ∑ x, ∑ y, (f x - f y) ^ 2 * π₀.real {x} * (κ₀ x).real {y} := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        ring
      _ = _ := by rw [dirichletForm_def]; ring
  have hload : (∑ z, ∑ w, (f w - f z) ^ 2 * edgeLoad κ' π' ν z w) ≤
      B * (∑ z, ∑ w, π.real {z} * (κ z).real {w} * (f w - f z) ^ 2) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
    by_cases heq : z = w
    · simp [heq]
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left (hbound z w heq) (sq_nonneg (f w - f z))
  have h := hroute.trans hload
  rw [henergy κ' π', henergy κ π] at h
  nlinarith

end Finite

end ProbabilityTheory.Kernel
