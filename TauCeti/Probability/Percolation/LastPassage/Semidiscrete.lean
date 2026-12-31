/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.Percolation.LastPassage.Basic
public import TauCeti.Topology.MetricSpace.DirectedMetric
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Order.SuccPred.Iterate
import TauCeti.Probability.Percolation.LastPassage.Continuity
import TauCeti.Probability.Percolation.LastPassage.Recursion

/-!
# The semidiscrete last passage metric

Let `f` be a family of lines indexed by a discrete linear order `ι`, such as `ℕ`, `ℤ` or a set of
consecutive integers. The last passage value `f[(x, k) → (y, ℓ)]` from time `x` on line `k` to time
`y ≥ x` on line `ℓ ≤ k` is the largest total increment collected by a path that runs from time `x`
to time `y` and moves through the lines `k, k - 1, …, ℓ` in this order. This is
`TauCeti.LastPassage.semidiscreteValue`, with points of the semidiscrete plane written as pairs
`(time, line) : ℝ × ι`.

Extended by `⊥` to the pairs of points that no path joins, last passage across continuous lines is a
directed metric of negative sign on `ℝ × ι`, the semidiscrete metric. Its reverse triangle
inequality says that concatenating two paths gives a path.

## Main definitions

* `TauCeti.LastPassage.semidiscreteValue`: the last passage value between two points.
* `TauCeti.LastPassage.semidiscreteMetric`: its extension by `⊥` to all pairs of points.

## Main results

* `TauCeti.LastPassage.semidiscreteValue_add_semidiscreteValue_le`: the composition inequality.
* `TauCeti.LastPassage.isGreatest_semidiscreteValue_pred`: the recursion in the last line.
* `TauCeti.LastPassage.isGreatest_semidiscreteValue_add_semidiscreteValue`: sharp composition
  at a prescribed time.
* `TauCeti.LastPassage.isNegativeDirectedMetric_semidiscreteMetric`,
  `TauCeti.LastPassage.isNegativeDirectedMetric_semidiscreteMetric_subtype`: the semidiscrete
  metric is a directed metric of negative sign, for lines on `ℝ` and for lines on an interval.
* `TauCeti.LastPassage.abs_semidiscreteValue_sub_semidiscreteValue_le`: the value is Lipschitz in
  the lines.
* `TauCeti.LastPassage.continuous_semidiscreteValue`,
  `TauCeti.LastPassage.measurable_semidiscreteValue`,
  `TauCeti.LastPassage.measurable_semidiscreteValue_extend`: the value is jointly continuous in the
  lines and the times, and across random continuous lines, on `ℝ` or on an interval, it is a random
  variable.

## References

* D. Dauvergne and B. Virág, *The scaling limit of the longest increasing subsequence*,
  arXiv:2104.08210v4, Example 1.5.
* D. Dauvergne, *The 27 geodesic networks in the directed landscape*, Invent. Math. 242
  (2025), arXiv:2302.07802v2, equation (13).
* D. Dauvergne, J. Ortmann and B. Virág, *The directed landscape*, Acta Math. 229
  (2022), arXiv:1812.00309v7, §1.
-/

public section

open MeasureTheory Order Set

namespace TauCeti.LastPassage

variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [PredOrder ι]
  {f g : ι → ℝ → ℝ} {i j k l : ι} {x y z : ℝ}

/-- The last passage value `f[p → q]` across the lines `f` from the point `p = (x, k)`, at time `x`
on line `k`, to the point `q = (y, l)`: the last passage value from time `x` to time `y` across the
lines `k, pred k, …, l`. It is meant for `l ≤ k` and `x ≤ y`; see `semidiscreteMetric` for the
extension to all pairs of points. -/
noncomputable def semidiscreteValue (f : ι → ℝ → ℝ) (p q : ℝ × ι) : ℝ :=
  value (fun j : Fin ((Finset.Ioc q.2 p.2).card + 1) ↦ f (pred^[j] p.2)) p.1 q.1

/-- The semidiscrete last passage value is a last passage value across finitely many lines. -/
theorem semidiscreteValue_def (f : ι → ℝ → ℝ) (p q : ℝ × ι) :
    semidiscreteValue f p q =
      value (fun j : Fin ((Finset.Ioc q.2 p.2).card + 1) ↦ f (pred^[j] p.2)) p.1 q.1 := (rfl)

/-- The semidiscrete last passage value as a value across `n + 1` lines, for any expression `n` of
the number of steps between the two line indices. -/
theorem semidiscreteValue_eq_value {n : ℕ} {p q : ℝ × ι} (h : (Finset.Ioc q.2 p.2).card = n)
    (f : ι → ℝ → ℝ) :
    semidiscreteValue f p q = value (fun j : Fin (n + 1) ↦ f (pred^[j] p.2)) p.1 q.1 := by
  subst h
  exact semidiscreteValue_def f p q

/-- For `x ≤ y`, the last passage value on a single line is the increment of the line. -/
@[simp]
theorem semidiscreteValue_same_line (f : ι → ℝ → ℝ) (k : ι) (hxy : x ≤ y) :
    semidiscreteValue f (x, k) (y, k) = f k y - f k x := by
  rw [semidiscreteValue_eq_value (n := 0) (by simp)]
  simp [hxy]

/-- Between points at the same time the last passage value is zero. -/
@[simp]
theorem semidiscreteValue_same_time (f : ι → ℝ → ℝ) (x : ℝ) (k l : ι) :
    semidiscreteValue f (x, k) (x, l) = 0 := by
  rw [semidiscreteValue_def, value_self]

/-- The last passage value from a point to itself is zero. -/
@[simp]
theorem semidiscreteValue_self (f : ι → ℝ → ℝ) (p : ℝ × ι) : semidiscreteValue f p p = 0 :=
  semidiscreteValue_same_time f p.1 p.2 p.2

/-- When the end time comes before the start time the last passage value is zero by convention. -/
@[simp]
theorem semidiscreteValue_of_lt (f : ι → ℝ → ℝ) {p q : ℝ × ι} (h : q.1 < p.1) :
    semidiscreteValue f p q = 0 := by
  rw [semidiscreteValue_def, value_of_lt _ h]

/-- Adding a constant to each line preserves the last passage value. -/
@[simp]
theorem semidiscreteValue_add_const (f : ι → ℝ → ℝ) (c : ι → ℝ) (p q : ℝ × ι) :
    semidiscreteValue (fun i t ↦ f i t + c i) p q = semidiscreteValue f p q := by
  simp only [semidiscreteValue_def]
  exact value_add_const (fun j : Fin _ ↦ f (pred^[j] p.2)) (fun j ↦ c (pred^[j] p.2)) p.1 q.1

/-- For continuous lines and `x ≤ y`, the last passage value from line `k` to line `l` is at least
the increment of every line between them. -/
theorem sub_le_semidiscreteValue (hf : ∀ i ∈ Finset.Icc l k, ContinuousOn (f i) (Icc x y))
    (hxy : x ≤ y) (hi : i ∈ Finset.Icc l k) :
    f i y - f i x ≤ semidiscreteValue f (x, k) (y, l) := by
  obtain ⟨hli, hik⟩ := Finset.mem_Icc.1 hi
  rw [← image_pred_iterate_range (hli.trans hik)] at hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  rw [semidiscreteValue_def]
  exact sub_le_value (f := fun j : Fin _ ↦ f (pred^[j] k)) hxy
    (bddAbove_image_pathWeight fun j ↦
      hf _ (pred_iterate_mem_Icc (hli.trans hik) (Nat.le_of_lt_succ j.isLt)))
    ⟨j, Finset.mem_range.1 hj⟩

/-- **Composition of last passage values.** For continuous lines, going from `(x, k)` to `(z, l)`
through an intermediate point `(y, j)` with `x ≤ y ≤ z` and `l ≤ j ≤ k` cannot beat the last passage
value. -/
theorem semidiscreteValue_add_semidiscreteValue_le
    (hf : ∀ i ∈ Finset.Icc l k, ContinuousOn (f i) (Icc x z)) (hxy : x ≤ y) (hyz : y ≤ z)
    (hlj : l ≤ j) (hjk : j ≤ k) :
    semidiscreteValue f (x, k) (y, j) + semidiscreteValue f (y, j) (z, l) ≤
      semidiscreteValue f (x, k) (z, l) := by
  have hcard : (Finset.Ioc l k).card = (Finset.Ioc j k).card + (Finset.Ioc l j).card := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hlj hjk,
      Finset.card_union_of_disjoint (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
  have hiter (i : ℕ) : pred^[i] j = pred^[(Finset.Ioc j k).card + i] k := by
    rw [add_comm, Function.iterate_add_apply, pred_iterate_card_Ioc hjk]
  rw [semidiscreteValue_eq_value (p := (x, k)) (q := (z, l)) hcard, semidiscreteValue_def,
    semidiscreteValue_def]
  simp only [hiter]
  exact value_add_value_le (f := fun i ↦ f (pred^[i] k)) _ _ hxy hyz fun i hi ↦
    hf _ (pred_iterate_mem_Icc (hlj.trans hjk) (hi.trans_eq hcard.symm))

/-- **Recursion for last passage values.** For continuous lines, the last passage value from
`(x, k)` to time `y ≥ x` on the line below `l ≤ k` is the maximum over the time `w` of the last jump
of the value from `(x, k)` to `(w, l)` plus the increment of the last line from `w` to `y`. If there
is no line below `l`, the last line is `l` itself. -/
theorem isGreatest_semidiscreteValue_pred
    (hf : ∀ i ∈ Finset.Icc (pred l) k, ContinuousOn (f i) (Icc x y)) (hxy : x ≤ y) (hlk : l ≤ k) :
    IsGreatest ((fun w ↦ semidiscreteValue f (x, k) (w, l) + (f (pred l) y - f (pred l) w)) ''
      Icc x y) (semidiscreteValue f (x, k) (y, pred l)) := by
  by_cases hl : IsMin l
  · -- There is no line below `l`, and the maximum is attained at `w = y`.
    rw [hl.pred_eq] at hf ⊢
    refine ⟨⟨y, right_mem_Icc.2 hxy, by simp⟩, forall_mem_image.2 fun w hw ↦ ?_⟩
    simpa [hw.2] using semidiscreteValue_add_semidiscreteValue_le hf hw.1 hw.2 le_rfl hlk
  have hcard : (Finset.Ioc (pred l) k).card = (Finset.Ioc l k).card + 1 := by
    rw [← Finset.insert_Ioc_left_eq_Ioc_pred_of_not_isMin hlk hl,
      Finset.card_insert_of_notMem (by simp)]
  have h := isGreatest_value_succ
    (f := fun j : Fin ((Finset.Ioc l k).card + 2) ↦ f (pred^[j] k)) hxy fun j ↦
      hf _ (pred_iterate_mem_Icc ((pred_le l).trans hlk) (by omega))
  simp only [Fin.val_castSucc, Fin.val_last, Function.iterate_succ_apply',
    pred_iterate_card_Ioc hlk] at h
  rw [semidiscreteValue_eq_value hcard]
  simpa only [semidiscreteValue_def] using h

/-- The last passage value is the maximum sum of the two passage values obtained by splitting
at time `y` on any intermediate line. The split may also be at either endpoint. -/
theorem isGreatest_semidiscreteValue_add_semidiscreteValue
    (hf : ∀ i ∈ Finset.Icc l k, ContinuousOn (f i) (Icc x z))
    (hxy : x ≤ y) (hyz : y ≤ z) (hlk : l ≤ k) :
    IsGreatest ((fun j ↦ semidiscreteValue f (x, k) (y, j) +
      semidiscreteValue f (y, j) (z, l)) '' Icc l k) (semidiscreteValue f (x, k) (z, l)) := by
  refine ⟨?_, forall_mem_image.2 fun j hj ↦
    semidiscreteValue_add_semidiscreteValue_le hf hxy hyz hj.1 hj.2⟩
  -- Split on the final line if the last jump precedes y, otherwise split the prefix.
  induction hlk using Pred.rec generalizing z with
  | rfl =>
    exact ⟨k, left_mem_Icc.2 le_rfl, by simp [hxy, hyz, hxy.trans hyz]⟩
  | pred l hl ih =>
    obtain ⟨w, hw, he⟩ := (isGreatest_semidiscreteValue_pred hf (hxy.trans hyz) hl).1
    have hpl := pred_le l
    have hpk := hpl.trans hl
    rcases le_total w y with hwy | hyw
    · refine ⟨pred l, left_mem_Icc.2 hpk, le_antisymm
        (semidiscreteValue_add_semidiscreteValue_le hf hxy hyz le_rfl hpk) ?_⟩
      have h := (isGreatest_semidiscreteValue_pred
        (fun i hi ↦ (hf i hi).mono (Icc_subset_Icc le_rfl hyz)) hxy hl).2
          (mem_image_of_mem _ (show w ∈ Icc x y from ⟨hw.1, hwy⟩))
      simp only [← he, semidiscreteValue_same_line f _ hyz]
      linarith
    · obtain ⟨j, hj, hjw⟩ := ih
        (fun i hi ↦ (hf i (Finset.Icc_subset_Icc hpl le_rfl hi)).mono
          (Icc_subset_Icc le_rfl hw.2)) hyw
      refine ⟨j, ⟨hpl.trans hj.1, hj.2⟩, le_antisymm
        (semidiscreteValue_add_semidiscreteValue_le hf hxy hyz (hpl.trans hj.1) hj.2) ?_⟩
      have h := (isGreatest_semidiscreteValue_pred
        (fun i hi ↦ (hf i (Finset.Icc_subset_Icc le_rfl hj.2 hi)).mono
          (Icc_subset_Icc hxy le_rfl)) hyz hj.1).2
            (mem_image_of_mem _ (show w ∈ Icc y z from ⟨hyw, hw.2⟩))
      simp only [← he, ← hjw, add_assoc]
      exact add_le_add_right h _

/-- For `x ≤ y` and `l ≤ k`, the last passage value is Lipschitz in the lines: if each line `i`
between `l` and `k` changes by at most `c i` on `[x, y]`, then the value changes by at most twice
the sum of the `c i`. -/
theorem abs_semidiscreteValue_sub_semidiscreteValue_le {c : ι → ℝ} (hxy : x ≤ y) (hlk : l ≤ k)
    (h : ∀ i ∈ Finset.Icc l k, ∀ t ∈ Icc x y, |f i t - g i t| ≤ c i) :
    |semidiscreteValue f (x, k) (y, l) - semidiscreteValue g (x, k) (y, l)| ≤
      2 * ∑ i ∈ Finset.Icc l k, c i := by
  rw [← image_pred_iterate_range hlk] at h ⊢
  rw [Finset.sum_image (injOn_pred_iterate_range k l), Finset.sum_range, semidiscreteValue_def,
    semidiscreteValue_def]
  exact abs_value_sub_value_le hxy fun j t ht ↦
    h _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 j.isLt)) t ht

/-! ### Continuity and measurability -/

/-- **Joint continuity of last passage values.** Let the lines depend on a parameter so that each
line between `k` and `l` is jointly continuous in the parameter and the time, at the times between
the endpoints, and let the endpoints depend continuously on the parameter. Then the last passage
value depends continuously on the parameter. -/
theorem continuous_semidiscreteValue {A : Type*} [TopologicalSpace A] {f : A → ι → ℝ → ℝ}
    {u v : A → ℝ} (hf : ∀ i ∈ Finset.uIcc l k,
      ContinuousOn (fun p : A × ℝ ↦ f p.1 i p.2) {p | p.2 ∈ uIcc (u p.1) (v p.1)})
    (hu : Continuous u) (hv : Continuous v) :
    Continuous fun a ↦ semidiscreteValue (f a) (u a, k) (v a, l) := by
  simp only [semidiscreteValue_def]
  refine continuous_value (fun j ↦ hf _ ?_) hu hv
  have hj := Nat.le_of_lt_succ j.isLt
  rcases le_total l k with hlk | hkl
  · rw [Finset.uIcc_of_le hlk]
    exact pred_iterate_mem_Icc hlk hj
  · have h0 : (j : ℕ) = 0 := by simpa [Finset.Ioc_eq_empty_of_le hkl] using hj
    simp [h0]

section ContinuousMap

variable [TopologicalSpace ι] {Ω : Type*} [MeasurableSpace Ω]

/-- The last passage value across a line configuration on `ℝ` is jointly continuous in the
configuration, for the compact-open topology, and in the two times. -/
theorem continuous_semidiscreteValue_continuousMap (k l : ι) :
    Continuous fun p : C(ι × ℝ, ℝ) × ℝ × ℝ ↦
      semidiscreteValue (fun i t ↦ p.1 (i, t)) (p.2.1, k) (p.2.2, l) := by
  refine continuous_semidiscreteValue (fun i _ ↦ Continuous.continuousOn ?_)
    (by fun_prop) (by fun_prop)
  have h : Continuous fun L : C(ι × ℝ, ℝ) ↦ L.comp (.prodMk (.const ℝ i) (.id ℝ)) :=
    ContinuousMap.continuous_precomp _
  exact (h.comp (continuous_fst.comp continuous_fst)).eval continuous_snd

/-- The last passage value between two points of `J × ι` across a line configuration on an interval
`J` is continuous in the configuration, for the compact-open topology. The lines are extended by `0`
outside `J`, where the value does not depend on them. -/
theorem continuous_semidiscreteValue_extend {J : Set ℝ} [hJ : J.OrdConnected] (p q : J × ι) :
    Continuous fun L : C(ι × J, ℝ) ↦ semidiscreteValue
      (fun i ↦ Function.extend Subtype.val (fun t ↦ L (i, t)) 0) (p.1, p.2) (q.1, q.2) := by
  refine continuous_semidiscreteValue (fun i _ ↦ ?_) continuous_const continuous_const
  have hsub : uIcc (p.1 : ℝ) q.1 ⊆ J := hJ.uIcc_subset p.1.property q.1.property
  -- On the compact interval between the two times, evaluation is jointly continuous.
  have : CompactSpace (uIcc (p.1 : ℝ) q.1) := isCompact_iff_compactSpace.1 isCompact_uIcc
  let r : C(uIcc (p.1 : ℝ) q.1, ι × J) := .prodMk (.const _ i) ⟨inclusion hsub, by fun_prop⟩
  have h : Continuous fun L : C(ι × J, ℝ) ↦ L.comp r := ContinuousMap.continuous_precomp r
  let S : Set (C(ι × J, ℝ) × ℝ) := {a | a.2 ∈ uIcc (p.1 : ℝ) q.1}
  have ht : Continuous fun a : S ↦ (⟨a.val.2, a.property⟩ : uIcc (p.1 : ℝ) q.1) :=
    (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  refine (continuousOn_iff_continuous_domRestrict (s := S)).2 ?_
  convert (h.comp (continuous_fst.comp continuous_subtypeVal)).eval ht using 2 with a
  simpa [r, S] using Subtype.val_injective.extend_apply (fun t : J ↦ a.val.1 (i, t)) 0
    ⟨a.val.2, hsub a.property⟩

/-- Last passage values across random continuous lines on `ℝ` are random variables. -/
theorem measurable_semidiscreteValue {L : Ω → C(ι × ℝ, ℝ)} (hL : Measurable L) (p q : ℝ × ι) :
    Measurable fun ω ↦ semidiscreteValue (fun i t ↦ L ω (i, t)) p q :=
  ((continuous_semidiscreteValue_continuousMap p.2 q.2).comp
    (Continuous.prodMk_left (p.1, q.1))).measurable.comp hL

/-- Last passage values across random continuous lines on an interval `J` are random variables. -/
theorem measurable_semidiscreteValue_extend {J : Set ℝ} [J.OrdConnected] {L : Ω → C(ι × J, ℝ)}
    (hL : Measurable L) (p q : J × ι) :
    Measurable fun ω ↦ semidiscreteValue
      (fun i ↦ Function.extend Subtype.val (fun t ↦ L ω (i, t)) 0) (p.1, p.2) (q.1, q.2) :=
  (continuous_semidiscreteValue_extend p q).measurable.comp hL

end ContinuousMap

/-! ### The semidiscrete metric -/

open scoped Classical in
/-- The semidiscrete metric of the lines `f`: the last passage value from `p = (x, k)` to
`q = (y, l)` when `x ≤ y` and `l ≤ k`, and `⊥` when no path leads from `p` to `q`. -/
noncomputable def semidiscreteMetric (f : ι → ℝ → ℝ) (p q : ℝ × ι) : EReal :=
  if p.1 ≤ q.1 ∧ q.2 ≤ p.2 then (semidiscreteValue f p q : EReal) else ⊥

/-- When time does not decrease and the line index does not increase, the semidiscrete metric is
the last passage value. -/
@[simp]
theorem semidiscreteMetric_of_le {p q : ℝ × ι} (h₁ : p.1 ≤ q.1) (h₂ : q.2 ≤ p.2) :
    semidiscreteMetric f p q = semidiscreteValue f p q := by
  simp [semidiscreteMetric, h₁, h₂]

/-- The semidiscrete metric is `⊥` exactly when no path leads from the first point to the
second. -/
@[simp]
theorem semidiscreteMetric_eq_bot_iff {p q : ℝ × ι} :
    semidiscreteMetric f p q = ⊥ ↔ ¬(p.1 ≤ q.1 ∧ q.2 ≤ p.2) := by
  by_cases h : p.1 ≤ q.1 ∧ q.2 ≤ p.2 <;> simp [semidiscreteMetric, h]

/-- The semidiscrete metric vanishes on the diagonal. -/
theorem semidiscreteMetric_self (f : ι → ℝ → ℝ) (p : ℝ × ι) : semidiscreteMetric f p p = 0 := by
  simp

/-- The semidiscrete metric never takes the value `⊤`. -/
@[simp]
theorem semidiscreteMetric_ne_top (f : ι → ℝ → ℝ) (p q : ℝ × ι) : semidiscreteMetric f p q ≠ ⊤ := by
  by_cases h : p.1 ≤ q.1 ∧ q.2 ≤ p.2 <;> simp [semidiscreteMetric, h]

/-- The reverse triangle inequality for the semidiscrete metric, for lines that are continuous
between the times of the two outer points. -/
theorem semidiscreteMetric_triangle {p q r : ℝ × ι}
    (hf : ∀ i ∈ Finset.Icc r.2 p.2, ContinuousOn (f i) (Icc p.1 r.1)) :
    semidiscreteMetric f p q + semidiscreteMetric f q r ≤ semidiscreteMetric f p r := by
  by_cases hpq : p.1 ≤ q.1 ∧ q.2 ≤ p.2
  · by_cases hqr : q.1 ≤ r.1 ∧ r.2 ≤ q.2
    · rw [semidiscreteMetric_of_le hpq.1 hpq.2, semidiscreteMetric_of_le hqr.1 hqr.2,
        semidiscreteMetric_of_le (hpq.1.trans hqr.1) (hqr.2.trans hpq.2), ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      exact semidiscreteValue_add_semidiscreteValue_le hf hpq.1 hqr.1 hqr.2 hpq.2
    · simp [semidiscreteMetric_eq_bot_iff.2 hqr]
  · simp [semidiscreteMetric_eq_bot_iff.2 hpq]

/-- **The semidiscrete metric of continuous lines is a directed metric of negative sign.** -/
theorem isNegativeDirectedMetric_semidiscreteMetric (hf : ∀ i, Continuous (f i)) :
    IsNegativeDirectedMetric (semidiscreteMetric f) where
  self := semidiscreteMetric_self f
  ne_top := semidiscreteMetric_ne_top f
  triangle _ _ _ := semidiscreteMetric_triangle fun i _ ↦ (hf i).continuousOn

/-- For lines that are continuous on an interval `J`, the semidiscrete metric is a directed metric
of negative sign on `J × ι`. -/
theorem isNegativeDirectedMetric_semidiscreteMetric_subtype {J : Set ℝ} [J.OrdConnected]
    (hf : ∀ i, ContinuousOn (f i) J) :
    IsNegativeDirectedMetric fun p q : J × ι ↦
      semidiscreteMetric f ((p.1 : ℝ), p.2) ((q.1 : ℝ), q.2) where
  self _ := semidiscreteMetric_self f _
  ne_top _ _ := semidiscreteMetric_ne_top f _ _
  triangle p _ r := semidiscreteMetric_triangle fun i _ ↦
    (hf i).mono (OrdConnected.out ‹_› p.1.property r.1.property)

end TauCeti.LastPassage
