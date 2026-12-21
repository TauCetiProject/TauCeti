/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.OpenPos
-- `Mathlib.MeasureTheory.Constructions.BorelSpace.Metric` is imported privately: it supplies only
-- the measurability of balls inside the proofs.
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Vitali covering estimates

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_ball` extracts, from a family of
balls of bounded radii, a disjoint subfamily whose enlargements cover every ball of the family.
This file records the integral estimate that the extraction is usually applied for: if the
integral of `G` over each enlarged ball `B(x, 4 r x)` is controlled by the integral of `F` over
`B(x, r x)`, and all the balls `B(x, r x)` lie in a set `S`, then the integral of `G` over a
measurable set containing every centre is controlled by the integral of `F` over `S`.
Stopping-time arguments, such as the proof of Gehring's lemma, use it in place of a
Calderón–Zygmund decomposition.

The closed-ball form `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` gives a
measure estimate for two measures: if `t` times the `ν`-measure of each fourfold enlarged ball is
at most the `μ`-integral of `g` over the original ball, then `t * ν S ≤ ∫⁻ g ∂μ`. Taking `ν = μ`
an additive Haar measure gives the weak-type `(1, 1)` Hardy–Littlewood maximal inequality, and a
weight `ν = μ.withDensity w` gives its weighted form of Fefferman and Stein.

Vitali's lemma also shows that a pseudometric space carrying a measure that is positive on
nonempty open sets and finite on balls is second countable: a disjoint family of balls of radius
`ε / 2` with `ε`-dense centres is countable.

## Main statements

* `TauCeti.exists_superset_setLIntegral_le`: summing ball-wise integral estimates over a disjoint
  Vitali subfamily.
* `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball`: the Vitali covering estimate for two
  measures.
* `TauCeti.secondCountableTopology_of_measure_ball_ne_top`: a measure positive on nonempty open
  sets and finite on balls makes a pseudometric space second countable.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal

section Summation

variable {α : Type*} [PseudoMetricSpace α] [SeparableSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α}

/-- **Summing over a Vitali subfamily.** Let every centre `x ∈ X` carry a radius `0 < r x ≤ rm`
with `B(x, r x) ⊆ S`, and suppose the integral of `G` over each enlarged ball `B(x, 4 r x)` is at
most the integral of `F` over `B(x, r x)`. Then `X` lies in a measurable set `U` on which the
integral of `G` is at most the integral of `F` over `S`. -/
theorem exists_superset_setLIntegral_le {X S : Set α} {r : α → ℝ} {rm : ℝ}
    (hr : ∀ x ∈ X, 0 < r x ∧ r x ≤ rm) (hS : ∀ x ∈ X, ball x (r x) ⊆ S) {G F : α → ℝ≥0∞}
    (hball : ∀ x ∈ X, ∫⁻ y in ball x (4 * r x), G y ∂μ ≤ ∫⁻ y in ball x (r x), F y ∂μ) :
    ∃ U, MeasurableSet U ∧ X ⊆ U ∧ ∫⁻ y in U, G y ∂μ ≤ ∫⁻ y in S, F y ∂μ := by
  -- A disjoint subfamily whose `4`-fold enlargements cover the balls `B(x, r x)`.
  obtain ⟨u, huX, hudisj, hucov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball X
    id r rm (fun a ha => (hr a ha).2) 4 (by norm_num)
  have hucount : u.Countable := hudisj.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun a ha => nonempty_ball.2 (hr a (huX ha)).1)
  have : Countable u := hucount.to_subtype
  refine ⟨⋃ a : u, ball (a : α) (4 * r a),
    (isOpen_iUnion fun _ => isOpen_ball).measurableSet, fun x hx => ?_, ?_⟩
  · obtain ⟨c, hcu, hc⟩ := hucov x hx
    exact mem_iUnion.2 ⟨⟨c, hcu⟩, hc (mem_ball_self (hr x hx).1)⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun a : u => ball (a : α) (r a)) :=
    fun a a' haa' => hudisj a.property a'.property (Subtype.coe_injective.ne haa')
  have hUS : (⋃ a : u, ball (a : α) (r a)) ⊆ S := iUnion_subset fun a => hS a (huX a.property)
  calc _ ≤ ∑' a : u, ∫⁻ y in ball (a : α) (4 * r a), G y ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' a : u, ∫⁻ y in ball (a : α) (r a), F y ∂μ := tsum_le_tsum fun a => hball a
        (huX a.property)
    _ = ∫⁻ y in ⋃ a : u, ball (a : α) (r a), F y ∂μ :=
        (lintegral_iUnion (fun _ => measurableSet_ball) hdisj _).symm
    _ ≤ _ := lintegral_mono_set hUS

end Summation

section TwoMeasures

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} {t : ℝ≥0∞}

/-- **The Vitali covering estimate**, for two measures. If every point of `S` is the centre of a
ball `ball x r` of radius at most `R` such that `t` times the `ν`-measure of the fourfold enlarged
closed ball `closedBall x (4 * r)` is at most `∫⁻ y in ball x r, g y ∂μ`, then
`t * ν S ≤ ∫⁻ g ∂μ`.

Mathlib's `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall` extracts a pairwise
disjoint subfamily of those balls whose fourfold enlargements still cover `S`, and disjointness
turns the sum of the integrals over the selected balls into a single integral over their union.
With `ν = μ` an additive Haar measure this is `TauCeti.mul_measure_le_of_forall_exists_ball`; a
weight `ν = μ.withDensity w` gives the weighted maximal inequality. -/
theorem mul_measure_le_lintegral_of_forall_exists_ball {S : Set X} {R : ℝ} {g : X → ℝ≥0∞}
    (hS : ∀ x ∈ S, ∃ r ∈ Ioc 0 R, t * ν (closedBall x (4 * r)) ≤ ∫⁻ y in ball x r, g y ∂μ) :
    t * ν S ≤ ∫⁻ y, g y ∂μ := by
  choose! r hr hle using hS
  obtain ⟨u, hu, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall S id r R
      (fun x hx => (hr x hx).2) 4 (by norm_num)
  simp only [id_eq] at hdisj hcov
  have hcount : u.Countable :=
    hdisj.countable_of_nonempty_interior fun x hx =>
      ⟨x, ball_subset_interior_closedBall (mem_ball_self (hr x (hu hx)).1)⟩
  have : Countable u := hcount.to_subtype
  -- The fourfold enlargements of the selected balls cover `S`.
  have hsub : S ⊆ ⋃ b ∈ u, closedBall b (4 * r b) := fun x hx => by
    obtain ⟨b, hb, hball⟩ := hcov x hx
    exact mem_biUnion hb (hball (mem_closedBall_self (hr x hx).1.le))
  -- The selected balls are pairwise disjoint, so the integrals over them add up to at most `∫⁻ g`.
  have hdisj' : Pairwise (Function.onFun Disjoint fun b : u => ball (b : X) (r b)) :=
    fun b b' hbb' =>
      (hdisj b.property b'.property (Subtype.coe_injective.ne hbb')).mono ball_subset_closedBall
        ball_subset_closedBall
  calc t * ν S
      ≤ t * ∑' b : u, ν (closedBall (b : X) (4 * r b)) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le ν hcount _)
    _ = ∑' b : u, t * ν (closedBall (b : X) (4 * r b)) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b : u, ∫⁻ y in ball (b : X) (r b), g y ∂μ :=
        _root_.tsum_le_tsum fun b => hle b (hu b.property)
    _ = ∫⁻ y in ⋃ b : u, ball (b : X) (r b), g y ∂μ := by
        rw [lintegral_iUnion (fun b => measurableSet_ball) hdisj']
    _ ≤ ∫⁻ y, g y ∂μ := setLIntegral_le_lintegral _ _


/-- A ball with positive measure has positive radius. -/
theorem radius_pos_of_measure_ball_pos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} {r : ℝ} (h : 0 < μ (ball x r)) : 0 < r := by
  by_contra hle
  simp only [not_lt] at hle
  simp [ball_eq_empty.2 hle] at h

/-- **Vitali selection for open balls with quadruples.** Given a predicate `P : X → ℝ → Prop` on
centres and radii such that every selected ball has positive radius, there is a pairwise disjoint
subfamily of balls of radius at most `R` satisfying `P` whose fourfold enlargements cover the
union of all such balls. -/
theorem exists_disjoint_subfamily_ball_four_mul {X : Type*} [PseudoMetricSpace X]
    {P : X → ℝ → Prop} (hpos : ∀ y r, P y r → 0 < r) (R : ℝ) :
    ∃ u : Set (X × ℝ), (∀ b ∈ u, P b.1 b.2) ∧
      u.PairwiseDisjoint (fun p ↦ ball p.1 p.2) ∧
      {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ P y r} ⊆ ⋃ b ∈ u, ball b.1 (4 * b.2) := by
  set T : Set (X × ℝ) := {p | p.2 ≤ R ∧ P p.1 p.2}
  set B : X × ℝ → Set X := fun p ↦ ball p.1 p.2
  have hTpos : ∀ p ∈ T, 0 < p.2 := fun p hp ↦ hpos p.1 p.2 hp.2
  obtain ⟨u, huT, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    B T Prod.snd (3 / 2) (by norm_num) (fun p hp ↦ (hTpos p hp).le) R (fun p hp ↦ hp.1)
    (fun p hp ↦ nonempty_ball.2 (hTpos p hp))
  refine ⟨u, fun b hb ↦ (huT hb).2, hdisj, fun x ⟨y, r, hr, hx, hP⟩ ↦ ?_⟩
  obtain ⟨b, hb, ⟨w, hw₁, hw₂⟩, hδ⟩ := hcov (y, r) ⟨hr, hP⟩
  refine mem_biUnion hb (mem_ball.2 ?_)
  simp only [B, mem_ball] at hx hw₁ hw₂ hδ
  linarith [dist_triangle4 x y w b.1, dist_comm y w]

/-- **Vitali covering estimate for two measures on radius-bounded unions of balls.** If every
ball `B(y, r)` satisfying `P y r` has positive radius, satisfies
`s * ν (B(y, 4r)) ≤ K * ∫⁻ z in B(y, r), g z ∂μ`, and has `0 < ν (B(y, 4r))`, then
`s * ν {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ P y r} ≤ K * ∫⁻ x, g x ∂μ`. -/
theorem mul_meas_ball_radius_le_of_ball_bound {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    {P : X → ℝ → Prop} (hpos : ∀ y r, P y r → 0 < r)
    {g : X → ℝ≥0∞} {s K : ℝ≥0∞} (R : ℝ)
    (hball : ∀ y r, P y r → s * ν (ball y (4 * r)) ≤ K * ∫⁻ z in ball y r, g z ∂μ)
    (hνpos : ∀ y r, P y r → 0 < ν (ball y (4 * r))) :
    s * ν {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ P y r} ≤ K * ∫⁻ x, g x ∂μ := by
  obtain ⟨u, hu, hdisj, hsub⟩ := exists_disjoint_subfamily_ball_four_mul hpos R
  have hsum : s * ∑' b : u, ν (ball (b : X × ℝ).1 (4 * (b : X × ℝ).2)) ≤ K * ∫⁻ x, g x ∂μ := by
    rw [tsum_eq_iSup_sum, ENNReal.mul_iSup]
    refine iSup_le fun fin ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ b ∈ fin, s * ν (ball (b : X × ℝ).1 (4 * (b : X × ℝ).2))
        ≤ ∑ b ∈ fin, K * ∫⁻ z in ball (b : X × ℝ).1 (b : X × ℝ).2, g z ∂μ :=
          Finset.sum_le_sum fun b _ ↦ hball _ _ (hu b b.property)
      _ = K * ∑ b ∈ fin, ∫⁻ z in ball (b : X × ℝ).1 (b : X × ℝ).2, g z ∂μ :=
          (Finset.mul_sum _ _ _).symm
      _ = K * ∫⁻ z in ⋃ b ∈ fin, ball (b : X × ℝ).1 (b : X × ℝ).2, g z ∂μ := by
          rw [lintegral_biUnion_finset (t := fun b : u ↦ ball (b : X × ℝ).1 (b : X × ℝ).2)
            (fun b _ c _ hbc ↦ hdisj b.property c.property (Subtype.coe_injective.ne hbc))
            (fun _ _ ↦ measurableSet_ball)]
      _ ≤ K * ∫⁻ z, g z ∂μ := mul_le_mul_right (setLIntegral_le_lintegral _ _) K
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rcases eq_or_ne (K * ∫⁻ x, g x ∂μ) ∞ with htop | hfin_rhs
  · rw [htop]; exact le_top
  have hfin_sum : ∑' b : u, ν (ball (b : X × ℝ).1 (4 * (b : X × ℝ).2)) ≠ ∞ := fun h ↦
    hfin_rhs (top_unique (hsum.trans' (by rw [h, ENNReal.mul_top hs0])))
  have hu_count : u.Countable := by
    have hc := Summable.countable_support_ennreal hfin_sum
    rw [Function.support_eq_univ fun b : u ↦ (hνpos _ _ (hu b b.property)).ne'] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  calc s * ν {x | ∃ y r, r ≤ R ∧ x ∈ ball y r ∧ P y r}
      ≤ s * ∑' b : u, ν (ball (b : X × ℝ).1 (4 * (b : X × ℝ).2)) := by
        gcongr
        exact (measure_mono hsub).trans (measure_biUnion_le ν hu_count _)
    _ ≤ K * ∫⁻ x, g x ∂μ := hsum

end TwoMeasures

section Separability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}

/-- **Separability from a measure.** A pseudometric space with a measure that is positive on
nonempty open sets and finite on every ball is second countable. -/
theorem secondCountableTopology_of_measure_ball_ne_top [OpensMeasurableSpace X]
    [μ.IsOpenPosMeasure] (h : ∀ (x : X) (r : ℝ), μ (ball x r) ≠ ∞) :
    SecondCountableTopology X := by
  -- For `ε > 0`, Vitali's lemma gives disjoint balls of radius `ε / 2` with `ε`-dense centres;
  -- the centres in each ball `B(x₀, n)` are countable, since their balls have positive measure
  -- and lie in a ball of finite measure.
  refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨∅, countable_empty, fun x ↦ isEmptyElim x⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨u, -, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun y : X ↦ ball y (ε / 2)) univ (fun _ ↦ ε / 2) 2 one_lt_two (fun _ _ ↦ hε2.le) (ε / 2)
    (fun _ _ ↦ le_rfl) (fun y _ ↦ nonempty_ball.2 hε2)
  refine ⟨u, ?_, fun y ↦ ?_⟩
  · have hu : u = ⋃ n : ℕ, u ∩ ball x₀ n := by
      ext y
      simp only [mem_iUnion, mem_inter_iff, mem_ball, exists_and_left, iff_self_and]
      exact fun _ ↦ exists_nat_gt _
    rw [hu]
    refine countable_iUnion fun n ↦ ?_
    have hc := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (As := fun i : ↥(u ∩ ball x₀ n) ↦ ball (i : X) (ε / 2)) (fun _ ↦ measurableSet_ball)
      (fun i j hij ↦ hdisj i.property.1 j.property.1 (Subtype.coe_injective.ne hij))
      (ne_top_of_le_ne_top (h x₀ (n + ε / 2)) (measure_mono (iUnion_subset fun i z hz ↦
        mem_ball.2 ((dist_triangle z i x₀).trans_lt
          (add_comm (n : ℝ) _ ▸ add_lt_add hz (mem_ball.1 i.property.2))))))
    simp only [measure_ball_pos μ _ hε2, ofPred_true] at hc
    exact countable_coe_iff.1 (countable_univ_iff.1 hc)
  · obtain ⟨z, hz, ⟨w, hw₁, hw₂⟩, -⟩ := hcov y (mem_univ y)
    refine ⟨z, hz, (dist_triangle y w z).trans ?_⟩
    rw [mem_ball] at hw₁ hw₂
    linarith [dist_comm y w]

end Separability

end TauCeti
