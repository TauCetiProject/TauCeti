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
import Mathlib.MeasureTheory.Measure.WithDensity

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
weight `ν = μ.withDensity w` gives its weighted form of Fefferman and Stein. An open-ball variant
for arbitrary index families drops both the separability assumption and the uniform radius bound
whenever every enlarged ball has positive `ν`-measure.

Vitali's lemma also shows that a pseudometric space carrying a measure that is positive on
nonempty open sets and finite on balls is second countable: a disjoint family of balls of radius
`ε / 2` with `ε`-dense centres is countable.

## Main statements

* `TauCeti.exists_superset_setLIntegral_le`: summing ball-wise integral estimates over a disjoint
  Vitali subfamily.
* `TauCeti.mul_measure_le_lintegral_of_forall_exists_ball`: the Vitali covering estimate for two
  measures (closed balls, separable spaces).
* `TauCeti.mul_measure_biUnion_ball_le_lintegral`: the two-measure Vitali covering estimate for
  an arbitrary union of open balls with enlargement `τ > 3`, without separability or a radius bound.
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

end TwoMeasures

section TwoMeasuresOpen

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ ν : Measure X} {t : ℝ≥0∞}

/-- The radius-bounded step of `TauCeti.mul_measure_biUnion_ball_le_lintegral`. -/
private lemma mul_measure_biUnion_ball_le_lintegral_of_le {ι : Type*} {I : Set ι} {c : ι → X}
    {r : ι → ℝ} {R τ : ℝ} (hτ : 3 < τ) (hR : ∀ i ∈ I, r i ≤ R) {g : X → ℝ≥0∞}
    (hball : ∀ i ∈ I, t * ν (ball (c i) (τ * r i)) ≤ ∫⁻ z in ball (c i) (r i), g z ∂μ)
    (hνpos : ∀ i ∈ I, 0 < ν (ball (c i) (τ * r i))) :
    t * ν (⋃ i ∈ I, ball (c i) (r i)) ≤ ∫⁻ z, g z ∂μ := by
  obtain ⟨u, huI, hdisj, hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball I c r R hR τ hτ
  have hsub : (⋃ i ∈ I, ball (c i) (r i)) ⊆ ⋃ b ∈ u, ball (c b) (τ * r b) :=
    iUnion₂_subset fun i hi => let ⟨b, hb, hcb⟩ := hcov i hi
      hcb.trans (subset_biUnion_of_mem (u := fun b => ball (c b) (τ * r b)) hb)
  have hsum : t * ∑' b : u, ν (ball (c b) (τ * r b)) ≤ ∫⁻ z, g z ∂μ :=
    calc t * ∑' b : u, ν (ball (c b) (τ * r b))
        = ∑' b : u, t * ν (ball (c b) (τ * r b)) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' b : u, (μ.withDensity g) (ball (c b) (r b)) :=
          tsum_le_tsum fun b => by
            rw [withDensity_apply g measurableSet_ball]
            exact hball b (huI b.property)
      _ ≤ (μ.withDensity g) (⋃ b : u, ball (c b) (r b)) :=
          tsum_meas_le_meas_iUnion_of_disjoint (μ.withDensity g)
            (As := fun b : u => ball (c b) (r b)) (fun _ => measurableSet_ball)
            (fun b b' hbb' => hdisj b.property b'.property (Subtype.coe_injective.ne hbb'))
      _ ≤ (μ.withDensity g) univ := measure_mono (subset_univ _)
      _ = ∫⁻ z, g z ∂μ := by rw [withDensity_apply g MeasurableSet.univ, Measure.restrict_univ]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  rcases eq_or_ne (∫⁻ z, g z ∂μ) ∞ with htop | hfin
  · exact htop ▸ le_top
  have hfin_sum : ∑' b : u, ν (ball (c b) (τ * r b)) ≠ ∞ := fun h =>
    hfin (top_unique (hsum.trans' (by rw [h, ENNReal.mul_top ht0])))
  have hu_count : u.Countable := countable_coe_iff.1 <| countable_univ_iff.1 <|
    Function.support_eq_univ (fun b : u => (hνpos b (huI b.property)).ne') ▸
      Summable.countable_support_ennreal hfin_sum
  exact (mul_le_mul_right ((measure_mono hsub).trans (measure_biUnion_le ν hu_count _)) t).trans
    hsum

/-- **Vitali covering estimate for two measures on a union of open balls.** Let `{B(c i, r i)}`
(`i ∈ I`) be an arbitrary family of open balls in a pseudometric space (not assumed separable),
and let `τ > 3`. If every ball satisfies
`t * ν (B(c i, τ * r i)) ≤ ∫⁻ z in B(c i, r i), g z ∂μ` and `0 < ν (B(c i, τ * r i))`, then
`t * ν (⋃ i ∈ I, B(c i, r i)) ≤ ∫⁻ z, g z ∂μ`. -/
theorem mul_measure_biUnion_ball_le_lintegral {ι : Type*} {I : Set ι} {c : ι → X} {r : ι → ℝ}
    {τ : ℝ} (hτ : 3 < τ) {g : X → ℝ≥0∞}
    (hball : ∀ i ∈ I, t * ν (ball (c i) (τ * r i)) ≤ ∫⁻ z in ball (c i) (r i), g z ∂μ)
    (hνpos : ∀ i ∈ I, 0 < ν (ball (c i) (τ * r i))) :
    t * ν (⋃ i ∈ I, ball (c i) (r i)) ≤ ∫⁻ z, g z ∂μ := by
  have hU : (⋃ i ∈ I, ball (c i) (r i)) =
      ⋃ n : ℕ, ⋃ i ∈ {i ∈ I | r i ≤ (n : ℝ)}, ball (c i) (r i) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨i, hi, hx⟩ => let ⟨n, hn⟩ := exists_nat_ge (r i); ⟨n, i, ⟨hi, hn⟩, hx⟩,
      fun ⟨_, i, ⟨hi, _⟩, hx⟩ => ⟨i, hi, hx⟩⟩
  have hmono : Monotone fun n : ℕ => ⋃ i ∈ {i ∈ I | r i ≤ (n : ℝ)}, ball (c i) (r i) :=
    fun _ _ hmn => biUnion_subset_biUnion_left fun _ ⟨hi, hr⟩ =>
      ⟨hi, hr.trans (Nat.cast_le.2 hmn)⟩
  rw [hU, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => mul_measure_biUnion_ball_le_lintegral_of_le
    (I := {i ∈ I | r i ≤ (n : ℝ)}) hτ (fun _ ⟨_, hr⟩ => hr)
    (fun i ⟨hi, _⟩ => hball i hi) (fun i ⟨hi, _⟩ => hνpos i hi)

end TwoMeasuresOpen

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
