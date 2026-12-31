/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Integral.Prod.Slices
import TauCeti.Probability.ConditionalProbability

/-!
# Dependent random choice and Gowers' lemma on paths of length three

Let `X` and `Y` be probability spaces and `E ⊆ X × Y` a measurable set, viewed as a bipartite graph
between `X` and `Y`, of density `(μ.prod ν).real E ≥ δ`. This file proves two results on the
number of short paths in `E`, measured by `μ` and `ν`.

* **Dependent random choice** (`MeasureTheory.exists_measureReal_setOf_codegree_lt_le`). Some
  `y : Y` has a neighbourhood `N y ⊆ X` with `μ (N y) ^ 2 ≥ δ ^ 2 / 2`, in which at most a
  proportion `θ` of the pairs `(x, x')` have a common neighbourhood of measure less than
  `θ * δ ^ 2 / 2`. So most pairs of points of `N y` are joined by many paths of length two.
* **Gowers' lemma on paths of length three** (`MeasureTheory.exists_forall_le_measureReal_paths`).
  There are measurable sets `X' ⊆ X` and `Y' ⊆ Y` of measure at least `δ / 8` and `δ / 4` such that
  *every* `x ∈ X'` and `y ∈ Y'` are joined by paths `x — y₁ — x₁ — y` of measure at least
  `δ ^ 5 / 4096`. `MeasureTheory.exists_subset_forall_le_measureReal_paths` is the form for the
  part of `E` in a product `A ×ˢ B` of measurable sets of arbitrary s-finite measure spaces.

The second result is the graph-theoretic input of the Balog–Szemerédi–Gowers theorem. For it, one
first discards the points of `X` of degree less than `δ / 2`, and applies dependent random choice to
find a set `U ⊆ X` in which all but a proportion `δ / 16` of the pairs have large codegree. The set
`X'` consists of the points of `U` that form such a pair with most points of `U`, and `Y'` of the
points joined to a proportion at least `δ / 4` of `U`.

## References

* W. T. Gowers, *A new proof of Szemerédi's theorem*, Geom. Funct. Anal. 11 (2001), 465–588.
* T. Tao and V. Vu, *Additive combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, Section 6.4. The proof follows the argument there for finite
  graphs, with cardinalities replaced by measures.
-/

public section

open Set ProbabilityTheory

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {E : Set (X × Y)}

/-- The measure of the common neighbourhood of two points of `X` depends measurably on the pair. -/
private theorem measurable_measureReal_codegree [SFinite ν] (hE : MeasurableSet E) :
    Measurable fun p : X × X ↦ ν.real {y | (p.1, y) ∈ E ∧ (p.2, y) ∈ E} := by
  have h : MeasurableSet {q : (X × X) × Y | (q.1.1, q.2) ∈ E ∧ (q.1.2, q.2) ∈ E} :=
    (hE.preimage (by fun_prop)).inter (hE.preimage (by fun_prop))
  exact (measurable_measure_prodMk_left h).ennreal_toReal

/-- **Dependent random choice.** Let `E ⊆ X × Y` be a measurable bipartite graph between two
probability spaces, of density at least `δ ≥ 0`, and let `θ > 0`. Then some `y : Y` has a
neighbourhood `N y = {x | (x, y) ∈ E}` with `μ(N y) ^ 2 ≥ δ ^ 2 / 2`, in which the pairs
`(x, x')` having common neighbourhood of measure less than `θ * δ ^ 2 / 2` form a set of measure at
most `θ * μ(N y) ^ 2`. -/
theorem exists_measureReal_setOf_codegree_lt_le
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hE : MeasurableSet E) {δ θ : ℝ}
    (hδ : 0 ≤ δ) (hθ : 0 < θ) (hδE : δ ≤ (μ.prod ν).real E) :
    ∃ y, δ ^ 2 ≤ 2 * μ.real {x | (x, y) ∈ E} ^ 2 ∧
      (μ.prod μ).real {p | ((p.1, y) ∈ E ∧ (p.2, y) ∈ E) ∧
        ν.real {z | (p.1, z) ∈ E ∧ (p.2, z) ∈ E} < θ * δ ^ 2 / 2} ≤
        θ * μ.real {x | (x, y) ∈ E} ^ 2 := by
  set η := θ * δ ^ 2 / 2 with hη
  set W : Set ((X × X) × Y) := {q | ((q.1.1, q.2) ∈ E ∧ (q.1.2, q.2) ∈ E) ∧
    ν.real {z | (q.1.1, z) ∈ E ∧ (q.1.2, z) ∈ E} < η} with hWdef
  have hW : MeasurableSet W :=
    ((hE.preimage (by fun_prop)).inter (hE.preimage (by fun_prop))).inter
      (measurableSet_lt ((measurable_measureReal_codegree hE).comp measurable_fst)
        measurable_const)
  -- The pairs of small codegree have small measure on average over `y`.
  have hWle : ((μ.prod μ).prod ν).real W ≤ η := by
    rw [← integral_measureReal_prodMk_left hW (measure_ne_top _ _)]
    refine (integral_mono (Measure.integrable_measure_prodMk_left hW (measure_ne_top _ _))
      (integrable_const η) fun p ↦ ?_).trans_eq (by simp)
    by_cases hp : ν.real {z | (p.1, z) ∈ E ∧ (p.2, z) ∈ E} < η
    · simpa [hWdef, hp] using hp.le
    · simp only [hWdef, preimage_ofPred_eq, hp, and_false, ← empty_def, measureReal_empty]
      positivity
  have hiE : Integrable (fun y ↦ 2 * δ * μ.real {x | (x, y) ∈ E}) ν :=
    (Measure.integrable_measure_prodMk_right hE (measure_ne_top _ _)).const_mul _
  have hiW : Integrable (fun y ↦ θ⁻¹ * (μ.prod μ).real {p | (p, y) ∈ W}) ν :=
    (Measure.integrable_measure_prodMk_right hW (measure_ne_top _ _)).const_mul _
  have hE' : ∫ y, μ.real {x | (x, y) ∈ E} ∂ν = (μ.prod ν).real E :=
    integral_measureReal_prodMk_right hE (measure_ne_top _ _)
  have hW' : ∫ y, (μ.prod μ).real {p | (p, y) ∈ W} ∂ν = ((μ.prod μ).prod ν).real W :=
    integral_measureReal_prodMk_right hW (measure_ne_top _ _)
  have hiE' := hiE.sub (integrable_const (δ ^ 2))
  -- Choose `y` at which `2 δ μ(N y) - δ ^ 2 - θ⁻¹ (μ × μ)(bad pairs)` is at least its average.
  obtain ⟨y, hy⟩ := exists_integral_le (hiE'.sub hiW)
  rw [integral_sub' hiE' hiW, integral_sub' hiE (integrable_const _), integral_const_mul,
    integral_const_mul, hE', hW', integral_const, probReal_univ, one_smul] at hy
  simp only [Pi.sub_apply] at hy
  have h1 : θ⁻¹ * ((μ.prod μ).prod ν).real W ≤ δ ^ 2 / 2 :=
    (mul_le_mul_of_nonneg_left hWle (by positivity)).trans_eq (by rw [hη]; field_simp)
  have h2 := mul_le_mul_of_nonneg_left hδE (by positivity : 0 ≤ 2 * δ)
  have h3 : 0 ≤ θ⁻¹ * (μ.prod μ).real {p | (p, y) ∈ W} := by positivity
  simp only [hWdef, mem_ofPred_eq] at hy h3
  have hsq := sq_nonneg (μ.real {x | (x, y) ∈ E} - δ)
  exact ⟨y, by linarith, (inv_mul_le_iff₀ hθ).1 (by linarith [sq_nonneg δ])⟩

/-- The edges of a measurable bipartite graph whose left vertex has degree at least `r` form a
measurable set. -/
private theorem measurableSet_setOf_le_degree_and_mem [SFinite ν] (hE : MeasurableSet E) (r : ℝ) :
    MeasurableSet {p : X × Y | r ≤ ν.real {y | (p.1, y) ∈ E} ∧ p ∈ E} :=
  (measurable_fst (measurableSet_le measurable_const
    (measurable_measure_prodMk_left hE).ennreal_toReal)).inter hE

/-- Discarding the left vertices of degree less than `r` discards edges of measure at most `r`. -/
private theorem measureReal_le_add_measureReal_setOf_le_degree_and_mem [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hE : MeasurableSet E) {r : ℝ} (hr : 0 ≤ r) :
    (μ.prod ν).real E ≤ r + (μ.prod ν).real {p | r ≤ ν.real {y | (p.1, y) ∈ E} ∧ p ∈ E} := by
  set F := {p : X × Y | r ≤ ν.real {y | (p.1, y) ∈ E} ∧ p ∈ E}
  have hF : MeasurableSet F := measurableSet_setOf_le_degree_and_mem hE r
  have hF' : MeasurableSet (E \ F) := hE.diff hF
  have hlow : (μ.prod ν).real (E \ F) ≤ r := by
    rw [← integral_measureReal_prodMk_left hF' (measure_ne_top _ _)]
    refine (integral_mono (Measure.integrable_measure_prodMk_left hF' (measure_ne_top _ _))
      (integrable_const r) fun x ↦ ?_).trans_eq (by simp)
    by_cases hx : r ≤ ν.real {y | (x, y) ∈ E}
    · have : Prod.mk x ⁻¹' (E \ F) = ∅ :=
        eq_empty_of_forall_notMem fun y hy ↦ hy.2 ⟨hx, hy.1⟩
      simpa only [this, measureReal_empty] using hr
    · have hle : ν.real (Prod.mk x ⁻¹' (E \ F)) ≤ ν.real {y | (x, y) ∈ E} :=
        measureReal_mono (preimage_mono sdiff_subset)
      exact hle.trans (not_le.1 hx).le
  have := measureReal_sdiff_add_inter (μ := μ.prod ν) (s := E) hF
  rw [inter_eq_right.2 (fun p hp ↦ hp.2 : F ⊆ E)] at this
  linarith

/-- Markov's inequality on fibres: if few pairs of points of `U` lie in `D`, then in a set of
measure at least half that of `U`, every point forms such a pair with few points of `U`. -/
private theorem exists_forall_measureReal_le [IsFiniteMeasure μ] {D : Set (X × X)}
    (hD : MeasurableSet D) {U : Set X} (hU : MeasurableSet U) {θ : ℝ} (hθ : 0 < θ)
    (h : (μ.prod μ).real {p | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p ∈ D} ≤ θ * μ.real U ^ 2) :
    ∃ U', MeasurableSet U' ∧ μ.real U ≤ 2 * μ.real U' ∧
      ∀ x ∈ U', μ.real {x' | x' ∈ U ∧ (x, x') ∈ D} ≤ 2 * θ * μ.real U := by
  have hDU : MeasurableSet {p : X × X | p.2 ∈ U ∧ p ∈ D} := (measurable_snd hU).inter hD
  set V := {x | μ.real {x' | x' ∈ U ∧ (x, x') ∈ D} ≤ 2 * θ * μ.real U}
  have hV : MeasurableSet V :=
    measurableSet_le (measurable_measure_prodMk_left hDU).ennreal_toReal measurable_const
  refine ⟨U ∩ V, hU.inter hV, ?_, fun x hx ↦ hx.2⟩
  rcases (measureReal_nonneg (μ := μ) (s := U)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have hDU' : MeasurableSet {p : X × X | (p.1 ∈ U ∧ p.2 ∈ U) ∧ p ∈ D} :=
    ((measurable_fst hU).inter (measurable_snd hU)).inter hD
  have hle := (mul_measureReal_le_measureReal_prod (μ := μ) (ν := μ) hDU'
    (measure_ne_top _ _) (t := U \ V) (r := 2 * θ * μ.real U) fun x hx ↦ ?_).trans h
  · have hUV := measureReal_inter_add_sdiff (μ := μ) (s := U) hV
    have : 0 < θ * μ.real U := by positivity
    have : 2 * μ.real (U \ V) ≤ μ.real U := by
      refine le_of_mul_le_mul_left ?_ this
      linarith
    linarith
  · have hx' : 2 * θ * μ.real U < μ.real {x' | x' ∈ U ∧ (x, x') ∈ D} := not_le.1 hx.2
    simpa [hx.1] using hx'.le

/-- If every point of `U` has degree at least `r`, then the points `y` in some set of measure at
least `r / 2` are joined to a proportion at least `r / 2` of `U`. -/
private theorem exists_forall_half_mul_le_measureReal [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hE : MeasurableSet E) {U : Set X} (hU : MeasurableSet U) {r : ℝ}
    (hr : 0 ≤ r) (hU0 : 0 < μ.real U) (h : ∀ x ∈ U, r ≤ ν.real {y | (x, y) ∈ E}) :
    ∃ V, MeasurableSet V ∧ r / 2 ≤ ν.real V ∧
      ∀ y ∈ V, r / 2 * μ.real U ≤ μ.real {x | x ∈ U ∧ (x, y) ∈ E} := by
  have hEU : MeasurableSet {p : X × Y | p.1 ∈ U ∧ p ∈ E} := (measurable_fst hU).inter hE
  set V := {y | r / 2 * μ.real U ≤ μ.real {x | x ∈ U ∧ (x, y) ∈ E}}
  have hi : Integrable (fun y ↦ μ.real {x | x ∈ U ∧ (x, y) ∈ E}) ν :=
    Measure.integrable_measure_prodMk_right hEU (measure_ne_top _ _)
  have hV : MeasurableSet V :=
    measurableSet_le measurable_const (measurable_measure_prodMk_right hEU).ennreal_toReal
  have hle : r * μ.real U ≤ r / 2 * μ.real U + μ.real U * ν.real V :=
    calc r * μ.real U ≤ (μ.prod ν).real {p | p.1 ∈ U ∧ p ∈ E} :=
          mul_measureReal_le_measureReal_prod hEU (measure_ne_top _ _)
            fun x hx ↦ by simpa [hx] using h x hx
      _ = ∫ y, μ.real {x | x ∈ U ∧ (x, y) ∈ E} ∂ν :=
          (integral_measureReal_prodMk_right hEU (measure_ne_top _ _)).symm
      _ ≤ ∫ y, (r / 2 * μ.real U + V.indicator (fun _ ↦ μ.real U) y) ∂ν := by
          refine integral_mono hi ((integrable_const _).add
            ((integrable_const _).indicator hV)) fun y ↦ ?_
          by_cases hy : y ∈ V
          · have hU' : μ.real {x | x ∈ U ∧ (x, y) ∈ E} ≤ μ.real U :=
              measureReal_mono (sep_subset _ _)
            simpa [hy] using hU'.trans (le_add_of_nonneg_left (by positivity))
          · simpa [hy] using (not_le.1 hy).le
      _ = r / 2 * μ.real U + μ.real U * ν.real V := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hV),
            integral_indicator_const _ hV]
          simp [mul_comm]
  refine ⟨V, hV, ?_, fun y hy ↦ hy⟩
  nlinarith

/-- **Gowers' lemma on paths of length three**, for probability measures. Let `E ⊆ X × Y` be a
measurable bipartite graph of density at least `δ`. Then there are measurable sets `X' ⊆ X` and
`Y' ⊆ Y` of measure at least `δ / 8` and `δ / 4` such that every `x ∈ X'` and `y ∈ Y'` are joined
by a set of paths `x — y₁ — x₁ — y` in `E` of measure at least `δ ^ 5 / 4096`. -/
theorem exists_forall_le_measureReal_paths [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hE : MeasurableSet E) {δ : ℝ} (hδE : δ ≤ (μ.prod ν).real E) :
    ∃ X' Y', MeasurableSet X' ∧ MeasurableSet Y' ∧ δ / 8 ≤ μ.real X' ∧ δ / 4 ≤ ν.real Y' ∧
      ∀ x ∈ X', ∀ y ∈ Y', δ ^ 5 / 4096 ≤
        (ν.prod μ).real {p | (x, p.1) ∈ E ∧ (p.2, p.1) ∈ E ∧ (p.2, y) ∈ E} := by
  rcases le_or_gt δ 0 with hδ | hδ
  · exact ⟨∅, ∅, .empty, .empty, by simpa using by linarith, by simpa using by linarith, by simp⟩
  -- Discard the points of `X` of degree less than `δ / 2`.
  set F := {p : X × Y | δ / 2 ≤ ν.real {y | (p.1, y) ∈ E} ∧ p ∈ E}
  have hF : MeasurableSet F := measurableSet_setOf_le_degree_and_mem hE _
  have hδF : δ / 2 ≤ (μ.prod ν).real F := by
    linarith [measureReal_le_add_measureReal_setOf_le_degree_and_mem (μ := μ) (ν := ν) hE
      (by positivity : 0 ≤ δ / 2)]
  -- Dependent random choice gives a neighbourhood `U` with few pairs of small codegree.
  obtain ⟨y₀, hy₀, hbad⟩ := exists_measureReal_setOf_codegree_lt_le
    hF (by positivity) (by positivity : 0 < δ / 16) hδF
  set U := {x | (x, y₀) ∈ F}
  have hU : MeasurableSet U := measurable_prodMk_right hF
  have hUle : δ / 4 ≤ μ.real U :=
    le_of_sq_le_sq (by nlinarith) measureReal_nonneg
  have hU0 : 0 < μ.real U := by linarith
  set η := δ / 16 * (δ / 2) ^ 2 / 2
  set D := {p : X × X | ν.real {z | (p.1, z) ∈ F ∧ (p.2, z) ∈ F} < η}
  have hD : MeasurableSet D :=
    measurableSet_lt (measurable_measureReal_codegree hF) measurable_const
  obtain ⟨X', hX', hUX', hX'D⟩ :=
    exists_forall_measureReal_le hD hU (by positivity : 0 < δ / 16) hbad
  obtain ⟨Y', hY', hδY', hY'y⟩ := exists_forall_half_mul_le_measureReal (ν := ν) hE hU
    (by positivity : 0 ≤ δ / 2) hU0 fun x hx ↦ hx.1
  refine ⟨X', Y', hX', hY', by linarith, by linarith, fun x hx y hy ↦ ?_⟩
  -- Most neighbours `x₁ ∈ U` of `y` have large codegree with `x`.
  set S := {x₁ | x₁ ∈ U ∧ (x₁, y) ∈ E} \ {x₁ | x₁ ∈ U ∧ (x, x₁) ∈ D}
  have hS : δ / 8 * μ.real U ≤ μ.real S := by
    have h1 := hX'D x hx
    have h2 := le_measureReal_sdiff (μ := μ) (s₁ := {x₁ | x₁ ∈ U ∧ (x₁, y) ∈ E})
      (s₂ := {x₁ | x₁ ∈ U ∧ (x, x₁) ∈ D})
    linarith [hY'y y hy]
  set T := {p : Y × X | (x, p.1) ∈ E ∧ (p.2, p.1) ∈ E ∧ (p.2, y) ∈ E}
  have hT : MeasurableSet T :=
    (hE.preimage (by fun_prop)).inter
      ((hE.preimage (by fun_prop)).inter (hE.preimage (by fun_prop)))
  calc δ ^ 5 / 4096 = η * (δ / 8 * (δ / 4)) := by ring
    _ ≤ η * μ.real S := by gcongr; exact le_trans (by gcongr) hS
    _ ≤ (μ.prod ν).real (Prod.swap ⁻¹' T) := by
        refine mul_measureReal_le_measureReal_prod (measurable_swap hT) (measure_ne_top _ _)
          fun x₁ hx₁ ↦ ?_
        refine (not_lt.1 fun h ↦ hx₁.2 ⟨hx₁.1.1, h⟩).trans (measureReal_mono fun z hz ↦ ?_)
        exact ⟨hz.1.2, hz.2.2, hx₁.1.2⟩
    _ = (ν.prod μ).real T :=
        Measure.measurePreserving_swap.measureReal_preimage hT.nullMeasurableSet

/-- The product of two conditional measures, in real values. -/
private theorem measureReal_cond_prod_cond [SFinite μ] [SFinite ν] {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (T : Set (X × Y)) :
    (μ[|A].prod ν[|B]).real T =
      (μ.real A)⁻¹ * ((ν.real B)⁻¹ * (μ.prod ν).real (A ×ˢ B ∩ T)) := by
  rw [cond_prod_cond, Measure.prod_restrict, measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, measureReal_restrict_apply' (hA.prod hB), inter_comm,
    ENNReal.toReal_inv, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]

/-- **Gowers' lemma on paths of length three**, relative to sets. Let `E ⊆ X × Y` be a measurable
bipartite graph, and `A ⊆ X`, `B ⊆ Y` measurable sets such that `E` contains a proportion at least
`δ` of `A ×ˢ B`. Then there are measurable sets `A' ⊆ A` and `B' ⊆ B`, of proportion at least
`δ / 8` and `δ / 4`, such that every `x ∈ A'` and `y ∈ B'` are joined by a set of paths
`x — y₁ — x₁ — y` in `E`, with `y₁ ∈ B` and `x₁ ∈ A`, of measure at least
`δ ^ 5 / 4096 * (μ.real A * ν.real B)`. -/
theorem exists_subset_forall_le_measureReal_paths [SFinite μ] [SFinite ν] (hE : MeasurableSet E)
    {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) {δ : ℝ} (hδ : δ ≤ 1)
    (hδE : δ * (μ.real A * ν.real B) ≤ (μ.prod ν).real (A ×ˢ B ∩ E)) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, MeasurableSet A' ∧ MeasurableSet B' ∧
      δ / 8 * μ.real A ≤ μ.real A' ∧ δ / 4 * ν.real B ≤ ν.real B' ∧
      ∀ x ∈ A', ∀ y ∈ B', δ ^ 5 / 4096 * (μ.real A * ν.real B) ≤
        (ν.prod μ).real (B ×ˢ A ∩ {p | (x, p.1) ∈ E ∧ (p.2, p.1) ∈ E ∧ (p.2, y) ∈ E}) := by
  -- If `A` or `B` has real measure `0`, one of the two sets can be taken empty.
  rcases (measureReal_nonneg (μ := μ) (s := A)).eq_or_lt with hA0 | hA0
  · exact ⟨∅, empty_subset _, B, subset_rfl, .empty, hB, by simp [← hA0],
      mul_le_of_le_one_left measureReal_nonneg (by linarith), by simp⟩
  rcases (measureReal_nonneg (μ := ν) (s := B)).eq_or_lt with hB0 | hB0
  · exact ⟨A, subset_rfl, ∅, empty_subset _, hA, .empty,
      mul_le_of_le_one_left measureReal_nonneg (by linarith), by simp [← hB0], by simp⟩
  -- Otherwise apply the lemma for probability measures to the conditional measures.
  have hA' := ENNReal.toReal_pos_iff.1 hA0
  have hB' := ENNReal.toReal_pos_iff.1 hB0
  have := cond_isProbabilityMeasure_of_finite hA'.1.ne' hA'.2.ne
  have := cond_isProbabilityMeasure_of_finite hB'.1.ne' hB'.2.ne
  obtain ⟨X', Y', hX', hY', hμ, hν, h⟩ := exists_forall_le_measureReal_paths (μ := μ[|A])
    (ν := ν[|B]) hE (δ := δ) (by
      rw [measureReal_cond_prod_cond hA hB]
      field_simp
      linarith)
  rw [cond_real_apply hA.nullMeasurableSet, le_div_iff₀ hA0] at hμ
  rw [cond_real_apply hB.nullMeasurableSet, le_div_iff₀ hB0] at hν
  refine ⟨A ∩ X', inter_subset_left, B ∩ Y', inter_subset_left, hA.inter hX', hB.inter hY',
    hμ, hν, fun x hx y hy ↦ ?_⟩
  have hxy := h x hx.2 y hy.2
  rw [measureReal_cond_prod_cond hB hA, ← mul_assoc, ← mul_inv, inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hxy
  rwa [mul_comm (μ.real A)]

end MeasureTheory
