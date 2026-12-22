/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Separation
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded

/-!
# Examples: parametrizations, finite nets and total boundedness

Checks of the estimates of the Gromov–Hausdorff–Prokhorov distance for spaces with a common
parametrization, of the approximation by finite nets, and of the total boundedness criterion. They
include spaces for which the conclusions fail without the density or the covering hypothesis.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal unitInterval

namespace TauCeti.Examples.GromovHausdorffProkhorov

section Parametrization

/-- The unit interval and its reflection, parametrized by the unit interval, are at distance `0`. -/
example :
    ghpDist ((volume : Measure I).map id) ((volume : Measure I).map unitInterval.symm) ≤ 0 := by
  have h := ghpDist_le_of_denseRange (m := (volume : Measure I)) (p := id) (q := unitInterval.symm)
    (η := 0) aemeasurable_id unitInterval.continuous_symm.measurable.aemeasurable denseRange_id
    unitInterval.symm_involutive.surjective.denseRange fun s t ↦ by
      rw [Subtype.dist_eq (unitInterval.symm s), unitInterval.coe_symm_eq,
        unitInterval.coe_symm_eq, dist_sub_left]
      simp [Subtype.dist_eq]
  simpa using h

/-- Lifting the unit interval to a higher universe does not move it. -/
example : ghpEDist ((volume : Measure I).map id)
    ((volume : Measure I).map (ULift.up.{1} : I → ULift I)) ≤ 0 := by
  simpa using ghpEDist_map_le_of_denseRange (m := (volume : Measure I)) (η := 0) aemeasurable_id
    measurable_up.aemeasurable denseRange_id ULift.up_surjective.denseRange fun s t ↦ by
      simp [ULift.dist_eq]

/-- The density hypothesis is needed: the constant maps of a point to a point and to `0 : I` have
the same induced distances, but the two images are at positive distance. -/
example : ghpEDist (Measure.dirac ()) (Measure.dirac (0 : I)) ≠ 0 := by
  rw [ne_eq, ghpEDist_eq_zero_iff, areMeasuredIsometric_iff]
  rintro ⟨e, -⟩
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm (0 : I)) (e.symm 1)))

/-- The inclusion of the point `0` in the unit interval preserves distances and has a `1`-dense
range, so the point and `([0, 1], δ₀)` are at distance at most `1`. -/
example : ghpEDist (Measure.dirac ()) (Measure.dirac (0 : I)) ≤ 1 := by
  have h := ghpEDist_le_of_approx (μ := Measure.dirac ()) (ν := Measure.dirac (0 : I))
    (f := fun _ ↦ 0) measurable_const.aemeasurable (δ := 0) (r := 1) (ρ := 0) (by simp)
    (fun y ↦ (infEDist_le_edist_of_mem (mem_range_self ())).trans ?_)
    (by simp)
  · simpa using h
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ENNReal.ofReal_le_one]
    simpa [abs_of_nonneg y.property.1] using y.property.2

/-- Approximate isometries include the identity, for which the bound is the Lévy–Prokhorov one. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) : ghpEDist μ ν ≤ levyProkhorovEDist μ ν := by
  simpa using ghpEDist_le_of_approx (μ := μ) (ν := ν) (f := id) aemeasurable_id (δ := 0) (r := 0)
    (by simp) (fun y ↦ (infEDist_zero_of_mem (mem_range_self y)).le) (by rw [Measure.map_id])

/-- Two labels may have the same image: two labels at distance `0` in one space and `a` in the other
give spaces, a point and a pair of points, at distance at most `a`. -/
example (m : Measure Bool) {a : ℝ} (ha : 0 ≤ a) :
    ghpDist (m.map fun _ ↦ ()) (m.map (rangeFactorization fun b : Bool ↦ cond b a 0)) ≤ a := by
  have h := ghpDist_le_of_denseRange (m := m) (p := fun _ ↦ ())
    (q := rangeFactorization fun b : Bool ↦ cond b a 0) (η := a / 2)
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
    (Function.surjective_to_subsingleton _).denseRange rangeFactorization_surjective.denseRange
    fun s t ↦ by cases s <;> cases t <;> simp [Subtype.dist_eq, abs_of_nonneg, ha, mul_div_cancel₀]
  linarith

end Parametrization

section FiniteNet

/-- The midpoints of the `n` equal cells of the unit interval are within `1 / (2 * n)` of every
point, so they carry a probability measure within `1 / n` of Lebesgue measure. -/
example {n : ℕ} (hn : 0 < n) {s : Finset I}
    (hs : ∀ k < n, ∃ y ∈ s, (y : ℝ) = (2 * k + 1) / (2 * n)) :
    ∃ ν : ProbabilityMeasure s,
      ghpEDist (ν : Measure s) (volume : Measure I) ≤ ENNReal.ofReal (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ENNReal.ofReal (1 / n) = 2 * ENNReal.ofReal (1 / (2 * n)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
    congr 1
    field_simp
  rw [h]
  refine exists_probabilityMeasure_ghpEDist_le _ fun x ↦ ?_
  obtain ⟨y, hy, hyk⟩ := hs _ (unitInterval.cellIdx_lt hn x)
  refine ⟨y, hy, ?_⟩
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq, hyk]
  refine ENNReal.ofReal_le_ofReal (abs_le.2 ?_)
  have h₁ := (div_le_iff₀ hn').1 (unitInterval.cellIdx_div_le n x)
  have h₂ := (le_div_iff₀ hn').1 (unitInterval.le_cellIdx_add_one_div hn x)
  constructor
  · rw [← sub_nonneg]
    field_simp
    linarith
  · rw [← sub_nonneg]
    field_simp
    linarith

end FiniteNet

section TotallyBounded

/-- The probability measures on one compact carrier form a totally bounded family. -/
example {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ t : Set (ProbabilityMeasure X), t.Finite ∧
      ∀ μ : ProbabilityMeasure X, ∃ ν ∈ t, ghpEDist (μ : Measure X) (ν : Measure X) < ε := by
  refine exists_finite_forall_exists_ghpEDist_lt (M := 1) (C := diam (univ : Set X))
    (fun μ ↦ prob_le_one) (fun _ x y ↦ dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial)
    (fun r hr ↦ ?_) hε
  obtain ⟨s, hs, hcov⟩ := EMetric.totallyBounded_iff.1 (isCompact_univ (X := X)).totallyBounded r
    hr.bot_lt
  refine ⟨hs.toFinset.card, fun _ ↦ ⟨hs.toFinset, le_rfl, fun x ↦ ?_⟩⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
  exact ⟨y, hs.mem_toFinset.2 hy, (mem_eball.1 hxy).le⟩

/-- A space whose distinct points are all at distance `1` has at most as many points as any finite
space at Gromov–Hausdorff–Prokhorov distance less than `1 / 2` from it: a point of the finite space
cannot be close to two of its points. -/
theorem natCard_le_of_ghpEDist_lt {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [Finite Y]
    (hX : Pairwise fun x x' : X ↦ dist x x' = 1)
    {μ : Measure X} {ν : Measure Y} (h : ghpEDist μ ν < 1 / 2) : Nat.card X ≤ Nat.card Y := by
  obtain ⟨f, hf, hlt⟩ := ghpEDist_lt_iff.1 h
  obtain ⟨r, hfr, hr⟩ := exists_between hlt
  rw [ghpCost_def] at hfr
  obtain ⟨hC, hD⟩ := isCorrespondence_and_distortion_le_two_mul_of_hausdorffEDist_lt hf
    (le_self_add.trans_lt hfr)
  choose g hg using (isCorrespondence_iff.1 hC).1
  refine Nat.card_le_card_of_injective g fun x x' hxx' ↦ by_contra fun hne ↦ ?_
  have h1 := (ofReal_abs_dist_sub_dist_le_distortion (hg x) (hg x')).trans hD
  have h2 : 2 * r < 1 := by
    rw [mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (by simp) (by simp)).1 hr
  simp [hX hne, hxx'] at h1
  exact h1.not_gt h2

/-- The vertices of the standard simplex in the supremum distance: `n` points whose mutual
distances are all `1`. -/
abbrev Vertices (n : ℕ) : Type := range fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℝ)

/-- Distinct vertices are at distance `1`. -/
theorem pairwise_dist_vertices (n : ℕ) :
    Pairwise fun x y : Vertices n ↦ dist x y = 1 := by
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (by simp [h])
  refine le_antisymm ((dist_pi_le_iff zero_le_one).2 fun k ↦ ?_) ?_
  · by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  · rw [Subtype.dist_eq]
    simpa [hij] using
      dist_le_pi_dist (Pi.single i 1 : Fin n → ℝ) (Pi.single j 1) i

/-- There are `n` vertices. -/
theorem natCard_vertices (n : ℕ) : Nat.card (Vertices n) = n := by
  rw [Nat.card_range_of_injective fun i j h ↦ (Pi.single_left_injective one_ne_zero h : i = j)]
  simp

/-- The covering hypothesis is needed: the spaces of `n` points at mutual distances `1` have
bounded distances, but no finite number of them approximates all others within `1 / 2`, whatever
their measures. -/
example (μ : ∀ n, Measure (Vertices n)) :
    ¬ ∃ t : Set ℕ, t.Finite ∧ ∀ n, ∃ m ∈ t, ghpEDist (μ n) (μ m) < 1 / 2 := by
  rintro ⟨t, ht, h⟩
  obtain ⟨N, hN⟩ := ht.bddAbove
  obtain ⟨m, hm, hlt⟩ := h (N + 1)
  have hle := natCard_le_of_ghpEDist_lt (pairwise_dist_vertices _) hlt
  rw [natCard_vertices, natCard_vertices] at hle
  exact absurd (hN hm) (by omega)

end TotallyBounded

end TauCeti.Examples.GromovHausdorffProkhorov
