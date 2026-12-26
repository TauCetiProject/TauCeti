/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Parametrization
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.TotallyBounded
import TauCeti.Topology.MetricSpace.GromovHausdorff.Compactness

/-!
# Examples: parametrizations, finite nets and total boundedness

Checks of the estimates of the Gromov–Hausdorff–Prokhorov distance for spaces with a common
parametrization, of the approximation by finite nets, and of the total boundedness criterion. They
include spaces for which the conclusions fail without the density or the covering hypothesis, among
them a sequence of spaces of diameter at most `1` whose classes have no convergent subsequence.
-/

public section

open MeasureTheory Set Metric Filter
open scoped ENNReal unitInterval Topology

namespace TauCeti.Examples.GromovHausdorffProkhorov

section Parametrization

/-- The unit interval and its reflection, parametrized by the unit interval, are at distance `0`. -/
example :
    ghpDist ((volume : Measure I).map id) ((volume : Measure I).map unitInterval.symm) ≤ 0 := by
  have h := AEMeasurable.ghpDist_le_of_denseRange (m := (volume : Measure I)) (p := id)
    (q := unitInterval.symm) (η := 0) aemeasurable_id
    unitInterval.continuous_symm.measurable.aemeasurable denseRange_id
    unitInterval.symm_involutive.surjective.denseRange fun s t ↦ by
      rw [Subtype.dist_eq (unitInterval.symm s), unitInterval.coe_symm_eq,
        unitInterval.coe_symm_eq, dist_sub_left]
      simp [Subtype.dist_eq]
  simpa using h

/-- Lifting the unit interval to a higher universe does not move it. -/
example : ghpEDist ((volume : Measure I).map id)
    ((volume : Measure I).map (ULift.up.{1} : I → ULift I)) ≤ 0 := by
  simpa using AEMeasurable.ghpEDist_map_le_of_denseRange (m := (volume : Measure I)) (η := 0)
    aemeasurable_id measurable_up.aemeasurable denseRange_id
    ULift.up_surjective.denseRange fun s t ↦ by
      simp [ULift.edist_eq]

/-- The density hypothesis is needed: the constant maps of a point to a point and to `0 : I` have
the same induced distances, but the two images are at positive distance. -/
example : ghpEDist (Measure.dirac ()) (Measure.dirac (0 : I)) ≠ 0 := by
  rw [ne_eq, ghpEDist_eq_zero_iff, areMeasuredIsometric_iff]
  rintro ⟨e, -⟩
  exact zero_ne_one (e.symm.injective (Subsingleton.elim (e.symm (0 : I)) (e.symm 1)))

/-- The inclusion of the point `0` in the unit interval preserves distances and has a `1`-dense
range, so the point and `([0, 1], δ₀)` are at distance at most `1`. -/
example : ghpEDist (Measure.dirac ()) (Measure.dirac (0 : I)) ≤ 1 := by
  have h := AEMeasurable.ghpEDist_le_of_approx (μ := Measure.dirac ()) (ν := Measure.dirac (0 : I))
    (f := fun _ ↦ 0) measurable_const.aemeasurable (δ := 0) (r := 1) (ρ := 0) (by simp)
    (fun y ↦ (infEDist_le_edist_of_mem (mem_range_self ())).trans ?_)
    (by simp)
  · simpa using h
  · rw [edist_dist, Subtype.dist_eq, Real.dist_eq, ENNReal.ofReal_le_one]
    simpa [abs_of_nonneg y.property.1] using y.property.2

/-- Approximate isometries include the identity, for which the bound is the Lévy–Prokhorov one. -/
example {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ ν : Measure X) : ghpEDist μ ν ≤ levyProkhorovEDist μ ν := by
  simpa using AEMeasurable.ghpEDist_le_of_approx (μ := μ) (ν := ν) (f := id) aemeasurable_id
    (δ := 0) (r := 0) (by simp) (fun y ↦ (infEDist_zero_of_mem (mem_range_self y)).le)
    (by rw [Measure.map_id])

/-- Two labels may have the same image: two labels at distance `0` in one space and `a` in the other
give spaces, a point and a pair of points, at distance at most `a`. -/
example (m : Measure Bool) {a : ℝ} (ha : 0 ≤ a) :
    ghpDist (m.map fun _ ↦ ()) (m.map (rangeFactorization fun b : Bool ↦ cond b a 0)) ≤ a := by
  have h := AEMeasurable.ghpDist_le_of_denseRange (m := m) (p := fun _ ↦ ())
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
  refine Measure.exists_probabilityMeasure_ghpEDist_le _ fun x ↦ ?_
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

/-- The vertices of the standard simplex in the supremum distance: `n` points whose mutual
distances are all `1`. -/
abbrev Vertices (n : ℕ) : Type := range fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℝ)

/-- Distinct vertices are at distance `1`. -/
theorem pairwise_dist_vertices {n : ℕ} :
    Pairwise fun x y : Vertices n ↦ dist x y = 1 := by
  rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne
  have hij : i ≠ j := fun h ↦ hne (by simp [h])
  rw [Subtype.dist_eq]
  refine le_antisymm ((dist_pi_le_iff zero_le_one).2 fun k ↦ ?_) ?_
  · by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  · simpa [hij] using
      dist_le_pi_dist (Pi.single i 1 : Fin n → ℝ) (Pi.single j 1) i

/-- There are `n` vertices. -/
theorem natCard_vertices {n : ℕ} : Nat.card (Vertices n) = n := by
  rw [Nat.card_range_of_injective fun i j h ↦ (Pi.single_left_injective one_ne_zero h : i = j)]
  simp

/-- The space of `n` points at mutual distances `1` is at distance at least `1 / 2` from the space
of `m` such points when `m < n`, whatever their measures. -/
theorem half_le_ghpEDist_vertices {m n : ℕ} (hmn : m < n) (μ : Measure (Vertices n))
    (ν : Measure (Vertices m)) : 1 / 2 ≤ ghpEDist μ ν := by
  by_contra! hlt
  have hX : Pairwise fun x y : Vertices n ↦ 1 ≤ edist x y := fun x y hne ↦ by
    simp [edist_dist, pairwise_dist_vertices hne]
  have hle := (hX.finite_and_natCard_le_of_ghpEDist_lt hlt).2
  rw [natCard_vertices, natCard_vertices] at hle
  exact hle.not_gt hmn

/-- The covering hypothesis is needed: the spaces of `n` points at mutual distances `1` have
bounded distances, but no finite number of them approximates all others within `1 / 2`, whatever
their measures. -/
example (μ : ∀ n, Measure (Vertices n)) :
    ¬ ∃ t : Set ℕ, t.Finite ∧ ∀ n, ∃ m ∈ t, ghpEDist (μ n) (μ m) < 1 / 2 := by
  rintro ⟨t, ht, h⟩
  obtain ⟨N, hN⟩ := ht.bddAbove
  obtain ⟨m, hm, hlt⟩ := h (N + 1)
  exact (half_le_ghpEDist_vertices (Nat.lt_succ_of_le (hN hm)) _ _).not_gt hlt

/-- The classes of all probability measures on one compact carrier form a totally bounded set: they
have a single carrier. -/
example {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] : TotallyBounded (range (toGHPSpace X)) :=
  totallyBounded_range_toGHPSpace_iff.2 <|
    (finite_range_const (c := GromovHausdorff.toGHSpace X)).totallyBounded

/-- The classes of the spaces of `n + 1` points at mutual distances `1` have no convergent
subsequence, whatever the probability measures: balls of radius `1` contain a single point. -/
example (μ : ∀ n, ProbabilityMeasure (Vertices (n + 1))) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (p : GHPSpace) :
    ¬ Tendsto (fun n ↦ toGHPSpace (Vertices (φ n + 1)) (μ (φ n))) atTop (𝓝 p) := by
  intro h
  obtain ⟨-, hN⟩ := totallyBounded_range_toGHSpace_iff.1 <|
    totallyBounded_range_toGHPSpace_iff.1 h.cauchySeq.totallyBounded_range
  obtain ⟨N, hN⟩ := hN 1 one_pos
  obtain ⟨s, hs, hcov⟩ := hN N
  have hall (x : Vertices (φ N + 1)) : x ∈ s := by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov (mem_univ x))
    obtain rfl : x = y := by_contra fun hne ↦ (mem_ball.1 hxy).ne (pairwise_dist_vertices hne)
    exact hy
  have hcard : Nat.card (Vertices (φ N + 1)) ≤ s.card := by
    simpa using ncard_le_ncard (fun x _ ↦ hall x : univ ⊆ (s : Set _)) s.finite_toSet
  rw [natCard_vertices] at hcard
  have := hφ.le_apply (x := N)
  omega

end TotallyBounded

end TauCeti.Examples.GromovHausdorffProkhorov
