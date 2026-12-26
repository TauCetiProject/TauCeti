/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds

/-!
# Examples for continuous maps to and from the Gromov–Hausdorff–Prokhorov space

On a fixed compact carrier, moving an atom moves the class by at most as much, and the probability
measures give a compact set of classes. The unit interval with the Dirac mass at `0` or at `1/2`
gives two classes with the same carrier, at distance `1/2`. So forgetting the measure is not
injective, and a sequence of classes with constant carrier may diverge.

Random compact metric probability spaces are measurable maps to `TauCeti.GHPSpace`. A measurable
family of measures on one carrier gives such a map. The carrier of a random class is random, and
convergence in law passes to the carriers. Measurable maps to `TauCeti.GHPSpace` need not be
continuous, even after forgetting the measure.
-/

public section

open MeasureTheory Filter Topology
open unitInterval (half)
open scoped unitInterval

namespace TauCeti

section FixedCarrier

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X]

/-- Moving an atom moves the class by at most as much. -/
example (x y : X) :
    edist (toGHPSpace X (diracProba x)) (toGHPSpace X (diracProba y)) ≤ edist x y := by
  rw [ProbabilityMeasure.edist_toGHPSpace]
  exact (ghpEDist_le_levyProkhorovEDist _ _).trans (by simp)

/-- If the atoms converge, so do the classes. For instance `X` may be `[0, 1]` and the atoms
`1 / n`. -/
example {x : ℕ → X} {y : X} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ toGHPSpace X (diracProba (x n))) atTop (𝓝 (toGHPSpace X (diracProba y))) :=
  ((continuous_toGHPSpace.comp continuous_diracProba).tendsto y).comp h

/-- The probability measures on one compact carrier give a compact set of classes. -/
example : IsCompact (Set.range (toGHPSpace X)) :=
  isCompact_range continuous_toGHPSpace

/-- A measurable family of probability measures on one carrier gives a random class. -/
example {Ω : Type*} [MeasurableSpace Ω] {κ : Ω → ProbabilityMeasure X} (hκ : Measurable κ) :
    Measurable fun ω ↦ toGHPSpace X (κ ω) :=
  continuous_toGHPSpace.measurable.comp hκ

end FixedCarrier

/-- Under a constant map to `[0, 1]`, every probability measure gives `[0, 1]` with a Dirac mass.
The carrier is not the image of the map, so this is not the class of a point. -/
example {S : Type*} [MeasurableSpace S] (m : ProbabilityMeasure S) (x : I) :
    toGHPSpace I (m.map fun _ ↦ x) = toGHPSpace I (diracProba x) ∧
      toGHPSpace I (m.map fun _ ↦ x) ≠ toGHPSpace Unit (diracProba ()) := by
  refine ⟨congrArg _ (ProbabilityMeasure.toMeasure_injective (by simp)), fun h ↦ ?_⟩
  obtain ⟨e, -⟩ := areMeasuredIsometric_iff.1 (toGHPSpace_eq_toGHPSpace_iff.1 h)
  exact not_subsingleton I e.injective.subsingleton

section Midpoint

/-- The unit interval with the Dirac mass at the end `0` or at the midpoint gives two classes at
distance at least `1/2`. By the first example of this file, the distance is `1/2`. -/
theorem inv_two_le_edist_toGHPSpace_zero_half :
    2⁻¹ ≤ edist (toGHPSpace I (diracProba 0)) (toGHPSpace I (diracProba half)) := by
  -- The distance to the class of a point is at least `1` for the first class.
  have h0 : 1 ≤ edist (toGHPSpace I (diracProba 0)) (toGHPSpace Unit (diracProba ())) := by
    rw [ProbabilityMeasure.edist_toGHPSpace, diracProba_toMeasure, diracProba_toMeasure,
      ghpEDist_dirac_dirac_of_subsingleton]
    exact le_min (le_iSup_of_le 1 (by rw [Subtype.edist_eq]; simp [edist_dist])) le_add_self
  -- It is at most `1/2` for the second one.
  have h1 : edist (toGHPSpace I (diracProba half)) (toGHPSpace Unit (diracProba ())) ≤ 2⁻¹ := by
    rw [ProbabilityMeasure.edist_toGHPSpace, diracProba_toMeasure, diracProba_toMeasure,
      ghpEDist_dirac_dirac_of_subsingleton]
    refine (min_le_left _ _).trans (iSup_le fun z ↦ ?_)
    have hz : |(half : ℝ) - z| ≤ 1 / 2 := by grind [unitInterval.coe_half]
    rw [Subtype.edist_eq, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hz)
  refine (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.2 two_ne_zero)).1 ?_
  rw [ENNReal.inv_two_add_inv_two]
  exact h0.trans ((edist_triangle _ _ _).trans (add_le_add le_rfl h1))

/-- The unit interval with the Dirac mass at `0` or at the midpoint gives two different classes. -/
theorem toGHPSpace_zero_ne_half :
    toGHPSpace I (diracProba 0) ≠ toGHPSpace I (diracProba half) :=
  edist_pos.1 (inv_two_le_edist_toGHPSpace_zero_half.trans_lt' (by simp))

/-- Forgetting the measure is not injective. -/
example : ¬ Function.Injective GHPSpace.toGHSpace := fun h ↦
  toGHPSpace_zero_ne_half (h (by simp))

/-- The classes of `[0, 1]` with a Dirac mass alternately at `0` and at `1/2` have constant
carrier and do not converge. -/
example :
    let p (n : ℕ) : GHPSpace := toGHPSpace I (diracProba (if Even n then 0 else half))
    (∀ n, (p n).toGHSpace = GromovHausdorff.toGHSpace I) ∧ ¬ ∃ q, Tendsto p atTop (𝓝 q) := by
  refine ⟨fun n ↦ by simp, fun ⟨q, hq⟩ ↦ toGHPSpace_zero_ne_half ?_⟩
  have h0 := hq.comp (tendsto_id.const_mul_atTop' two_pos)
  have h1 := ((tendsto_add_atTop_iff_nat 1).2 hq).comp (tendsto_id.const_mul_atTop' two_pos)
  simp only [Function.comp_def, id_eq, even_two_mul, Nat.not_even_two_mul_add_one, ite_true,
    ite_false, tendsto_const_nhds_iff] at h0 h1
  exact h0.trans h1.symm

end Midpoint

section RandomClasses

/-- The carrier of a random class is a random element of the Gromov–Hausdorff space. -/
example [MeasurableSpace GromovHausdorff.GHSpace] [BorelSpace GromovHausdorff.GHSpace]
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → GHPSpace} (hP : Measurable P) :
    Measurable fun ω ↦ (P ω).toGHSpace :=
  GHPSpace.continuous_toGHSpace.measurable.comp hP

/-- Convergence in law of random classes implies convergence in law of their carriers. -/
example [MeasurableSpace GromovHausdorff.GHSpace] [BorelSpace GromovHausdorff.GHSpace]
    {P : ℕ → ProbabilityMeasure GHPSpace} {P₀ : ProbabilityMeasure GHPSpace}
    (h : Tendsto P atTop (𝓝 P₀)) :
    Tendsto (fun n ↦ (P n).map GHPSpace.toGHSpace) atTop (𝓝 (P₀.map GHPSpace.toGHSpace)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h GHPSpace.continuous_toGHSpace

/-- The map to the class of `[0, 1]` with the Dirac mass at `0` on `[0, ∞)`, and to the class of a
point elsewhere, is measurable. It is discontinuous at `0`, even after forgetting the measure. -/
example :
    let P (t : ℝ) : GHPSpace :=
      if 0 ≤ t then toGHPSpace I (diracProba 0) else toGHPSpace Unit (diracProba ())
    Measurable P ∧ ¬ ContinuousAt P 0 ∧ ¬ ContinuousAt (fun t ↦ (P t).toGHSpace) 0 := by
  intro P
  have h : ¬ ContinuousAt (fun t ↦ (P t).toGHSpace) 0 := fun h ↦ by
    have hlt : ∀ᶠ t in 𝓝[<] (0 : ℝ), (P t).toGHSpace = GromovHausdorff.toGHSpace Unit :=
      eventually_mem_nhdsWithin.mono fun t ht ↦ by simp [P, not_le.2 (Set.mem_Iio.1 ht)]
    have h0 := tendsto_nhds_unique_of_eventuallyEq (h.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds hlt
    have h1 : GromovHausdorff.toGHSpace I = GromovHausdorff.toGHSpace Unit := by
      simpa [P] using h0
    obtain ⟨e⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.1 h1
    exact not_subsingleton I e.injective.subsingleton
  exact ⟨.ite measurableSet_Ici measurable_const measurable_const,
    fun hP ↦ h (GHPSpace.continuous_toGHSpace.continuousAt.comp hP), h⟩

end RandomClasses

end TauCeti
