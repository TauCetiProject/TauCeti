/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.FrechetMean.Basic
public import TauCeti.Topology.MetricSpace.CATZero.Circumcenter

/-!
# Chebyshev centers of sums of Dirac masses

For a set `S`, place a unit mass at each of its points. The Chebyshev radius of this measure
at `x` is the supremum of the distances from `x` to the points of `S`. This works even for
uncountable sets, since closed balls are measurable and a bound holds almost everywhere
exactly when it holds at each indexed point.

Thus the Chebyshev centers are precisely the circumcenters of `S` when `S` is bounded.
In a complete CAT(0) metric space, `TauCeti.existsUnique_circumcenter` gives a unique such
center for every nonempty bounded set. No separability assumption on the space is needed.
-/

public section

open Bornology MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The Chebyshev radius of a sum of Dirac masses is the supremum of the distances to the
indexed points. The family may have repetitions or be empty. -/
theorem chebyshevRadius_sum_dirac {X ι : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (f : ι → X) (x : X) :
    chebyshevRadius (Measure.sum fun i ↦ Measure.dirac (f i)) x = ⨆ i, edist x (f i) := by
  rw [chebyshevRadius_def, eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  have bound (r : ℝ≥0∞) :
      (∀ᵐ y ∂Measure.sum (fun i ↦ Measure.dirac (f i)), edist x y ≤ r) ↔
        ∀ i, edist x (f i) ≤ r := by
    have hm : MeasurableSet {y | edist x y ≤ r} :=
      (isClosed_le (continuous_const.edist continuous_id) continuous_const).measurableSet
    rw [Measure.ae_sum_iff' hm]
    exact forall_congr' fun _ ↦ ae_dirac_iff hm
  exact le_antisymm (essSup_le_of_ae_le _ ((bound _).2 (le_iSup _)))
    (iSup_le ((bound _).1 ae_le_essSup))

section PseudoMetricSpace

variable {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The real value of the Chebyshev radius of a sum of Dirac masses is the circumradius of
the family. For an unbounded family both real values are zero by convention. -/
theorem toReal_chebyshevRadius_sum_dirac (f : ι → X) (x : X) :
    (chebyshevRadius (Measure.sum fun i ↦ Measure.dirac (f i)) x).toReal =
      ⨆ i, dist x (f i) := by
  rw [chebyshevRadius_sum_dirac, ENNReal.toReal_iSup fun _ ↦ edist_ne_top _ _]
  simp only [← dist_edist]

/-- A sum of Dirac masses has finite Chebyshev radius exactly when its points are bounded. -/
@[simp]
theorem chebyshevRadius_sum_dirac_ne_top_iff {f : ι → X} {x : X} :
    chebyshevRadius (Measure.sum fun i ↦ Measure.dirac (f i)) x ≠ ⊤ ↔
      IsBounded (range f) := by
  rw [chebyshevRadius_sum_dirac]
  constructor
  · intro h
    refine (Metric.isBounded_iff_subset_closedBall x).2
      ⟨(⨆ i, edist x (f i)).toReal, range_subset_iff.2 fun i ↦ Metric.mem_closedBall'.2 ?_⟩
    rw [dist_edist]
    exact ENNReal.toReal_mono h (le_iSup (fun j ↦ edist x (f j)) i)
  · exact fun hf ↦ (isBounded_singleton.subset range_const_subset).iSup_edist_ne_top hf

/-- The Chebyshev centers of the measure placing a unit mass at each point of `S` are its
circumcenters if `S` is bounded. An unbounded set gives no Chebyshev centers. -/
theorem isChebyshevCenter_sum_dirac_iff {S : Set X} {c : X} :
    IsChebyshevCenter (Measure.sum fun a : S ↦ Measure.dirac (a : X)) c ↔
      IsBounded S ∧ IsMinOn (fun x : X ↦ ⨆ a : S, dist x a) univ c := by
  rw [isChebyshevCenter_iff, chebyshevRadius_sum_dirac_ne_top_iff, Subtype.range_coe,
    isMinOn_univ_iff]
  refine and_congr_right fun hS ↦ forall_congr' fun y ↦ ?_
  have hfin (x : X) : chebyshevRadius (Measure.sum fun a : S ↦ Measure.dirac (a : X)) x ≠ ⊤ :=
    chebyshevRadius_sum_dirac_ne_top_iff.2 (by rwa [Subtype.range_coe])
  rw [← ENNReal.toReal_le_toReal (hfin c) (hfin y), toReal_chebyshevRadius_sum_dirac,
    toReal_chebyshevRadius_sum_dirac]

end PseudoMetricSpace

/-- In a complete CAT(0) metric space, the sum of the Dirac masses at the points of a
nonempty bounded set has a unique Chebyshev center. -/
theorem existsUnique_isChebyshevCenter_sum_dirac {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [IsCATZeroSpace X] [CompleteSpace X]
    {S : Set X} (hne : S.Nonempty) (hS : IsBounded S) :
    ∃! c, IsChebyshevCenter (Measure.sum fun a : S ↦ Measure.dirac (a : X)) c := by
  simp only [isChebyshevCenter_sum_dirac_iff, hS, true_and]
  exact existsUnique_circumcenter hne hS

end TauCeti
