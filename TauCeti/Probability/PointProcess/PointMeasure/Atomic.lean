/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.PointMeasure.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic

/-!
# Atomic decomposition of point measures

A sigma-finite point measure on a standard Borel space is a sum of unit masses
indexed by the initial segment of the naturals of length its total count.
Repeated occurrences at the same location are counted with multiplicity.

## References

* O. Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017, Lemma 1.6.
* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press,
  2018, Corollary 6.5.
-/

public section

open MeasureTheory Set

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [StandardBorelSpace S]

/-- Every sigma-finite point measure is a sum of Dirac masses indexed by its total count.
The index type is empty for count zero and contains every natural number for infinite count. -/
theorem exists_eq_sum_dirac (ξ : PointMeasure S) [SigmaFinite (ξ : Measure S)] :
    ∃ x : {n : ℕ // (n : ℕ∞) < ξ.count univ} → S,
      (ξ : Measure S) = Measure.sum (fun i ↦ Measure.dirac (x i)) := by
  have h := Measure.IsIntegerValued.exists_eq_sum_dirac_lt_floor
    (μ := (ξ : Measure S)) ξ.isIntegerValued
  rwa [← ξ.coe_count univ, ENat.floor_natCast] at h

end TauCeti.PointMeasure
