/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.PointMeasure.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.SetTheory.Cardinal.Finite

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
open scoped ENNReal

namespace TauCeti.PointMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [StandardBorelSpace S]

/-- Every sigma-finite point measure is a sum of Dirac masses indexed by its total count.
The index type is empty for count zero and contains every natural number for infinite count. -/
theorem exists_eq_sum_dirac (ξ : PointMeasure S) [SigmaFinite (ξ : Measure S)] :
    ∃ x : {n : ℕ // (n : ℕ∞) < ξ.count univ} → S,
      (ξ : Measure S) = Measure.sum (fun i ↦ Measure.dirac (x i)) := by
  let μ : Measure S := ξ
  let ι := Σ x : μ.positiveSingletons, Fin ⌊(μ {(x : S)}).toNNReal⌋₊
  let f : ι → S := fun p ↦ (p.1 : S)
  have := μ.countable_positiveSingletons.to_subtype
  have hsum : μ = Measure.sum (fun i ↦ Measure.dirac (f i)) :=
    ξ.isIntegerValued.eq_sum_dirac
  have hcount : ξ.count univ = ENat.card ι := ENat.toENNReal_inj.1 <| calc
    (ξ.count univ : ℝ≥0∞) = μ univ := ξ.coe_count univ
    _ = ∑' _ : ι, (1 : ℝ≥0∞) := by
      conv_lhs => rw [hsum]
      simp [Measure.sum_apply _ MeasurableSet.univ]
    _ = ENat.card ι := ENNReal.tsum_one
  have hcard (k : ℕ∞) : ENat.card {n : ℕ // (n : ℕ∞) < k} = k := by
    induction k using ENat.recTopCoe with
    | top =>
      rw [ENat.card_congr (Equiv.subtypeUnivEquiv ENat.natCast_lt_top),
        ENat.card_eq_top_of_infinite]
    | coe k =>
      let e : {n : ℕ // (n : ℕ∞) < (k : ℕ∞)} ≃ Fin k :=
        (Equiv.subtypeEquivRight fun _ ↦ ENat.natCast_lt_natCast).trans Fin.equivSubtype.symm
      rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  obtain ⟨e⟩ := nonempty_equiv_of_enatCard_eq ((hcard (ξ.count univ)).trans hcount)
  exact ⟨f ∘ e, hsum.trans (Measure.sum_comp_equiv e _).symm⟩

end TauCeti.PointMeasure
