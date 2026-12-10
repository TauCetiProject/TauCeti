/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Measure.DyadicLevel
import Mathlib.Order.Setoid.Partition
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
import TauCeti.MeasureTheory.Measure.DyadicLevel.BinaryCode
import TauCeti.MeasureTheory.Measure.Partition

/-!
# Conditional expectations onto dyadic levels as prefix averages

Let the levels `ℱ 0, …, ℱ n` of a filtration be dyadic levels of `μ` (`TauCeti.DyadicLevel`):
level `j` is generated up to null sets by `2 ^ k j` cells of mass `2⁻¹ ^ k j`. Coding the cells of
the finest level by binary words compatibly with the coarser levels
(`TauCeti.exists_ancestor_binaryCode`) gives measurable bits, one system for all integrable
functions, such that the conditional expectation onto `ℱ j` is almost everywhere the average over
the prefix cell of length `k j` of the point (`TauCeti.exists_bit_condExp_ae_eq_setAverage`).
So the filtration agrees, at the times `k j`, with the filtration of the first bits.

## Main results

* `TauCeti.exists_bit_condExp_ae_eq_setAverage`: conditional expectations onto dyadic levels are
  averages over the prefix cells of one system of measurable bits.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.6.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Conditional expectations onto dyadic levels as prefix averages.** If the levels `ℱ 0, …, ℱ n`
of a filtration are dyadic levels of `μ`, there are measurable bits whose prefix cells of length
`j ≤ k n` have mass `2⁻¹ ^ j`, with `k` monotone, such that the conditional expectation onto `ℱ j`
of an integrable function is almost everywhere its average over the prefix cells of length `k j`. -/
theorem exists_bit_condExp_ae_eq_setAverage {F : Filtration ℕ m} {n : ℕ}
    (hdy : ∀ j ≤ n, DyadicLevel μ (F j)) :
    ∃ (k : ℕ → ℕ) (bit : ℕ → Ω → Bool), Monotone k ∧ (∀ t, Measurable (bit t)) ∧
      (∀ j ≤ k n, ∀ e : Fin j → Bool, μ {ω | ∀ t : Fin j, bit t ω = e t} = 2⁻¹ ^ j) ∧
      ∀ j ≤ n, ∀ u : Ω → E, Integrable u μ → μ[u | F j] =ᵐ[μ]
        fun ω => ⨍ x in {x | ∀ t : Fin (k j), bit t x = bit t ω}, u x ∂μ := by
  classical
  have := (hdy 0 n.zero_le).isProbabilityMeasure (F.le 0)
  -- The cells of the levels, frozen after time `n`, and their binary codes.
  choose k D hD hdisj hcover hae using
    fun j => dyadicLevel_iff.1 (hdy (min j n) (min_le_right j n))
  have hDm (j i) : MeasurableSet (D j i) := F.le _ _ (hD j i).1
  obtain ⟨hk, anc, hanc, c, hc⟩ := exists_ancestor_binaryCode hDm (fun j i => (hD j i).2) hdisj
    hcover (fun i j hij b => hae j _ (F.mono (min_le_min_right n hij) _ (hD i b).1)) n
  -- The finest cell containing a point, and the bits coding it.
  let P : IndexedPartition (D n) := .mk' (D n) (hdisj n)
    (fun a => nonempty_of_measure_ne_zero (μ := μ) (by simp [(hD n a).2]))
    fun ω => mem_iUnion.1 ((hcover n).symm ▸ mem_univ ω : ω ∈ ⋃ a, D n a)
  have hpre (a) : P.index ⁻¹' {a} = D n a := by
    ext ω
    exact P.mem_iff_index_eq.symm
  obtain ⟨bit, hbitm, hcell, hmass⟩ := exists_bit_of_equiv
    (measurable_to_countable' fun a => hpre a ▸ hDm n a) (fun a => hpre a ▸ (hD n a).2) c
  refine ⟨k, bit, hk, hbitm, hmass, fun j hj u hu => ?_⟩
  -- Both sides are a.e. the average of `u` over the cell of `ℱ j` containing the point.
  refine (condExp_ae_eq_sum_indicator_setAverage (F.le j)
    (fun i => F.mono (min_le_left j n) _ (hD j i).1) (hdisj j)
    (fun A hA => hae j A (by rwa [min_eq_left hj])) hu).trans ?_
  filter_upwards [ae_all_iff.2 fun a => hanc j n hj a] with ω hω
  rw [Finset.sum_indicator_apply_of_mem ((hdisj j).set_pairwise _) (Finset.mem_univ _)
    (hω (P.index ω) (P.mem_index ω)), hcell (k j) (hk hj) ω]
  refine setAverage_congr ((ae_eq_biUnion_preimage_of_ae_subset (hdisj j)
    (EventuallyEqSet.of_eq (hcover n)) (hanc j n hj) _).trans (EventuallyEqSet.of_eq ?_))
  ext x
  simp only [← hpre, mem_iUnion, mem_preimage, mem_singleton_iff, exists_prop,
    exists_eq_right', mem_ofPred_eq, hc j hj]
  -- Letters below `k j` of a word of length `k n`, indexed in `Fin (k n)` or in `Fin (k j)`.
  refine ⟨fun h t => h _ ((Fin.val_castLE _ t).symm ▸ t.isLt), fun h t ht => ?_⟩
  simpa only [Fin.castLE_mk] using h ⟨t, ht⟩

end TauCeti
