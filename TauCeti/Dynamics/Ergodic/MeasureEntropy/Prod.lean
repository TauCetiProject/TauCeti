/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Congr
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Factor
import TauCeti.Dynamics.Ergodic.MeasureEntropy.FinitePartition
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Approximation
import TauCeti.MeasureTheory.Measure.ProdApproximation
import TauCeti.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Entropy of product systems

For measure-preserving maps `T` of `(X, μ)` and `S` of `(Y, ν)` with `μ`, `ν` probability
measures, a label `a` on `X` and a label `b` on `Y` give the product label `(a, b)` on `X × Y`.
Under `μ.prod ν` its two coordinates are independent (`ProbabilityTheory.indepFun_prod`), and so
are the itineraries of the two coordinates, so entropies and entropy rates add:
`H(join_n (a, b)) = H(join_n a) + H(join_n b)` and
`h_{μ × ν}(T × S, (a, b)) = h_μ(T, a) + h_ν(S, b)`. Taking suprema gives the lower bound
`h_μ(T) + h_ν(S) ≤ h_{μ × ν}(T × S)` of the product formula.

For any invariant probability on `X × Y`, the coordinate pair of labels has rate at most the sum
of its marginal rates. To pass to all labels, approximate a finite label by a function of two
finite coordinate labels; the cost in entropy rate tends to zero with the disagreement. This
gives the reverse inequality for product measures and gives equality with the second marginal
whenever the first marginal has zero entropy.

## Main results

* `TauCeti.countablePartitionEntropy_iteratedPartitionLabel_prodMap`: the length-`n` itinerary of
  `(a, b)` under `T × S` has entropy `H(join_n a) + H(join_n b)`, from
  `TauCeti.countablePartitionEntropy_prod`.
* `TauCeti.measureEntropy_prodMap_le_add`: entropy under an invariant probability on the product
  is bounded by the sum of the entropies under its marginal measures.
* `TauCeti.measureEntropy_prodMap_id_left`: equality with the second marginal for an identity
  first map, allowing arbitrary dependence.
* `TauCeti.partitionEntropyRate_prodMap`: `h_{μ × ν}(T × S, (a, b)) = h_μ(T, a) + h_ν(S, b)`.
* `TauCeti.measureEntropy_add_le_measureEntropy_prodMap`:
  `h_μ(T) + h_ν(S) ≤ h_{μ × ν}(T × S)`.
* `TauCeti.measureEntropy_prodMap`: `h_{μ × ν}(T × S) = h_μ(T) + h_ν(S)`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory*, 2023, Problem 4.12, p. 131.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X Y ι κ : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y} {μ : Measure X}
  {ν : Measure Y}

/-- The itinerary of the product label under the product map is the pair of the itineraries of
the two coordinates, regrouped. -/
theorem iteratedPartitionLabel_prodMap (T : X → X) (S : Y → Y) (a : X → ι) (b : Y → κ)
    (n : ℕ) :
    iteratedPartitionLabel (Prod.map T S) (fun p ↦ (a p.1, b p.2)) n =
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ ι) (fun _ ↦ κ)).symm ∘
        fun p ↦ (iteratedPartitionLabel T a n p.1, iteratedPartitionLabel S b n p.2) := by
  funext p k
  simp [Prod.map_iterate]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  [MeasurableSpace κ] [MeasurableSingletonClass κ] [Countable κ]

section Product

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Product itineraries.** Under a product of probability measures, the length-`n` itinerary of
a product label under a product map has entropy equal to the sum of the entropies of the
coordinate itineraries, for any measurable maps `T` and `S` (not necessarily measure-preserving).
-/
theorem countablePartitionEntropy_iteratedPartitionLabel_prodMap {T : X → X} {S : Y → Y}
    (hT : Measurable T) (hS : Measurable S) {a : X → ι} {b : Y → κ} (ha : Measurable a)
    (hb : Measurable b) (n : ℕ) :
    countablePartitionEntropy (μ.prod ν)
        (iteratedPartitionLabel (Prod.map T S) (fun p ↦ (a p.1, b p.2)) n) =
      countablePartitionEntropy μ (iteratedPartitionLabel T a n) +
        countablePartitionEntropy ν (iteratedPartitionLabel S b n) := by
  rw [iteratedPartitionLabel_prodMap,
    countablePartitionEntropy_comp_of_injective _ (Equiv.injective _)]
  exact countablePartitionEntropy_prod (measurable_iteratedPartitionLabel hT ha n)
    (measurable_iteratedPartitionLabel hS hb n)

/-- **Rates of product labels.** For measure-preserving maps of probability spaces and
measurable countable labels, the entropy rate of the product label under the product map is the
sum of the rates: `h_{μ × ν}(T × S, (a, b)) = h_μ(T, a) + h_ν(S, b)`. -/
theorem partitionEntropyRate_prodMap {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) {a : X → ι} {b : Y → κ} (ha : Measurable a)
    (hb : Measurable b) :
    partitionEntropyRate (μ.prod ν) (Prod.map T S) (fun p ↦ (a p.1, b p.2)) =
      partitionEntropyRate μ T a + partitionEntropyRate ν S b := by
  have hTS : MeasurePreserving (Prod.map T S) (μ.prod ν) (μ.prod ν) := hT.prod hS
  refine tendsto_nhds_unique
    (tendsto_partitionEntropyRate hTS ((ha.comp measurable_fst).prodMk (hb.comp measurable_snd)))
    ?_
  have h := (tendsto_partitionEntropyRate hT ha).add (tendsto_partitionEntropyRate hS hb)
  refine h.congr fun n ↦ ?_
  rw [countablePartitionEntropy_iteratedPartitionLabel_prodMap hT.measurable hS.measurable ha hb,
    ENNReal.add_div]

/-- **Product lower bound.** For measure-preserving maps of probability spaces, the
Kolmogorov–Sinai entropy of the product map is at least the sum of the entropies:
`h_μ(T) + h_ν(S) ≤ h_{μ × ν}(T × S)`. -/
theorem measureEntropy_add_le_measureEntropy_prodMap {T : X → X} {S : Y → Y}
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S ν ν) :
    measureEntropy μ T + measureEntropy ν S ≤ measureEntropy (μ.prod ν) (Prod.map T S) := by
  have key : ∀ a : X → ℕ, Measurable a ∧ countablePartitionEntropy μ a ≠ ∞ →
      ∀ b : Y → ℕ, Measurable b ∧ countablePartitionEntropy ν b ≠ ∞ →
        partitionEntropyRate μ T a + partitionEntropyRate ν S b ≤
          measureEntropy (μ.prod ν) (Prod.map T S) := fun a ha b hb ↦ by
    rw [← partitionEntropyRate_prodMap hT hS ha.1 hb.1]
    refine partitionEntropyRate_le_measureEntropy_of_countable _
      ((ha.1.comp measurable_fst).prodMk (hb.1.comp measurable_snd)) ?_
    rw [countablePartitionEntropy_prod ha.1 hb.1]
    exact ENNReal.add_ne_top.mpr ⟨ha.2, hb.2⟩
  have hsplit : measureEntropy μ T + measureEntropy ν S =
      (⨆ (a : X → ℕ) (_ : Measurable a ∧ countablePartitionEntropy μ a ≠ ∞),
          partitionEntropyRate μ T a) +
        (⨆ (b : Y → ℕ) (_ : Measurable b ∧ countablePartitionEntropy ν b ≠ ∞),
          partitionEntropyRate ν S b) := by
    simp only [measureEntropy_def, iSup_and]
  rw [hsplit]
  exact ENNReal.biSup_add_biSup_le'
    ⟨fun _ ↦ 0, measurable_const, by simp [countablePartitionEntropy_const]⟩
    ⟨fun _ ↦ 0, measurable_const, by simp [countablePartitionEntropy_const]⟩ key

end Product

section Joining

variable {ρ : Measure (X × Y)}

/-- The rate of a pair of coordinate labels under an invariant probability on a product is at
most the sum of their rates under its marginals. -/
theorem partitionEntropyRate_prodMap_le_add {T : X → X} {S : Y → Y}
    [IsZeroOrProbabilityMeasure ρ]
    (hTS : MeasurePreserving (Prod.map T S) ρ ρ)
    {a : X → ι} {b : Y → κ} (ha : Measurable a) (hb : Measurable b) :
    partitionEntropyRate ρ (Prod.map T S) (fun p ↦ (a p.1, b p.2)) ≤
      partitionEntropyRate (ρ.map Prod.fst) T a + partitionEntropyRate (ρ.map Prod.snd) S b := by
  rcases eq_zero_or_isProbabilityMeasure ρ with rfl | hρ
  · simp [partitionEntropyRate_def, countablePartitionEntropy_zero_measure]
  have hfst := measurable_fst.measurePreserving ρ
  have hsnd := measurable_snd.measurePreserving ρ
  let : IsProbabilityMeasure (ρ.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ρ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  obtain ⟨⟨x, y⟩⟩ := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨y⟩
  obtain ⟨hT, hS⟩ := hTS.measurable.of_prodMap
  have hTf := (IsFactorMap.of_semiconj hfst (fun _ ↦ rfl)).measurePreserving_target hTS hT
  have hSs := (IsFactorMap.of_semiconj hsnd (fun _ ↦ rfl)).measurePreserving_target hTS hS
  refine le_of_tendsto_of_tendsto
    (tendsto_partitionEntropyRate hTS ((ha.comp measurable_fst).prodMk (hb.comp measurable_snd)))
    ((tendsto_partitionEntropyRate hTf ha).add (tendsto_partitionEntropyRate hSs hb))
    (Eventually.of_forall fun n ↦ ?_)
  simp only [iteratedPartitionLabel_prodMap, countablePartitionEntropy_comp_of_injective
    _ (Equiv.injective _), ← ENNReal.add_div]
  refine ENNReal.div_le_div_right ?_ _
  have ha' := measurable_iteratedPartitionLabel hT ha n
  have hb' := measurable_iteratedPartitionLabel hS hb n
  rw [← countablePartitionEntropy_comp_of_measurePreserving hfst ha',
    ← countablePartitionEntropy_comp_of_measurePreserving hsnd hb']
  exact countablePartitionEntropy_pair_le_add (ha'.comp measurable_fst) (hb'.comp measurable_snd)

private theorem partitionEntropyRate_le_measureEntropy_map_fst_add_snd
    [IsProbabilityMeasure ρ] {T : X → X} {S : Y → Y}
    (hTS : MeasurePreserving (Prod.map T S) ρ ρ)
    {n : ℕ} {η : X × Y → Fin n} (hη : Measurable η) :
    partitionEntropyRate ρ (Prod.map T S) η ≤
      measureEntropy (ρ.map Prod.fst) T + measureEntropy (ρ.map Prod.snd) S := by
  obtain ⟨p⟩ := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty (Fin n) := ⟨η p⟩
  have hε (k : ℕ) : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  choose I a b g ha hb happrox using fun k : ℕ ↦
    TauCeti.MeasureTheory.exists_measure_ne_prod_label_le ρ hη (hε k)
  let ζ (k : ℕ) (x : X × Y) := (a k x.1, b k x.2)
  let η' (k : ℕ) := g k ∘ ζ k
  have hζ (k : ℕ) : Measurable (ζ k) :=
    ((ha k).comp measurable_fst).prodMk ((hb k).comp measurable_snd)
  have hm (k : ℕ) : Measurable (η' k) := (measurable_of_finite _).comp (hζ k)
  let c := measureEntropy (ρ.map Prod.fst) T + measureEntropy (ρ.map Prod.snd) S
  have hrate (k : ℕ) : partitionEntropyRate ρ (Prod.map T S) (η' k) ≤ c := by
    refine (partitionEntropyRate_comp_le _ (ζ k) (g k)).trans ?_
    simp only [ζ]
    refine (partitionEntropyRate_prodMap_le_add hTS (ha k) (hb k)).trans ?_
    exact add_le_add (partitionEntropyRate_le_measureEntropy_of_finite T (ha k))
      (partitionEntropyRate_le_measureEntropy_of_finite S (hb k))
  exact partitionEntropyRate_le_of_measure_ne_le_inv_nat hTS hη hm happrox hrate

/-- The entropy of an invariant probability on a product is at most the sum of the entropies of
the two marginal systems. -/
theorem measureEntropy_prodMap_le_add {T : X → X} {S : Y → Y}
    [IsZeroOrProbabilityMeasure ρ]
    (hTS : MeasurePreserving (Prod.map T S) ρ ρ) :
    measureEntropy ρ (Prod.map T S) ≤
      measureEntropy (ρ.map Prod.fst) T + measureEntropy (ρ.map Prod.snd) S := by
  rcases eq_zero_or_isProbabilityMeasure ρ with rfl | hρ
  · simp
  rw [measureEntropy_eq_iSup_fin hTS]
  exact iSup₂_le fun _ _ ↦ iSup_le fun hη ↦
    partitionEntropyRate_le_measureEntropy_map_fst_add_snd hTS hη

/-- If the first marginal has zero entropy, the entropy of an invariant probability on the
product is exactly the entropy of the second marginal. -/
theorem measureEntropy_prodMap_eq_map_snd_of_measureEntropy_map_fst_eq_zero
    {T : X → X} {S : Y → Y}
    [IsZeroOrProbabilityMeasure ρ]
    (hTS : MeasurePreserving (Prod.map T S) ρ ρ) (hzero : measureEntropy (ρ.map Prod.fst) T = 0) :
    measureEntropy ρ (Prod.map T S) = measureEntropy (ρ.map Prod.snd) S := by
  rcases eq_zero_or_isProbabilityMeasure ρ with rfl | hρ
  · simp
  obtain ⟨⟨x, y⟩⟩ := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty X := ⟨x⟩
  have : Nonempty Y := ⟨y⟩
  have hS := hTS.measurable.of_prodMap.2
  refine le_antisymm ?_ ((IsFactorMap.of_semiconj (measurable_snd.measurePreserving ρ)
    (fun _ ↦ rfl)).measureEntropy_le hTS.quasiMeasurePreserving hS)
  simpa only [hzero, zero_add] using measureEntropy_prodMap_le_add hTS

/-- An identity first coordinate contributes zero entropy for every invariant probability on the
product. -/
theorem measureEntropy_prodMap_id_left {S : Y → Y}
    [IsZeroOrProbabilityMeasure ρ]
    (hTS : MeasurePreserving (Prod.map id S) ρ ρ) :
    measureEntropy ρ (Prod.map id S) = measureEntropy (ρ.map Prod.snd) S :=
  measureEntropy_prodMap_eq_map_snd_of_measureEntropy_map_fst_eq_zero hTS
    measureEntropy_id

end Joining

section Product

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **Product formula.** The Kolmogorov–Sinai entropy of a product of measure-preserving
probability systems is the sum of the two entropies, with values in `ℝ≥0∞`. -/
theorem measureEntropy_prodMap {T : X → X} {S : Y → Y} (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) :
    measureEntropy (μ.prod ν) (Prod.map T S) = measureEntropy μ T + measureEntropy ν S := by
  refine le_antisymm ?_ (measureEntropy_add_le_measureEntropy_prodMap hT hS)
  simpa only [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul] using
    measureEntropy_prodMap_le_add (hT.prod hS)

end Product

end TauCeti
