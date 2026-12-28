/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.LabelEntropy.MutualInformation
public import TauCeti.InformationTheory.MutualInformation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Mutual information on finite alphabets

For random variables with values in finite types, the mutual information `TauCeti.mutualInfo` of
their joint law, a divergence in `ℝ≥0∞`, is the real number `H(X) + H(Y) - H((X, Y))` built from
Shannon entropies, `TauCeti.finiteMutualInformation`. In particular it is finite.

## Main results

* `TauCeti.mutualInfo_map_prodMk_eq_ofReal_finiteMutualInformation`: for random variables.
* `TauCeti.mutualInfo_eq_ofReal_finiteMutualInformation`: for a law on a finite product.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {Ω A B : Type*} {mΩ : MeasurableSpace Ω} [Fintype A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

/-- For random variables with values in finite types, the mutual information of the joint law is
`H(X) + H(Y) - H((X, Y))`. -/
theorem mutualInfo_map_prodMk_eq_ofReal_finiteMutualInformation {P : Measure Ω}
    [IsZeroOrProbabilityMeasure P] {X : Ω → A} {Y : Ω → B} (hX : Measurable X)
    (hY : Measurable Y) :
    mutualInfo (P.map fun ω ↦ (X ω, Y ω)) =
      ENNReal.ofReal (finiteMutualInformation P X Y) := by
  have hXs (a : A) : MeasurableSet (X ⁻¹' {a}) := hX (measurableSet_singleton a)
  have hYs (b : B) : MeasurableSet (Y ⁻¹' {b}) := hY (measurableSet_singleton b)
  have hjoint (a : A) (b : B) : (P.map fun ω ↦ (X ω, Y ω)) {(a, b)} =
      P (X ⁻¹' {a} ∩ Y ⁻¹' {b}) := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _), ← Set.singleton_prod_singleton,
      Set.mk_preimage_prod]
  have hprod (a : A) (b : B) : ((P.map X).prod (P.map Y)) {(a, b)} =
      P (X ⁻¹' {a}) * P (Y ⁻¹' {b}) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply hX (measurableSet_singleton a),
      Measure.map_apply hY (measurableSet_singleton b)]
  -- A cell which is null for the product lies in a null fibre of `X` or of `Y`.
  have hac : (P.map fun ω ↦ (X ω, Y ω)) ≪ (P.map X).prod (P.map Y) := by
    refine absolutelyContinuous_of_forall_singleton_eq_zero fun ⟨a, b⟩ h ↦ ?_
    rw [hjoint]
    rw [hprod, mul_eq_zero] at h
    exact h.elim (measure_mono_null Set.inter_subset_left)
      (measure_mono_null Set.inter_subset_right)
  have hmass : ((P.map X).prod (P.map Y)).real Set.univ =
      (P.map fun ω ↦ (X ω, Y ω)).real Set.univ := by
    simp only [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.map_apply hX .univ,
      Measure.map_apply hY .univ, Set.preimage_univ]
    rw [Set.univ_prod_univ, Measure.map_apply (hX.prodMk hY) .univ, Set.preimage_univ]
    rcases eq_zero_or_isProbabilityMeasure P with rfl | _ <;> simp
  rw [mutualInfo_map_prodMk hX.aemeasurable hY.aemeasurable, klDiv_eq_ofReal_sum_log_singleton hac,
    hmass, add_sub_cancel_right, finiteMutualInformation_eq_sum_mul_log hXs hYs,
    Fintype.sum_prod_type]
  simp only [measureReal_def, hjoint, hprod, ENNReal.toReal_mul]

/-- On finite alphabets, the mutual information of a probability law is `H(X) + H(Y) - H((X, Y))`,
where `X` and `Y` are the two coordinates. -/
theorem mutualInfo_eq_ofReal_finiteMutualInformation (ρ : Measure (A × B))
    [IsZeroOrProbabilityMeasure ρ] :
    mutualInfo ρ = ENNReal.ofReal (finiteMutualInformation ρ Prod.fst Prod.snd) := by
  simpa using mutualInfo_map_prodMk_eq_ofReal_finiteMutualInformation (P := ρ) measurable_fst
    measurable_snd

end TauCeti
