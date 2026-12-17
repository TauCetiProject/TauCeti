/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.Prod

/-!
# The diagonal is null for an atomless factor

If the second factor `ν` of a product measure `μ.prod ν` gives no mass to points, then almost
every pair has distinct coordinates (`MeasureTheory.Measure.ae_fst_ne_snd_prod`). This is the
diagonal case of `MeasureTheory.Measure.prod_graph_eq_zero`; no sigma-finiteness is needed. The
same holds for products of probability measures
(`MeasureTheory.ProbabilityMeasure.ae_fst_ne_snd_prod`). Consequently, two copies of a random
variable `U` placed on the independent coordinates of `P.prod P` agree only on a null set when the
law of `U` gives no mass to points (`ProbabilityTheory.HasLaw.prod_self_setOf_eq_eq_zero`).
-/

public section

namespace MeasureTheory.Measure

/-- **The diagonal is null.** Under a product measure whose second factor gives no mass to
points, almost every pair has distinct coordinates. No sigma-finiteness assumption is needed. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α] (μ ν : Measure α)
    [NullSingletonClass ν] : ∀ᵐ z ∂μ.prod ν, z.1 ≠ z.2 :=
  (measure_eq_zero_iff_ae_notMem.1 (prod_graph_eq_zero (μ := μ) (ν := ν) measurable_id)).mono
    fun _ hz h ↦ hz h.symm

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-- **The diagonal is null** for a product of probability measures whose second factor gives no
mass to points. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : ProbabilityMeasure α) [NullSingletonClass (ν : Measure α)] :
    ∀ᵐ z ∂(μ.prod ν : Measure (α × α)), z.1 ≠ z.2 := by
  rw [toMeasure_prod]
  exact Measure.ae_fst_ne_snd_prod _ _

end MeasureTheory.ProbabilityMeasure

namespace ProbabilityTheory.HasLaw

open MeasureTheory

/-- **Independent copies of a random variable with an atomless law almost surely differ.** If the
law `μ` of `U` under `P` gives no mass to points, then the copies `U ∘ Prod.fst` and
`U ∘ Prod.snd` on the product `P.prod P` agree only on a null set. When `P` is a probability
measure, each copy has law `μ`. No s-finiteness is needed: if `P` is not s-finite, then
`P.prod P = 0`. -/
theorem prod_self_setOf_eq_eq_zero {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableEq α] {P : Measure Ω} {U : Ω → α} {μ : Measure α} [NullSingletonClass μ]
    (hU : HasLaw U μ P) : (P.prod P) {z | U z.1 = U z.2} = 0 := by
  by_cases hP : SFinite P
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hP]
  have hpair : (P.prod P).map (Prod.map U U) = μ.prod μ := by
    rw [← Measure.map_prod_map_of_aemeasurable P P hU.aemeasurable hU.aemeasurable, hU.map_eq]
  have hset : {z : Ω × Ω | U z.1 = U z.2} = Prod.map U U ⁻¹' Set.diagonal α := by
    ext z
    simp [Set.mem_diagonal_iff]
  rw [hset, ← Measure.map_apply_of_aemeasurable (hU.aemeasurable.prodMap hU.aemeasurable)
    measurableSet_diagonal, hpair]
  exact measure_eq_zero_iff_ae_notMem.2
    ((Measure.ae_fst_ne_snd_prod μ μ).mono fun _ hz h ↦ hz (Set.mem_diagonal_iff.1 h))

end ProbabilityTheory.HasLaw
