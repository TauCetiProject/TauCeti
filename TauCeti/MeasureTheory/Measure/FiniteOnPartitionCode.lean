/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Coding measures that are finite on a countable partition

The Giry measurable space `Measure X` of all measures on a standard Borel space `X` is not known
to be standard Borel, so Mathlib's disintegration theorem does not apply to measures on
`α × Measure X` directly. This file codes the measures that are finite on each piece of a fixed
countable measurable partition `(C n)` of `X` by points of a standard Borel space.

The code of `μ` records, for every `n`, the mass `μ (C n)` and the normalized image of
`μ.restrict (C n)` under a measurable embedding of `X` into the unit interval, a probability
measure on a compact metrizable space. The decoding is an s-finite kernel.

## Main results

* `TauCeti.MeasureTheory.exists_standardBorelSpace_code`: there are a nonempty standard Borel
  space `Y`, a measurable code `enc : Measure X → Y` and an s-finite kernel `D` from `Y` to `X`
  with `D (enc μ) = μ` for every `μ` finite on each `C n`.
* `MeasureTheory.Measure.measurableSet_setOf_forall_ne_top`: the measures finite on each `C n`
  form a measurable set.
* `ProbabilityTheory.Kernel.ae_eq_of_compProd_eq_of_ae_ne_top`: two finite kernels into
  `Measure X` that give the same joint measure with a σ-finite measure, and that are carried by
  measures finite on each `C n`, agree almost everywhere.

The coding is adapted from the file `MSSS/PointProcesses/Palm.lean` of
`https://github.com/bjbraams/lean-MSSS`, where it is used for Palm kernels.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal

namespace TauCeti.MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- The normalized image under `e` of the restriction of `μ` to `A`, as a measure; it is a Dirac
mass when `μ A` is `0` or `∞`. -/
private def normalizedPiece (e : X → unitInterval) (A : Set X) (μ : Measure X) :
    Measure unitInterval :=
  if μ A = 0 ∨ μ A = ∞ then Measure.dirac 0 else (μ A)⁻¹ • (μ.restrict A).map e

private lemma isProbabilityMeasure_normalizedPiece {e : X → unitInterval} (he : Measurable e)
    {A : Set X} (μ : Measure X) : IsProbabilityMeasure (normalizedPiece e A μ) := by
  unfold normalizedPiece
  split_ifs with h
  · infer_instance
  · rw [not_or] at h
    refine ⟨?_⟩
    rw [smul_apply, Measure.map_apply he MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, smul_eq_mul, ENNReal.inv_mul_cancel h.1 h.2]

private lemma measurable_normalizedPiece {e : X → unitInterval} (he : Measurable e) {A : Set X}
    (hA : MeasurableSet A) : Measurable (normalizedPiece e A) := by
  have hm : Measurable fun μ : Measure X ↦ μ A := Measure.measurable_coe hA
  refine Measurable.ite ((hm (measurableSet_singleton 0)).union (hm (measurableSet_singleton ∞)))
    measurable_const (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  simp only [smul_apply, smul_eq_mul, Measure.map_apply he hs,
    Measure.restrict_apply (he hs)]
  exact hm.inv.mul (Measure.measurable_coe ((he hs).inter hA))

/-- **Coding measures finite on a countable partition.** For a countable measurable partition
`(C n)` of a standard Borel space `X` there are a nonempty standard Borel space `Y`, a measurable
map `enc : Measure X → Y` and an s-finite kernel `D` from `Y` to `X` such that `D (enc μ) = μ` for
every measure `μ` with `μ (C n) < ∞` for all `n`. -/
theorem exists_standardBorelSpace_code [StandardBorelSpace X] {C : ℕ → Set X}
    (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C)) (hcover : ⋃ n, C n = univ) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (_ : Nonempty Y)
      (enc : Measure X → Y) (D : Kernel Y X), IsSFiniteKernel D ∧ Measurable enc ∧
        ∀ μ : Measure X, (∀ n, μ (C n) ≠ ∞) → D (enc μ) = μ := by
  let e : X → unitInterval := unitInterval.sigmoid ∘ embeddingReal X
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid_comp_embeddingReal X
  let : MetricSpace (ProbabilityMeasure unitInterval) := TopologicalSpace.metrizableSpaceMetric _
  have : PolishSpace (ProbabilityMeasure unitInterval) := inferInstance
  have : Nonempty (ProbabilityMeasure unitInterval) := ⟨⟨Measure.dirac 0, inferInstance⟩⟩
  let Y := ℕ → ℝ≥0 × ProbabilityMeasure unitInterval
  let enc : Measure X → Y := fun μ n ↦ ((μ (C n)).toNNReal,
    ⟨normalizedPiece e (C n) μ, isProbabilityMeasure_normalizedPiece he.measurable μ⟩)
  have henc : Measurable enc := Measurable.of_eval fun n ↦
    (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe (hC n))).prodMk
      (measurable_normalizedPiece he.measurable (hC n)).subtype_mk
  let K (n : ℕ) : Kernel Y X :=
    ⟨fun v ↦ ((v n).2 : Measure unitInterval).comap e,
      Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [he.comap_apply]
        exact (Measure.measurable_coe (he.measurableSet_image' hs)).comp
          (measurable_subtypeVal.comp (measurable_snd.comp (measurable_pi_apply n)))⟩
  have hK (n : ℕ) : IsFiniteKernel (K n) := ⟨⟨1, ENNReal.one_lt_top, fun v ↦ by
    simp only [K, Kernel.coe_mk, he.comap_apply, image_univ]
    exact prob_le_one⟩⟩
  have hf (n : ℕ) : Measurable (uncurry fun (v : Y) (_ : X) ↦ ((v n).1 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp
      (measurable_fst.comp ((measurable_pi_apply n).comp measurable_fst))
  refine ⟨Y, inferInstance, inferInstance, inferInstance, enc,
    Kernel.sum fun n ↦ (K n).withDensity fun v _ ↦ ((v n).1 : ℝ≥0∞), inferInstance, henc,
    fun μ hμ ↦ ?_⟩
  have hpiece (n : ℕ) :
      ((K n).withDensity fun v _ ↦ ((v n).1 : ℝ≥0∞)) (enc μ) = μ.restrict (C n) := by
    rw [Kernel.withDensity_apply _ (hf n), withDensity_const]
    simp only [K, Kernel.coe_mk, enc, ENNReal.coe_toNNReal (hμ n), ProbabilityMeasure.coe_mk]
    by_cases h0 : μ (C n) = 0
    · rw [h0, zero_smul, Measure.restrict_eq_zero.2 h0]
    · rw [normalizedPiece, ite_eq_right (by simp [h0, hμ n]), Measure.comap_smul, he.comap_map,
        smul_smul, ENNReal.mul_inv_cancel h0 (hμ n), one_smul]
  rw [Kernel.sum_apply]
  simp_rw [hpiece]
  rw [← Measure.restrict_iUnion hd hC, hcover, Measure.restrict_univ]

end TauCeti.MeasureTheory

namespace MeasureTheory.Measure

variable {X : Type*} [MeasurableSpace X]

/-- The measures that are finite on each set of a countable family of measurable sets form a
measurable set of the Giry space `Measure X`. -/
theorem measurableSet_setOf_forall_ne_top {C : ℕ → Set X} (hC : ∀ n, MeasurableSet (C n)) :
    MeasurableSet {μ : Measure X | ∀ n, μ (C n) ≠ ∞} := by
  simp only [ofPred_forall]
  exact .iInter fun n ↦ measurable_coe (hC n) (measurableSet_singleton ∞).compl

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]

/-- Two finite kernels `κ`, `κ'` from `α` into the measures on a standard Borel space `X` with
`μ ⊗ₘ κ = μ ⊗ₘ κ'` for a σ-finite `μ` agree `μ`-almost everywhere, provided that for `μ`-almost
every `a`, both `κ a` and `κ' a` are carried by the measures finite on each piece of a countable
measurable partition `(C n)` of `X`. -/
theorem ae_eq_of_compProd_eq_of_ae_ne_top [StandardBorelSpace X] {C : ℕ → Set X}
    (hC : ∀ n, MeasurableSet (C n)) (hd : Pairwise (Disjoint on C)) (hcover : ⋃ n, C n = univ)
    {μ : Measure α} [SigmaFinite μ] {κ κ' : Kernel α (Measure X)} [IsFiniteKernel κ]
    [IsFiniteKernel κ'] (h : μ ⊗ₘ κ = μ ⊗ₘ κ')
    (hκ : ∀ᵐ a ∂μ, ∀ᵐ ν ∂κ a, ∀ n, ν (C n) ≠ ∞) (hκ' : ∀ᵐ a ∂μ, ∀ᵐ ν ∂κ' a, ∀ n, ν (C n) ≠ ∞) :
    κ =ᵐ[μ] κ' := by
  obtain ⟨Y, _, _, _, enc, D, _, henc, hD⟩ :=
    TauCeti.MeasureTheory.exists_standardBorelSpace_code hC hd hcover
  -- Replace `μ` by an equivalent finite measure `μ' = g • μ` with `g > 0`.
  obtain ⟨g, hpos, hg, hint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ one_ne_zero
  have hg' : Measurable fun a ↦ (g a : ℝ≥0∞) := hg.coe_nnreal_ennreal
  have : IsFiniteMeasure (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) :=
    isFiniteMeasure_withDensity (hint.trans ENNReal.one_lt_top).ne
  have hmap : (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ κ.map enc =
      (μ.withDensity fun a ↦ (g a : ℝ≥0∞)) ⊗ₘ κ'.map enc := by
    rw [Measure.withDensity_compProd hg', Measure.withDensity_compProd hg',
      Measure.compProd_map henc, Measure.compProd_map henc, h]
  have hae := (ae_withDensity_iff hg').1 (ae_eq_of_compProd_eq hmap)
  have hdec {ν : Measure (Measure X)} (hν : ∀ᵐ η ∂ν, ∀ n, η (C n) ≠ ∞) :
      (ν.map enc).map (fun y ↦ D y) = ν := by
    rw [Measure.map_map D.measurable henc]
    exact (Measure.map_congr (hν.mono fun η hη ↦ hD η hη)).trans Measure.map_id
  filter_upwards [hae, hκ, hκ'] with a ha₁ ha ha'
  rw [← hdec ha, ← hdec ha', ← map_apply κ henc, ← map_apply κ' henc,
    ha₁ (ENNReal.coe_ne_zero.2 (hpos a).ne')]

end ProbabilityTheory.Kernel
