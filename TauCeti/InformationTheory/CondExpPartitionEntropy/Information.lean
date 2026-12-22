/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# The conditional information function and its convergence along a filtration

For a label `a : X → ι` with finitely many values and measurable atoms, the conditional
information `TauCeti.condInformation μ m a x = -log μ[1_{a = a x} | m] x` integrates to the
conditional entropy: `∫⁻ x, condInformation μ m a x ∂μ = H(P | m)`
(`TauCeti.lintegral_condInformation`). The key step is that over a measurable set `A`, the lower
integral of an `m`-measurable function `g` equals `∫⁻ μ[1_A | m] * g`
(`TauCeti.MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul`), applied to each atom.

Along a filtration `ℱ`, Lévy's upward theorem gives almost-everywhere convergence of the
conditional information given `ℱ n` to the conditional information given `⨆ n, ℱ n`
(`TauCeti.ae_tendsto_condInformation_iSup`). Together with the finite lower integral of the
supremum (`TauCeti.lintegral_iSup_condInformation_lt_top`), dominated convergence upgrades this to
`L¹` convergence (`TauCeti.tendsto_lintegral_enorm_toReal_condInformation_sub`). These are the
martingale inputs of the Shannon–McMillan–Breiman theorem.

## Main results

* `TauCeti.lintegral_condInformation`, `TauCeti.integral_toReal_condInformation`: the conditional
  information integrates to the conditional entropy.
* `TauCeti.ae_condInformation_lt_top`, `TauCeti.integrable_toReal_condInformation`: the
  conditional information is almost everywhere finite and integrable.
* `TauCeti.ae_tendsto_condInformation_iSup`, `TauCeti.ae_tendsto_toReal_condInformation_iSup`:
  almost-everywhere convergence along a filtration.
* `TauCeti.integrable_toReal_iSup_condInformation`,
  `TauCeti.ae_norm_toReal_condInformation_le_iSup`: for a label with countably many values, a
  supremum along a filtration of finite lower integral is an integrable dominating function.
* `TauCeti.tendsto_lintegral_enorm_toReal_condInformation_sub`: `L¹` convergence along a
  filtration.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), proof of
  Theorem 4.3.
-/

public section

open MeasureTheory Set Real Filter Topology
open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} {m mX : MeasurableSpace X} {μ : Measure X}

/-- One atom: the lower integral of the conditional information over the atom `a ⁻¹' {i}` is the
entropy term `∫ negMulLog μ[1_{a = i} | m]`. -/
theorem setLIntegral_condInformation [IsFiniteMeasure μ] (hm : m ≤ mX) {a : X → ι} {i : ι}
    (hi : MeasurableSet (a ⁻¹' {i})) :
    ∫⁻ x in a ⁻¹' {i}, condInformation μ m a x ∂μ =
      ENNReal.ofReal (∫ x, negMulLog (condAtomProb μ m a i x) ∂μ) := by
  rw [setLIntegral_congr_fun hi fun x hx ↦ condInformation_of_mem (μ := μ) (m := m) hx,
    TauCeti.MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul hm hi.nullMeasurableSet
      (measure_ne_top _ _) (measurable_atomInformation_condAtomProb a i),
    ofReal_integral_eq_lintegral_ofReal (integrable_negMulLog_condAtomProb a i)
      ((condAtomProb_mem_Icc a i).mono fun _ hx ↦ negMulLog_nonneg hx.1 hx.2)]
  refine lintegral_congr_ae ((condAtomProb_mem_Icc (μ := μ) (m := m) a i).mono fun x hx ↦ ?_)
  rw [← condAtomProb_def]
  exact ofReal_mul_atomInformation_ofReal hx.1

/-- **The conditional information integrates to the conditional entropy.** For a finite measure,
a sub-σ-algebra `m` and a label with finitely many values and measurable atoms,
`∫⁻ x, condInformation μ m a x ∂μ = H(P | m)`. -/
theorem lintegral_condInformation [IsFiniteMeasure μ] [Fintype ι] (hm : m ≤ mX) {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∫⁻ x, condInformation μ m a x ∂μ = ENNReal.ofReal (condExpPartitionEntropy μ m a) := by
  have hU : (⋃ i, a ⁻¹' {i}) = univ := by
    ext x
    simp
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion ha, condExpPartitionEntropy_eq_sum,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_negMulLog_condAtomProb_nonneg m a i,
    tsum_fintype]
  · exact Finset.sum_congr rfl fun i _ ↦ setLIntegral_condInformation hm (ha i)
  · exact fun i j hij ↦ Set.disjoint_left.2 fun x hxi hxj ↦ hij (hxi.symm.trans hxj)

/-- The conditional information is almost everywhere finite. -/
theorem ae_condInformation_lt_top [IsFiniteMeasure μ] [Finite ι] (hm : m ≤ mX) {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) : ∀ᵐ x ∂μ, condInformation μ m a x < ∞ := by
  have := Fintype.ofFinite ι
  refine ae_lt_top (measurable_condInformation hm ha) ?_
  rw [lintegral_condInformation hm ha]
  exact ENNReal.ofReal_ne_top

/-- The real-valued conditional information is integrable. -/
theorem integrable_toReal_condInformation [IsFiniteMeasure μ] [Finite ι] (hm : m ≤ mX)
    {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    Integrable (fun x ↦ (condInformation μ m a x).toReal) μ := by
  have := Fintype.ofFinite ι
  refine integrable_toReal_of_lintegral_ne_top (measurable_condInformation hm ha).aemeasurable ?_
  rw [lintegral_condInformation hm ha]
  exact ENNReal.ofReal_ne_top

/-- The real-valued conditional information integrates to the conditional entropy. -/
theorem integral_toReal_condInformation [IsFiniteMeasure μ] [Fintype ι] (hm : m ≤ mX)
    {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∫ x, (condInformation μ m a x).toReal ∂μ = condExpPartitionEntropy μ m a := by
  rw [integral_toReal (measurable_condInformation hm ha).aemeasurable
      (ae_condInformation_lt_top hm ha), lintegral_condInformation hm ha,
    ENNReal.toReal_ofReal (condExpPartitionEntropy_nonneg m a)]

/-- **Convergence of conditional information along a filtration.** For a finite measure, a
filtration `ℱ` and a label with countably many values, the conditional information given `ℱ n`
converges almost everywhere to the conditional information given `⨆ n, ℱ n`, by Lévy's upward
theorem applied to each atom. -/
theorem ae_tendsto_condInformation_iSup [IsFiniteMeasure μ] [Countable ι]
    (ℱ : Filtration ℕ mX) (a : X → ι) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ condInformation μ (ℱ n) a x) atTop
      (𝓝 (condInformation μ (⨆ n, ℱ n) a x)) := by
  have h : ∀ᵐ x ∂μ, ∀ i, Tendsto (fun n ↦ condAtomProb μ (ℱ n) a i x) atTop
      (𝓝 (condAtomProb μ (⨆ n, ℱ n) a i x)) :=
    ae_all_iff.2 fun i ↦ by
      simpa only [condAtomProb_def] using
        tendsto_ae_condExp (μ := μ) (ℱ := ℱ) ((a ⁻¹' {i}).indicator (1 : X → ℝ))
  filter_upwards [h] with x hx
  simp only [condInformation_def]
  exact (continuous_atomInformation_ofReal.tendsto _).comp (hx (a x))

/-- The real-valued conditional information given `ℱ n` converges almost everywhere to the
real-valued conditional information given `⨆ n, ℱ n`, for a finite measure, a filtration `ℱ` and a
label with finitely many values and measurable atoms. -/
theorem ae_tendsto_toReal_condInformation_iSup [IsFiniteMeasure μ] [Finite ι]
    (ℱ : Filtration ℕ mX) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∀ᵐ x ∂μ, Tendsto (fun n ↦ (condInformation μ (ℱ n) a x).toReal) atTop
      (𝓝 (condInformation μ (⨆ n, ℱ n) a x).toReal) := by
  filter_upwards [ae_tendsto_condInformation_iSup (μ := μ) ℱ a,
    ae_condInformation_lt_top (μ := μ) (iSup_le ℱ.le) ha] with x hx hfin
  exact (ENNReal.tendsto_toReal hfin.ne).comp hx

/-- The real-valued supremum of the conditional informations along a filtration is integrable,
for a label with countably many values and measurable atoms whose supremum has finite lower
integral: by `TauCeti.lintegral_iSup_condInformation_lt_top` for finitely many values and a
finite measure, and by
`TauCeti.lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top` for finite
entropy on a probability space. -/
theorem integrable_toReal_iSup_condInformation [Countable ι]
    (ℱ : Filtration ℕ mX) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hS : ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≠ ∞) :
    Integrable (fun x ↦ (⨆ n, condInformation μ (ℱ n) a x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top
    (Measurable.iSup fun n ↦ measurable_condInformation (ℱ.le n) ha).aemeasurable hS

/-- Almost everywhere, the real-valued conditional information given each `ℱ n` is bounded by the
real-valued supremum of the conditional informations along the filtration `ℱ`, for a label with
countably many values and measurable atoms whose supremum has finite lower integral. -/
theorem ae_norm_toReal_condInformation_le_iSup [Countable ι]
    (ℱ : Filtration ℕ mX) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hS : ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, ∀ n, ‖(condInformation μ (ℱ n) a x).toReal‖ ≤
      (⨆ n, condInformation μ (ℱ n) a x).toReal := by
  have hfin : ∀ᵐ x ∂μ, ⨆ n, condInformation μ (ℱ n) a x < ∞ :=
    ae_lt_top (Measurable.iSup fun n ↦ measurable_condInformation (ℱ.le n) ha) hS
  filter_upwards [hfin] with x hx n
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hx.ne (le_iSup (fun n ↦ condInformation μ (ℱ n) a x) n)

/-- **`L¹` convergence of conditional information along a filtration.** For a finite measure, a
filtration `ℱ` and a label with finitely many values and measurable atoms, the real-valued
conditional information given `ℱ n` converges in `L¹` to the conditional information given
`⨆ n, ℱ n`. The supremum of the conditional informations, of finite lower integral, dominates. -/
theorem tendsto_lintegral_enorm_toReal_condInformation_sub [IsFiniteMeasure μ] [Finite ι]
    (ℱ : Filtration ℕ mX) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    Tendsto (fun n ↦ ∫⁻ x, ‖(condInformation μ (ℱ n) a x).toReal -
      (condInformation μ (⨆ n, ℱ n) a x).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  have := Fintype.ofFinite ι
  have hle : (⨆ n, ℱ n) ≤ mX := iSup_le ℱ.le
  have hmeas (n : ℕ) : Measurable (condInformation μ (ℱ n) a) :=
    measurable_condInformation (ℱ.le n) ha
  have hmeas' : Measurable (condInformation μ (⨆ n, ℱ n) a) := measurable_condInformation hle ha
  set S : X → ℝ≥0∞ := fun x ↦ ⨆ n, condInformation μ (ℱ n) a x
  have hS : Measurable S := Measurable.iSup hmeas
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖(condInformation μ (ℱ n) a x).toReal -
      (condInformation μ (⨆ n, ℱ n) a x).toReal‖ₑ ≤ S x + condInformation μ (⨆ n, ℱ n) a x := by
    refine Eventually.of_forall fun x ↦ (eNorm_sub_le).trans (add_le_add ?_ ?_)
    · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le.trans (le_iSup (fun n ↦ condInformation μ (ℱ n) a x) n)
    · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  have hfin : ∫⁻ x, S x + condInformation μ (⨆ n, ℱ n) a x ∂μ ≠ ∞ := by
    rw [lintegral_add_left hS, lintegral_condInformation hle ha]
    exact ENNReal.add_ne_top.2 ⟨(lintegral_iSup_condInformation_lt_top ha ℱ).ne,
      ENNReal.ofReal_ne_top⟩
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ‖(condInformation μ (ℱ n) a x).toReal -
      (condInformation μ (⨆ n, ℱ n) a x).toReal‖ₑ) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_toReal_condInformation_iSup (μ := μ) ℱ ha] with x h
    simpa using (tendsto_sub_nhds_zero_iff.2 h).eNorm
  -- Dominated convergence gives the limit `∫⁻ x, 0 ∂μ`, which is `0`.
  simpa only [lintegral_zero] using tendsto_lintegral_of_dominated_convergence
    (F := fun n x ↦ ‖(condInformation μ (ℱ n) a x).toReal -
      (condInformation μ (⨆ n, ℱ n) a x).toReal‖ₑ) _
    (fun n ↦ ((hmeas n).ennreal_toReal.sub hmeas'.ennreal_toReal).eNorm) hbound hfin hlim

end TauCeti
