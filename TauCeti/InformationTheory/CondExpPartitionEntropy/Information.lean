/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation.Basic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# The conditional information function and its convergence along a filtration

For a label `a : X → ι` with countably many values and measurable atoms, the conditional
information `TauCeti.condInformation μ m a x = -log μ[1_{a = a x} | m] x` integrates to the
conditional entropy: `∫⁻ x, condInformation μ m a x ∂μ = H(P | m)`, where both sides may be `∞`
(`TauCeti.lintegral_condInformation`). The key step is that over a measurable set `A`, the lower
integral of an `m`-measurable function `g` equals `∫⁻ μ[1_A | m] * g`
(`TauCeti.MeasureTheory.setLIntegral_eq_lintegral_ofReal_condExp_mul`), applied to each atom. Over
one atom the integral is finite, so the conditional information is finite almost everywhere, also
when `H(P | m) = ∞` (`TauCeti.ae_condInformation_lt_top`).

Along a filtration `ℱ`, Lévy's upward theorem gives almost-everywhere convergence of the
conditional information given `ℱ n` to the conditional information given `⨆ n, ℱ n`
(`TauCeti.ae_tendsto_condInformation_iSup`). If the supremum of the conditional informations has
finite lower integral, dominated convergence upgrades this to `L¹` convergence
(`TauCeti.tendsto_lintegral_enorm_toReal_condInformation_sub`). These are the martingale inputs of
the Shannon–McMillan–Breiman theorem.

## Main results

* `TauCeti.lintegral_condInformation`, `TauCeti.integral_toReal_condInformation`: the conditional
  information integrates to the conditional entropy.
* `TauCeti.ae_condInformation_lt_top`: the conditional information is almost everywhere finite.
* `TauCeti.integrable_toReal_condInformation`: the conditional information is integrable if the
  conditional entropy is finite.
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
a sub-σ-algebra `m` and a label with countably many values and measurable atoms,
`∫⁻ x, condInformation μ m a x ∂μ = H(P | m)`. Both sides may be `∞`. -/
theorem lintegral_condInformation [IsFiniteMeasure μ] [Countable ι] (hm : m ≤ mX) {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∫⁻ x, condInformation μ m a x ∂μ = condExpCountablePartitionEntropy μ m a := by
  have hU : ⋃ i, a ⁻¹' {i} = univ := iUnion_eq_univ_iff.2 fun x ↦ ⟨a x, rfl⟩
  rw [← setLIntegral_univ, ← hU, lintegral_iUnion ha (pairwise_disjoint_fiber a),
    condExpCountablePartitionEntropy_eq_tsum]
  exact tsum_congr fun i ↦ setLIntegral_condInformation hm (ha i)

/-- For a finite measure, a sub-σ-algebra and a label with countably many values and measurable
atoms, the conditional information is almost everywhere finite, also if the conditional entropy
is `∞`. -/
theorem ae_condInformation_lt_top [IsFiniteMeasure μ] [Countable ι] (hm : m ≤ mX) {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) : ∀ᵐ x ∂μ, condInformation μ m a x < ∞ := by
  -- Over each atom the lower integral is finite.
  have h (i : ι) : ∀ᵐ x ∂μ.restrict (a ⁻¹' {i}), condInformation μ m a x < ∞ := by
    refine ae_lt_top (measurable_condInformation hm ha) ?_
    rw [setLIntegral_condInformation hm (ha i)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_all_iff.2 fun i ↦ (ae_restrict_iff' (ha i)).1 (h i)] with x hx
  exact hx (a x) rfl

/-- For a finite measure, a sub-σ-algebra and a label with countably many values, measurable atoms
and finite conditional entropy, the real-valued conditional information is integrable. -/
theorem integrable_toReal_condInformation [IsFiniteMeasure μ] [Countable ι] (hm : m ≤ mX)
    {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hfin : condExpCountablePartitionEntropy μ m a ≠ ∞) :
    Integrable (fun x ↦ (condInformation μ m a x).toReal) μ :=
  integrable_toReal_of_lintegral_ne_top (measurable_condInformation hm ha).aemeasurable
    (by rwa [lintegral_condInformation hm ha])

/-- The real-valued conditional information integrates to the conditional entropy, for a finite
measure, a sub-σ-algebra and a label with countably many values and measurable atoms. If the
conditional entropy is `∞`, both sides are `0`. -/
theorem integral_toReal_condInformation [IsFiniteMeasure μ] [Countable ι] (hm : m ≤ mX)
    {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) :
    ∫ x, (condInformation μ m a x).toReal ∂μ =
      (condExpCountablePartitionEntropy μ m a).toReal := by
  rw [integral_toReal (measurable_condInformation hm ha).aemeasurable
    (ae_condInformation_lt_top hm ha), lintegral_condInformation hm ha]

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
label with countably many values and measurable atoms. -/
theorem ae_tendsto_toReal_condInformation_iSup [IsFiniteMeasure μ] [Countable ι]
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
filtration `ℱ` and a label with countably many values and measurable atoms, if the supremum of the
conditional informations given `ℱ n` has finite lower integral, then the real-valued conditional
information given `ℱ n` converges in `L¹` to the conditional information given `⨆ n, ℱ n`. The
hypothesis holds for a label with finitely many values
(`TauCeti.lintegral_iSup_condInformation_lt_top`) and, on a probability space, for a label of
finite entropy
(`TauCeti.lintegral_iSup_condInformation_lt_top_of_countablePartitionEntropy_ne_top`). -/
theorem tendsto_lintegral_enorm_toReal_condInformation_sub [IsFiniteMeasure μ] [Countable ι]
    (ℱ : Filtration ℕ mX) {a : X → ι} (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hS : ∫⁻ x, ⨆ n, condInformation μ (ℱ n) a x ∂μ ≠ ∞) :
    Tendsto (fun n ↦ ∫⁻ x, ‖(condInformation μ (ℱ n) a x).toReal -
      (condInformation μ (⨆ n, ℱ n) a x).toReal‖ₑ ∂μ) atTop (𝓝 0) := by
  simp only [← ofReal_norm]
  exact tendsto_lintegral_norm_of_dominated_convergence
    (fun n ↦ (measurable_condInformation (ℱ.le n) ha).ennreal_toReal.aestronglyMeasurable)
    (integrable_toReal_iSup_condInformation ℱ ha hS).hasFiniteIntegral
    (ae_all_iff.1 (ae_norm_toReal_condInformation_le_iSup ℱ ha hS))
    (ae_tendsto_toReal_condInformation_iSup ℱ ha)

end TauCeti
