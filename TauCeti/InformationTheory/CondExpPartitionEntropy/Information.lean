/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.SupInformation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# The conditional information function and its convergence along a filtration

For a label `a : X → ι` with finitely many values and measurable atoms, the conditional
information `TauCeti.condInformation μ m a x = -log μ[1_{a = a x} | m] x` integrates to the
conditional entropy: `∫⁻ x, condInformation μ m a x ∂μ = H(P | m)`
(`TauCeti.lintegral_condInformation`). The key step is that over a measurable set `A`, the lower
integral of an `m`-measurable function `g` equals `∫⁻ μ[1_A | m] * g`
(`TauCeti.setLIntegral_eq_lintegral_ofReal_condExp_mul`), applied to each atom.

Along a filtration `ℱ`, Lévy's upward theorem gives almost-everywhere convergence of the
conditional information given `ℱ n` to the conditional information given `⨆ n, ℱ n`
(`TauCeti.ae_tendsto_condInformation_iSup`). Together with the finite lower integral of the
supremum (`TauCeti.lintegral_iSup_condInformation_lt_top`), dominated convergence upgrades this to
`L¹` convergence (`TauCeti.tendsto_lintegral_enorm_toReal_condInformation_sub`). These are the
martingale inputs of the Shannon–McMillan–Breiman theorem.

## Main results

* `TauCeti.continuous_atomInformation_ofReal`: `p ↦ -log p` (with value `∞` for `p ≤ 0`) is
  continuous from `ℝ` to `ℝ≥0∞`.
* `TauCeti.measurable_condInformation`: the conditional information is measurable.
* `TauCeti.lintegral_condInformation`, `TauCeti.integral_toReal_condInformation`: the conditional
  information integrates to the conditional entropy.
* `TauCeti.ae_condInformation_lt_top`, `TauCeti.integrable_toReal_condInformation`: the
  conditional information is almost everywhere finite and integrable.
* `TauCeti.ae_tendsto_condInformation_iSup`: almost-everywhere convergence along a filtration.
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

/-- The information `-log p` of a real probability `p`, with value `∞` for `p ≤ 0`, is continuous
from `ℝ` to `ℝ≥0∞`. -/
theorem continuous_atomInformation_ofReal :
    Continuous fun p : ℝ ↦ atomInformation (ENNReal.ofReal p) := by
  have hpos {q : ℝ} (hq : 0 < q) :
      atomInformation (ENNReal.ofReal q) = ENNReal.ofReal (-log q) := by
    rw [atomInformation_of_ne_zero (ENNReal.ofReal_pos.2 hq).ne', ENNReal.toReal_ofReal hq.le]
  have hnonpos {q : ℝ} (hq : q ≤ 0) : atomInformation (ENNReal.ofReal q) = ∞ := by
    rw [ENNReal.ofReal_of_nonpos hq, atomInformation_zero]
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  rcases lt_or_ge 0 p with hp | hp
  · have hev : (fun q : ℝ ↦ ENNReal.ofReal (-log q)) =ᶠ[𝓝 p]
        fun q ↦ atomInformation (ENNReal.ofReal q) :=
      (lt_mem_nhds hp).mono fun q hq ↦ (hpos hq).symm
    refine ContinuousAt.congr ?_ hev
    exact ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_log hp.ne').neg
  · rw [ContinuousAt, hnonpos hp, ENNReal.tendsto_nhds_top_iff_nat]
    intro n
    filter_upwards [gt_mem_nhds (hp.trans_lt (exp_pos (-(n : ℝ))))] with q hq
    rcases le_or_gt q 0 with hq0 | hq0
    · rw [hnonpos hq0]
      exact ENNReal.natCast_lt_top n
    · rw [hpos hq0, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg n)]
      rw [← log_lt_iff_lt_exp hq0] at hq
      linarith

/-- The conditional information agrees on the atom `a ⁻¹' {i}` with the information of the
conditional probability of that atom. -/
theorem condInformation_of_mem {a : X → ι} {i : ι} {x : X} (hx : x ∈ a ⁻¹' {i}) :
    condInformation μ m a x = atomInformation (ENNReal.ofReal (condAtomProb μ m a i x)) := by
  rw [condInformation_def, show a x = i from hx]

/-- The information of the conditional probability of an atom is measurable, for a
sub-σ-algebra `m`. -/
theorem measurable_atomInformation_condAtomProb (a : X → ι) (i : ι) :
    Measurable[m] fun x ↦ atomInformation (ENNReal.ofReal (condAtomProb μ m a i x)) :=
  measurable_atomInformation.comp
    (ENNReal.measurable_ofReal.comp (stronglyMeasurable_condAtomProb a i).measurable)

/-- For a label with countably many values and measurable atoms, the conditional information
given a sub-σ-algebra `m` is measurable. -/
theorem measurable_condInformation [Countable ι] (hm : m ≤ mX) {a : X → ι}
    (ha : ∀ i, MeasurableSet (a ⁻¹' {i})) : Measurable (condInformation μ m a) := by
  intro s hs
  have : condInformation μ m a ⁻¹' s = ⋃ i, a ⁻¹' {i} ∩
      (fun x ↦ atomInformation (ENNReal.ofReal (condAtomProb μ m a i x))) ⁻¹' s := by
    ext x
    simp [condInformation_def]
  rw [this]
  exact MeasurableSet.iUnion fun i ↦
    (ha i).inter ((measurable_atomInformation_condAtomProb (μ := μ) a i).mono hm le_rfl hs)

/-- Over a measurable set `A`, the lower integral of an `m`-measurable function `g` equals its
lower integral against the conditional probability `μ[1_A | m]`, for a finite measure and a
sub-σ-algebra `m`. -/
theorem setLIntegral_eq_lintegral_ofReal_condExp_mul [IsFiniteMeasure μ] (hm : m ≤ mX)
    {A : Set X} (hA : MeasurableSet A) {g : X → ℝ≥0∞} (hg : Measurable[m] g) :
    ∫⁻ x in A, g x ∂μ = ∫⁻ x, ENNReal.ofReal (μ[A.indicator (1 : X → ℝ) | m] x) * g x ∂μ := by
  set p := μ[A.indicator (1 : X → ℝ) | m]
  have hp_meas : Measurable p := (stronglyMeasurable_condExp.measurable).mono hm le_rfl
  have hint : Integrable (A.indicator (1 : X → ℝ)) μ := (integrable_const 1).indicator hA
  have hp0 : 0 ≤ᵐ[μ] p :=
    condExp_nonneg (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have key : (μ.restrict A).trim hm =
      (μ.withDensity fun x ↦ ENNReal.ofReal (p x)).trim hm := by
    refine @Measure.ext _ m _ _ fun s hs ↦ ?_
    rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs,
      Measure.restrict_apply (hm s hs), withDensity_apply _ (hm s hs),
      ← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
        (ae_restrict_of_ae hp0), setIntegral_condExp hm hint hs, integral_indicator hA,
      Measure.restrict_restrict hA]
    simp [ofReal_measureReal, inter_comm]
  calc ∫⁻ x in A, g x ∂μ = ∫⁻ x, g x ∂((μ.restrict A).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ x, g x ∂((μ.withDensity fun x ↦ ENNReal.ofReal (p x)).trim hm) := by rw [key]
    _ = ∫⁻ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)) := lintegral_trim hm hg
    _ = ∫⁻ x, ENNReal.ofReal (p x) * g x ∂μ :=
        lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp hp_meas)
          (hg.mono hm le_rfl)

/-- For `p ≥ 0`, `p` times the information of `p` is `negMulLog p`. -/
theorem ofReal_mul_atomInformation_ofReal {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal p * atomInformation (ENNReal.ofReal p) = ENNReal.ofReal (negMulLog p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  rw [atomInformation_of_ne_zero (ENNReal.ofReal_pos.2 hp).ne', ENNReal.toReal_ofReal hp.le,
    ← ENNReal.ofReal_mul hp.le, negMulLog, neg_mul, mul_neg]

/-- One atom: the lower integral of the conditional information over the atom `a ⁻¹' {i}` is the
entropy term `∫ negMulLog μ[1_{a = i} | m]`. -/
theorem setLIntegral_condInformation [IsFiniteMeasure μ] (hm : m ≤ mX) {a : X → ι} {i : ι}
    (hi : MeasurableSet (a ⁻¹' {i})) :
    ∫⁻ x in a ⁻¹' {i}, condInformation μ m a x ∂μ =
      ENNReal.ofReal (∫ x, negMulLog (condAtomProb μ m a i x) ∂μ) := by
  rw [setLIntegral_congr_fun hi fun x hx ↦ condInformation_of_mem (μ := μ) (m := m) hx,
    setLIntegral_eq_lintegral_ofReal_condExp_mul hm hi
      (measurable_atomInformation_condAtomProb a i),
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
  have h0 : ∫⁻ _, (0 : ℝ≥0∞) ∂μ = 0 := lintegral_zero
  rw [← h0]
  refine tendsto_lintegral_of_dominated_convergence (fun x ↦ S x + condInformation μ
    (⨆ n, ℱ n) a x) (fun n ↦ (((hmeas n).ennreal_toReal.sub
      hmeas'.ennreal_toReal).eNorm)) (fun n ↦ Eventually.of_forall fun x ↦ ?_) ?_ ?_
  · refine (eNorm_sub_le).trans (add_le_add ?_ ?_)
    · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le.trans (le_iSup (fun n ↦ condInformation μ (ℱ n) a x) n)
    · rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  · rw [lintegral_add_left hS, lintegral_condInformation hle ha]
    exact ENNReal.add_ne_top.2 ⟨(lintegral_iSup_condInformation_lt_top ha ℱ).ne,
      ENNReal.ofReal_ne_top⟩
  · filter_upwards [ae_tendsto_condInformation_iSup (μ := μ) ℱ a,
      ae_condInformation_lt_top (μ := μ) hle ha] with x hx hfin
    have h := (ENNReal.tendsto_toReal hfin.ne).comp hx
    simpa using (tendsto_sub_nhds_zero_iff.2 h).eNorm

end TauCeti
