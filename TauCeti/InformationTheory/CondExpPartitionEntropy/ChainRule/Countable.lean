/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.CondExpPartitionEntropy.Countable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Data.Set.Prod
import TauCeti.MeasureTheory.MeasurableSpace.Sup
import TauCeti.InformationTheory.CondExpPartitionEntropy.ChainRule

/-!
# The conditional chain rule for countable labels

For a finite measure and countable labels, the entropy of a pair given `m` is the entropy of
the first label given `m` plus the entropy of the second given `m ⊔ σ(a)`. This identity holds
in `ℝ≥0∞`, including infinite entropies.
-/

public section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace TauCeti

variable {X ι κ : Type*} {m mX : MeasurableSpace X} {μ : Measure X} [IsFiniteMeasure μ]
  {a : X → ι} {b : X → κ}

private theorem ofReal_condAtomProb_ae_eq_condLExp {c : X → ι} {i : ι}
    (hi : NullMeasurableSet (c ⁻¹' {i}) μ) :
    (fun x ↦ ENNReal.ofReal (condAtomProb μ m c i x)) =ᵐ[μ]
      condLExp m μ ((c ⁻¹' {i}).indicator 1) := by
  rw [condAtomProb_def]
  have heq : (fun x ↦ ENNReal.ofReal ((c ⁻¹' {i}).indicator (1 : X → ℝ) x)) =
      (c ⁻¹' {i}).indicator (1 : X → ℝ≥0∞) := by
    ext x
    by_cases hx : x ∈ c ⁻¹' {i} <;> simp [hx]
  rw [← heq]
  exact (condLExp_ofReal m ((integrable_const 1).indicator₀ hi) (.of_forall fun x ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) x)).symm

/-- The conditional probabilities of the countably many atoms of the pair inside one
atom of the first label add up to that first atom's conditional probability. -/
theorem tsum_ofReal_condAtomProb_pair_ae_eq [Countable κ] {i : ι}
    (hi : NullMeasurableSet (a ⁻¹' {i}) μ) (hb : ∀ j, NullMeasurableSet (b ⁻¹' {j}) μ) :
    (fun x ↦ ∑' j, ENNReal.ofReal (condAtomProb μ m (fun y ↦ (a y, b y)) (i, j) x)) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (condAtomProb μ m a i x) := by
  let f (j : κ) : X → ℝ≥0∞ := (a ⁻¹' {i} ∩ b ⁻¹' {j}).indicator 1
  have hf (j : κ) : AEMeasurable (f j) μ :=
    measurable_const.aemeasurable.indicator₀ (hi.inter (hb j))
  have hsum : ∑' j, f j = (a ⁻¹' {i}).indicator 1 := by
    ext x
    rw [ENNReal.tsum_apply, tsum_eq_single (b x)]
    · by_cases hx : x ∈ a ⁻¹' {i} <;> simp [f, hx]
    · intro j hj
      simp [f, Ne.symm hj]
  have hpair (j : κ) :
      (fun x ↦ ENNReal.ofReal (condAtomProb μ m (fun y ↦ (a y, b y)) (i, j) x)) =ᵐ[μ]
        condLExp m μ (f j) := by
    simpa only [f, preimage_prodMk_singleton] using
      (ofReal_condAtomProb_ae_eq_condLExp (m := m) (c := fun y ↦ (a y, b y)) (i := (i, j))
        (by rw [preimage_prodMk_singleton]; exact hi.inter (hb j)))
  filter_upwards [ae_all_iff.2 hpair, condLExp_tsum m hf,
    ofReal_condAtomProb_ae_eq_condLExp (m := m) hi] with x hj hcond hi'
  rw [hsum, ENNReal.tsum_apply] at hcond
  exact (tsum_congr hj).trans (hcond.symm.trans hi'.symm)

private theorem lintegral_condAtomProb_mul_eq_setLIntegral {i : ι} {φ : X → ℝ}
    (hm : m ≤ mX) (hi : MeasurableSet (a ⁻¹' {i}))
    (hφm : StronglyMeasurable[m] φ) (hφint : Integrable φ μ) (hφnn : 0 ≤ᵐ[μ] φ) :
    (∫⁻ x, ENNReal.ofReal (condAtomProb μ m a i x) * ENNReal.ofReal (φ x) ∂μ) =
      ∫⁻ x in a ⁻¹' {i}, ENNReal.ofReal (φ x) ∂μ := by
  have hind : φ * (a ⁻¹' {i}).indicator 1 = (a ⁻¹' {i}).indicator φ := by
    ext x
    by_cases hx : x ∈ a ⁻¹' {i} <;> simp [hx]
  have hprod : Integrable (φ * (a ⁻¹' {i}).indicator 1) μ := by
    rw [hind]
    exact hφint.indicator hi
  have hce : μ[φ * (a ⁻¹' {i}).indicator 1 | m] =ᵐ[μ] φ * condAtomProb μ m a i := by
    rw [condAtomProb_def]
    exact condExp_mul_of_stronglyMeasurable_left hφm hprod ((integrable_const 1).indicator hi)
  have hpn : 0 ≤ᵐ[μ] φ * condAtomProb μ m a i := by
    filter_upwards [hφnn, condAtomProb_mem_Icc (μ := μ) (m := m) a i] with x hx hp
    exact mul_nonneg hx hp.1
  have hmul : Integrable (φ * condAtomProb μ m a i) μ := integrable_condExp.congr hce
  calc
    _ = ∫⁻ x, ENNReal.ofReal ((φ * condAtomProb μ m a i) x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hφnn] with x hx
      rw [Pi.mul_apply, ENNReal.ofReal_mul hx, mul_comm]
    _ = ENNReal.ofReal (∫ x, (φ * condAtomProb μ m a i) x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hmul hpn).symm
    _ = ∫⁻ x in a ⁻¹' {i}, ENNReal.ofReal (φ x) ∂μ := by
      rw [← integral_congr_ae hce, integral_condExp hm, hind, integral_indicator hi]
      exact ofReal_integral_eq_lintegral_ofReal hφint.integrableOn (ae_restrict_of_ae hφnn)

private theorem lintegral_condAtomRatio_row [Countable κ] {i : ι}
    (hm : m ≤ mX) (hi : MeasurableSet (a ⁻¹' {i}))
    (hb : ∀ j, NullMeasurableSet (b ⁻¹' {j}) μ) :
    (∫⁻ x, ∑' j, ENNReal.ofReal
        (negMulLog (condAtomProb μ m (fun y ↦ (a y, b y)) (i, j) x)) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (negMulLog (condAtomProb μ m a i x)) ∂μ) +
        ∑' j, ∫⁻ x in a ⁻¹' {i}, ENNReal.ofReal (negMulLog (condAtomRatio μ m a b i j x)) ∂μ := by
  let p := condAtomProb μ m a i
  let r (j : κ) := condAtomProb μ m (fun y ↦ (a y, b y)) (i, j)
  let q (j : κ) := condAtomRatio μ m a b i j
  let φ (j : κ) (x : X) := negMulLog (q j x)
  have hφm (j : κ) : StronglyMeasurable[m] (φ j) :=
    Measurable.stronglyMeasurable <|
      continuous_negMulLog.measurable.comp (stronglyMeasurable_condAtomRatio a b i j).measurable
  have hq (j : κ) : ∀ᵐ x ∂μ, q j x ∈ Icc (0 : ℝ) 1 :=
    condAtomRatio_mem_Icc j hi.nullMeasurableSet (hb j)
  have hpull : ∀ᵐ x ∂μ, ∀ j, q j x * p x = r j x :=
    ae_all_iff.2 fun j ↦ condAtomRatio_mul_ae_eq j hi.nullMeasurableSet (hb j)
  have hrow : (fun x ↦ ∑' j, ENNReal.ofReal (negMulLog (r j x))) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (negMulLog (p x)) +
        ∑' j, ENNReal.ofReal (p x) * ENNReal.ofReal (φ j x) := by
    filter_upwards [condAtomProb_mem_Icc (μ := μ) (m := m) a i, ae_all_iff.2 hq,
      hpull, tsum_ofReal_condAtomProb_pair_ae_eq (m := m) hi.nullMeasurableSet hb] with
      x hp hq' hqr hsum
    have hlog : 0 ≤ -log (p x) := neg_nonneg.mpr (log_nonpos hp.1 hp.2)
    have hterm (j : κ) : ENNReal.ofReal (negMulLog (r j x)) =
        ENNReal.ofReal (r j x) * ENNReal.ofReal (-log (p x)) +
          ENNReal.ofReal (p x) * ENNReal.ofReal (φ j x) := by
      rw [← ENNReal.ofReal_mul' hlog, ← ENNReal.ofReal_mul hp.1, ← ENNReal.ofReal_add
        (mul_nonneg (by rw [← hqr j]; exact mul_nonneg (hq' j).1 hp.1) hlog)
        (mul_nonneg hp.1 (negMulLog_nonneg (hq' j).1 (hq' j).2))]
      congr 1
      rw [← hqr j, mul_comm (q j x), negMulLog_mul, negMulLog_eq_neg]
      ring
    simp_rw [hterm]
    rw [tsum_add, ENNReal.tsum_mul_right, hsum, ← ENNReal.ofReal_mul hp.1]
    rw [show p x * -log (p x) = negMulLog (p x) by simp [negMulLog_eq_neg]]
  have hpm : AEMeasurable (fun x ↦ ENNReal.ofReal (negMulLog (p x))) μ :=
    (continuous_negMulLog.measurable.comp
      ((stronglyMeasurable_condAtomProb a i).mono hm).measurable).ennreal_ofReal.aemeasurable
  have hprod (j : κ) :
      AEMeasurable (fun x ↦ ENNReal.ofReal (p x) * ENNReal.ofReal (φ j x)) μ :=
    (((stronglyMeasurable_condAtomProb a i).mono hm).measurable.ennreal_ofReal.mul
      ((hφm j).mono hm).measurable.ennreal_ofReal).aemeasurable
  rw [lintegral_congr_ae hrow, lintegral_add_left' hpm, lintegral_tsum hprod]
  congr 1
  refine tsum_congr fun j ↦ lintegral_condAtomProb_mul_eq_setLIntegral hm hi (hφm j) ?_ ?_
  · refine Integrable.of_bound ((hφm j).mono hm).aestronglyMeasurable 1 ?_
    filter_upwards [hq j] with x hx
    exact (Real.norm_of_nonneg (negMulLog_nonneg hx.1 hx.2)).trans_le
      ((negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1))
  · filter_upwards [hq j] with x hx
    exact negMulLog_nonneg hx.1 hx.2

omit [IsFiniteMeasure μ] in
private theorem measurable_ofReal_negMulLog_condAtomProb {η : Type*} (c : X → η) (k : η)
    (hm : m ≤ mX) :
    Measurable fun x ↦ ENNReal.ofReal (negMulLog (condAtomProb μ m c k x)) :=
  (continuous_negMulLog.measurable.comp
    ((stronglyMeasurable_condAtomProb c k).mono hm).measurable).ennreal_ofReal

private theorem condExpCountablePartitionEntropy_sup_comap_eq_tsum [Countable ι] [Countable κ]
    (hm : m ≤ mX) (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hb : ∀ j, NullMeasurableSet (b ⁻¹' {j}) μ) :
    condExpCountablePartitionEntropy μ (m ⊔ MeasurableSpace.comap a ⊤) b =
      ∑' i, ∑' j, ∫⁻ x in a ⁻¹' {i},
        ENNReal.ofReal (negMulLog (condAtomRatio μ m a b i j x)) ∂μ := by
  classical
  have hm' := MeasurableSpace.sup_comap_le_of_measurableSet_preimage_singleton hm ha
  let g (i : ι) (j : κ) (x : X) := ENNReal.ofReal (negMulLog (condAtomRatio μ m a b i j x))
  have hg (i : ι) (j : κ) : Measurable (g i j) :=
    (continuous_negMulLog.measurable.comp
      ((stronglyMeasurable_condAtomRatio a b i j).mono hm).measurable).ennreal_ofReal
  rw [condExpCountablePartitionEntropy_def, lintegral_tsum fun j ↦
    (measurable_ofReal_negMulLog_condAtomProb (μ := μ) b j hm').aemeasurable,
    tsum_comm]
  refine tsum_congr fun j ↦ ?_
  have hgj : (fun x ↦ ENNReal.ofReal
      (negMulLog (condAtomProb μ (m ⊔ MeasurableSpace.comap a ⊤) b j x))) =ᵐ[μ]
      fun x ↦ ∑' i, (a ⁻¹' {i}).indicator (g i j) x := by
    filter_upwards [condAtomProb_sup_comap_ae_eq (μ := μ) (m := m) ha hb j] with x hx
    rw [tsum_eq_single (a x)]
    · simp [g, hx]
    · intro i hi
      exact indicator_of_notMem (by simpa using Ne.symm hi) _
  rw [lintegral_congr_ae hgj, lintegral_tsum fun i ↦ ((hg i j).indicator (ha i)).aemeasurable]
  exact tsum_congr fun i ↦ lintegral_indicator (ha i) _

/-- **Countable conditional chain rule.** For a finite measure and countable labels, the
conditional entropy of the pair is the sum of the conditional entropy of the first label
and that of the second after adjoining the first label's σ-algebra to the conditioning
σ-algebra. The equality is in `ℝ≥0∞`. -/
theorem condExpCountablePartitionEntropy_pair [Countable ι] [Countable κ]
    (hm : m ≤ mX) (ha : ∀ i, MeasurableSet (a ⁻¹' {i}))
    (hb : ∀ j, NullMeasurableSet (b ⁻¹' {j}) μ) :
    condExpCountablePartitionEntropy μ m (fun x ↦ (a x, b x)) =
      condExpCountablePartitionEntropy μ m a +
        condExpCountablePartitionEntropy μ (m ⊔ MeasurableSpace.comap a ⊤) b := by
  rw [condExpCountablePartitionEntropy_sup_comap_eq_tsum hm ha hb,
    condExpCountablePartitionEntropy_def _ _ a, lintegral_tsum fun i ↦
      (measurable_ofReal_negMulLog_condAtomProb (μ := μ) a i hm).aemeasurable,
    condExpCountablePartitionEntropy_def _ _ (fun x ↦ (a x, b x)),
    lintegral_tsum fun k ↦
      (measurable_ofReal_negMulLog_condAtomProb (μ := μ) (fun x ↦ (a x, b x)) k hm).aemeasurable,
    tsum_prod', ← tsum_add]
  exact tsum_congr fun i ↦ by
    rw [← lintegral_tsum fun j ↦
      (measurable_ofReal_negMulLog_condAtomProb (μ := μ) _ (i, j) hm).aemeasurable]
    exact lintegral_condAtomRatio_row hm (ha i) hb

end TauCeti
