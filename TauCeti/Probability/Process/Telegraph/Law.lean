/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Telegraph.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# The law of the telegraph position

`TauCeti.Probability.exists_map_telegraphPosition_eq` separates the paths without a switch from
the absolutely continuous part of the law. This gives the endpoint masses for arbitrary
initial sign probabilities and either sign of the nonzero speed.

On paths with exactly `n + 1` switches, the last completed holding time has coefficient
`2 c σ (-1)^n` in the position. We can therefore test against a Lebesgue null set using
independence before imposing the count constraint.

For the symmetric start and positive speed see Alexander D. Kolesnik, *The explicit
probability distribution of the sum of two telegraph processes*, arXiv:1402.6866v1,
§2, equations (2.1), (2.2) and (2.5).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {σ : Ω → ℝ} {c t : ℝ}
variable [MeasurableSpace Ω] {P : Measure Ω} {a : ℝ≥0}

/-- The affine expression for a positive switch count avoids every Lebesgue null set,
even before restriction to the event specifying that count. -/
private theorem ae_telegraph_sum_notMem (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (n : ℕ) (hlaw : HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    {A : Set ℝ} (hA : MeasurableSet A) (hnull : volume A = 0)
    {d : ℝ} (hd : d ≠ 0) (t : ℝ) :
    ∀ᵐ ω ∂P, (∑ k ∈ Finset.range (n + 1), d * ((-1) ^ k - (-1) ^ (n + 1)) * T k ω) +
      d * (-1) ^ (n + 1) * t ∉ A := by
  have := hindep.isProbabilityMeasure
  let w (k : ℕ) := d * ((-1 : ℝ) ^ k - (-1) ^ (n + 1))
  have hw : w n ≠ 0 := by
    simp [w, pow_succ, ← two_mul, hd]
  let X (k : ℕ) (ω : Ω) := w k * (T k ω : ℝ)
  let Y := ∑ k ∈ Finset.range n, X k
  have hm (k : ℕ) : Measurable (X k) :=
    measurable_const.mul (measurable_coe_nnreal_real.comp (hT k))
  have hY : Measurable Y := by
    unfold Y
    fun_prop
  have hi : iIndepFun X P := hindep.comp (fun k (x : ℝ≥0) ↦ w k * (x : ℝ))
    (fun _ ↦ measurable_const.mul measurable_coe_nnreal_real)
  have hx : P.map (X n) ≪ volume := by
    have he : P.map (X n) = (expMeasure a).map (fun r ↦ w n * r) := by
      rw [← hlaw.map_eq]
      exact (Measure.map_map (measurable_const.mul measurable_id)
        (measurable_coe_nnreal_real.comp (hT n))).symm
    rw [he, expMeasure_eq_withDensity]
    exact ((Measure.quasiMeasurePreserving_smul volume hw).mono_left
      (withDensity_absolutelyContinuous _ _)).absolutelyContinuous
  have hac : P.map (Y + X n) ≪ volume := by
    rw [(hi.indepFun_sum_range_succ hm n).map_add_eq_map_conv_map hY (hm n)]
    exact Measure.conv_absolutelyContinuous hx
  let b := d * (-1) ^ (n + 1) * t
  have hzero : P.map (Y + X n) ((· + b) ⁻¹' A) = 0 :=
    hac (by rw [measure_preimage_add_right, hnull])
  rw [Measure.map_apply (hY.add (hm n)) (hA.preimage (by fun_prop))] at hzero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω
  rw [Finset.sum_range_succ]
  change Y ω + X n ω + b ∉ A at hω
  rw [show Y ω = ∑ k ∈ Finset.range n, X k ω from Finset.sum_apply _ _ _] at hω
  exact hω

private theorem absolutelyContinuous_map_telegraphPosition_restrict (hT : ∀ n, Measurable (T n))
    (hindep : iIndepFun T P) (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hσm : Measurable σ) (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1) (hc : c ≠ 0) (ht : 0 ≤ t) :
    (P.restrict {ω | t < (T 0 ω : ℝ)}ᶜ).map (telegraphPosition c σ T t) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hnull ↦ ?_
  rw [Measure.map_apply (measurable_telegraphPosition hT hσm t) hA,
    Measure.restrict_apply (hA.preimage (measurable_telegraphPosition hT hσm t))]
  have havoid {d : ℝ} (hd : d ≠ 0) (n : ℕ) :=
    ae_telegraph_sum_notMem hT hindep n (hlaw n) hA hnull hd t
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_tendsto_arrival_atTop_of_expMeasure hindep hlaw,
    ae_all_iff.mpr (havoid hc), ae_all_iff.mpr (havoid (neg_ne_zero.mpr hc)), hσ]
    with ω hω hp hm hs
  rintro ⟨hmem, hfirst⟩
  have he := renewalCountNat_eq_renewalCountNat_sub_add_one hω
    ((Real.le_toNNReal_iff_coe_le ht).2 (le_of_not_gt hfirst))
  rw [mem_preimage, telegraphPosition_eq_sum_of_renewalCountNat_eq ht he] at hmem
  rcases hs with h | h
  · rw [h, mul_one] at hmem
    exact hp _ hmem
  · rw [h, mul_neg_one] at hmem
    exact hm _ hmem

private theorem map_telegraphPosition_no_switch [IsProbabilityMeasure P]
    (hlaw : HasLaw (fun ω ↦ (T 0 ω : ℝ)) (expMeasure a) P)
    (hσm : Measurable σ) (hT : Measurable (T 0))
    (hind : IndepFun σ (fun ω ↦ (T 0 ω : ℝ)) P) (ht : 0 ≤ t) (c s : ℝ) :
    (P.restrict ({ω | σ ω = s} ∩ {ω | t < (T 0 ω : ℝ)})).map (telegraphPosition c σ T t) =
      ENNReal.ofReal (P.real {ω | σ ω = s} * Real.exp (-(a * t))) •
        Measure.dirac (c * s * t) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast pos_of_hasLaw_expMeasure hlaw
  have hE := (measurableSet_eq_fun hσm (measurable_const (a := s))).inter
    (measurableSet_lt (measurable_const (a := t)) (measurable_coe_nnreal_real.comp hT))
  have heq : telegraphPosition c σ T t =ᵐ[P.restrict ({ω | σ ω = s} ∩
      {ω | t < (T 0 ω : ℝ)})] fun _ ↦ c * s * t := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have hs : σ ω = s := hω.1
    rw [telegraphPosition_of_nonneg_of_le c σ T ht (le_of_lt hω.2), hs]
  have hp := hind.measure_inter_preimage_eq_mul {s} (Ioi t)
    (measurableSet_singleton _) measurableSet_Ioi
  rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi,
    hlaw.map_eq, measure_Ioi_expMeasure ha, ite_eq_left ht] at hp
  rw [Measure.map_congr heq, Measure.map_const, Measure.restrict_apply_univ,
    ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
  exact congrArg (· • Measure.dirac (c * s * t)) hp

private theorem exists_map_telegraphPosition_eq_of_measurable
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hσm : Measurable σ) (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1)
    (hσT : IndepFun σ (T 0) P) (hc : c ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ∃ ν : Measure ℝ, ν ≪ volume ∧ ν (Ioo (-(|c| * t)) (|c| * t))ᶜ = 0 ∧
      P.map (telegraphPosition c σ T t) =
        ENNReal.ofReal (P.real {ω | σ ω = 1} * Real.exp (-(a * t))) • Measure.dirac (c * t) +
          ENNReal.ofReal (P.real {ω | σ ω = -1} * Real.exp (-(a * t))) •
            Measure.dirac (-(c * t)) + ν := by
  have := hindep.isProbabilityMeasure
  let E := {ω | t < (T 0 ω : ℝ)}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_coe_nnreal_real.comp (hT 0))
  have hX := measurable_telegraphPosition (c := c) hT hσm t
  have hac := absolutelyContinuous_map_telegraphPosition_restrict hT hindep hlaw hσm hσ hc ht
  refine ⟨_, hac, ?_, ?_⟩
  · have hb : ∀ᵐ x ∂(P.restrict Eᶜ).map (telegraphPosition c σ T t), |x| ≤ |c| * t := by
      refine (ae_map_iff hX.aemeasurable (measurableSet_le (continuous_abs.measurable)
        measurable_const)).2 ?_
      filter_upwards [ae_restrict_of_ae hσ] with ω hs
      have hs : |σ ω| = 1 := by rcases hs with h | h <;> simp [h]
      simpa only [abs_mul, hs, mul_one, abs_of_nonneg ht] using abs_telegraphPosition_le c σ T t ω
    apply mem_ae_iff.mp
    filter_upwards [hb, hac.ae_le (Ioo_ae_eq_Icc (a := -(|c| * t)) (b := |c| * t))]
      with x hx he
    exact he.mpr (abs_le.mp hx)
  · have hsplit : E =ᵐ[P] ({ω | σ ω = 1} ∩ E) ∪ ({ω | σ ω = -1} ∩ E) := by
      filter_upwards [hσ] with ω hs
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, ← or_and_right, hs, true_and]
    have hd : Disjoint ({ω | σ ω = 1} ∩ E) ({ω | σ ω = -1} ∩ E) := by
      simp only [Set.disjoint_left, mem_inter_iff, mem_ofPred_eq]
      grind
    have hatom := map_telegraphPosition_no_switch (hlaw 0) hσm (hT 0)
      (hσT.comp measurable_id measurable_coe_nnreal_real) ht c
    conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := P) hE, Measure.map_add _ _ hX]
    congr 1
    rw [Measure.restrict_congr_set hsplit, Measure.restrict_union hd
      ((measurableSet_eq_fun hσm measurable_const).inter hE),
      Measure.map_add _ _ hX, hatom 1, hatom (-1)]
    simp

/-- The law of the telegraph position consists of two Dirac terms for the paths without
a switch and an absolutely continuous measure carried by the open interval between them.
For the almost surely binary sign, independence from the first holding time suffices. At time zero
both Dirac terms are at the origin. -/
theorem exists_map_telegraphPosition_eq (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure a) P)
    (hσm : AEMeasurable σ P) (hσ : ∀ᵐ ω ∂P, σ ω = 1 ∨ σ ω = -1)
    (hσT : IndepFun σ (T 0) P) (hc : c ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ∃ ν : Measure ℝ, ν ≪ volume ∧ ν (Ioo (-(|c| * t)) (|c| * t))ᶜ = 0 ∧
      P.map (telegraphPosition c σ T t) =
        ENNReal.ofReal (P.real {ω | σ ω = 1} * Real.exp (-(a * t))) • Measure.dirac (c * t) +
          ENNReal.ofReal (P.real {ω | σ ω = -1} * Real.exp (-(a * t))) •
            Measure.dirac (-(c * t)) + ν := by
  have hT (n : ℕ) : AEMeasurable (T n) P :=
    aemeasurable_coe_nnreal_real_iff.mp (hlaw n).aemeasurable
  let U (n : ℕ) := (hT n).mk (T n)
  have he (n : ℕ) : T n =ᵐ[P] U n := (hT n).ae_eq_mk
  have hs := hσm.ae_eq_mk
  have hpos : telegraphPosition c σ T t =ᵐ[P] telegraphPosition c (hσm.mk σ) U t := by
    filter_upwards [renewalCountNat_congr_ae he, hs] with ω hn hsign
    simp only [telegraphPosition_def, telegraphVelocity_def, hn, hsign]
  have hmass (s : ℝ) : P.real {ω | σ ω = s} = P.real {ω | hσm.mk σ ω = s} := by
    apply measureReal_congr
    filter_upwards [hs] with ω h
    simp only [h]
  rw [Measure.map_congr hpos, hmass 1, hmass (-1)]
  refine exists_map_telegraphPosition_eq_of_measurable (fun n ↦ (hT n).measurable_mk)
    (hindep.congr he) (fun n ↦ (hlaw n).congr ?_) hσm.measurable_mk ?_
    (hσT.congr hs (he 0)) hc t ht
  · exact (he n).symm.fun_comp (fun x : ℝ≥0 ↦ (x : ℝ))
  · filter_upwards [hs, hσ] with ω h hsign
    rwa [← h]

end TauCeti.Probability
