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

`TauCeti.Probability.map_telegraphPosition_eq` separates the paths without a switch from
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
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable
    (hm n).aemeasurable).1 (hi.indepFun_sum_range_succ hm n)
  let b := d * (-1) ^ (n + 1) * t
  let B := (fun p : ℝ × ℝ ↦ p.2 + p.1 + b) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (by fun_prop)
  have hzero : P ((fun ω ↦ (Y ω, X n ω)) ⁻¹' B) = 0 := by
    rw [← Measure.map_apply (hY.prodMk (hm n)) hB, hmap, Measure.prod_apply hB]
    rw [← lintegral_zero (μ := P.map Y)]
    refine lintegral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hx : P.map (X n) = (expMeasure a).map (fun r ↦ w n * r) := by
      rw [← hlaw.map_eq]
      exact (Measure.map_map (measurable_const.mul measurable_id)
        (measurable_coe_nnreal_real.comp (hT n))).symm
    dsimp only
    rw [hx, Measure.map_apply (by fun_prop) (hB.preimage measurable_prodMk_left),
      expMeasure_eq_withDensity]
    apply withDensity_absolutelyContinuous
    exact (Real.volume_preimage_mul_left hw
      ((fun z ↦ z + y) ⁻¹' ((fun z ↦ z + b) ⁻¹' A))).trans (by
        rw [measure_preimage_add_right, measure_preimage_add_right, hnull, mul_zero])
  simpa only [ae_iff, not_not, Finset.sum_range_succ, B, Set.preimage, mem_ofPred_eq, Y,
    Finset.sum_apply, X, w, b, add_comm (d * _ * (T n _ : ℝ))] using hzero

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
  have hn : renewalCountNat T t.toNNReal ω ≠ 0 := by
    intro he
    have hu := ((renewalCountNat_eq_iff hω).mp he).2
    rw [arrival_succ, arrival_zero, zero_add, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht] at hu
    exact hfirst hu
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [mem_preimage, telegraphPosition_eq_sum_of_renewalCountNat_eq ht he] at hmem
  rcases hs with h | h
  · rw [h, mul_one] at hmem
    exact hp n hmem
  · rw [h, mul_neg_one] at hmem
    exact hm n hmem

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

/-- The law of the telegraph position consists of two Dirac terms for the paths without
a switch and an absolutely continuous measure carried by the open interval between them.
For the almost surely binary sign, independence from the first holding time suffices. At time zero
both Dirac terms are at the origin. -/
theorem map_telegraphPosition_eq (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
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
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hb, hac.ae_le (volume.ae_ne (-(|c| * t))),
      hac.ae_le (volume.ae_ne (|c| * t))] with x hx hl hu
    exact not_not.mpr ⟨lt_of_le_of_ne (abs_le.mp hx).1 hl.symm,
      lt_of_le_of_ne (abs_le.mp hx).2 hu⟩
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

end TauCeti.Probability
