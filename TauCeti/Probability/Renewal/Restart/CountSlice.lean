/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Restart.Basic
public import TauCeti.Probability.Distributions.Exponential.Independence
import TauCeti.Probability.Process.Tail.Basic
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Restarting on a fixed count event

When exactly `n` arrivals have occurred by time `t`, the first waiting time after `t` is
the excess of gap `n` over the elapsed time since arrival `n`. If this gap is exponential
and all gaps are independent, the restarted sequence has the law of the sequence starting
at index `n`, even after observing the completed gaps. The other gaps can have arbitrary
laws subject to almost sure nonexplosion. In particular this applies when the rates alternate
between two values.

The proof uses `ProbabilityTheory.HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun`
for the elapsed time and `TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep` for
the untouched gaps. Restricting the measure avoids conditioning on a possibly null event.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition, Wiley, 1971, Chapter XI, §1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ≥0}
  {n : ℕ} {r : ℝ} {B : Set (Fin n → ℝ≥0)}

-- Work with real subtraction so the excess is exactly the overshoot at a random threshold.
private theorem map_gap_sub_elapsed_restrict (hT : ∀ k, Measurable (T k))
    (hindep : iIndepFun T P) (hlaw : HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hB : MeasurableSet B) (t : ℝ≥0) :
    let D := {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω}
    (P.restrict D).map (fun ω ↦ (T n ω : ℝ) - (t - (arrival T n ω : ℝ))) =
      P D • expMeasure r := by
  intro D
  let V := fun ω (i : Fin n) ↦ T i ω
  let θ := fun z : Fin n → ℝ≥0 ↦ (t : ℝ) - (∑ i, z i : ℝ≥0)
  let A := B ∩ {z | ∑ i, z i ≤ t}
  have hV : Measurable V := Measurable.of_eval fun i ↦ hT i
  have hθ : Measurable θ := by unfold θ; fun_prop
  have hA : MeasurableSet A := hB.inter (measurableSet_le (by fun_prop) measurable_const)
  have hsum (ω : Ω) : ∑ i, V ω i = arrival T n ω :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) n).trans (arrival_def T n ω).symm
  have hpos : ∀ᵐ ω ∂P, V ω ∈ A → 0 ≤ θ (V ω) :=
    Eventually.of_forall fun _ h ↦ sub_nonneg.mpr (NNReal.coe_le_coe.mpr h.2)
  have hD : V ⁻¹' A ∩ {ω | θ (V ω) < (T n ω : ℝ)} = D := by
    ext ω
    simp only [A, θ, mem_inter_iff, mem_preimage, mem_ofPred_eq, hsum, sub_lt_iff_lt_add,
      D, arrival_succ, and_assoc]
    rw [add_comm (T n ω : ℝ), ← NNReal.coe_add, NNReal.coe_lt_coe]
  let Y := fun ω ↦ (T n ω : ℝ) - (t - (arrival T n ω : ℝ))
  have hY : Measurable Y :=
    (hT n).coe_nnreal_real.sub (measurable_const.sub (measurable_arrival hT n).coe_nnreal_real)
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_map hg hY, lintegral_smul_measure]
  have h := hlaw.setLIntegral_comp_sub_expMeasure_of_indepFun hV.aemeasurable hθ hA hg
    ((hindep.indepFun_prefix hT n).comp measurable_id measurable_coe_nnreal_real) hpos
  rw [hD] at h
  simpa only [θ, hsum, Y, smul_eq_mul] using h

-- All variables except the unused tail are read from the first n + 1 gaps.
private theorem map_gap_sub_elapsed_tail_restrict (hT : ∀ k, Measurable (T k))
    (hindep : iIndepFun T P) (hlaw : HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hB : MeasurableSet B) (t : ℝ≥0) :
    let D := {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω}
    let Y := fun ω ↦ (T n ω : ℝ) - (t - (arrival T n ω : ℝ))
    let U := fun ω k ↦ T (n + k + 1) ω
    (P.restrict D).map (fun ω ↦ (Y ω, U ω)) =
      P D • P.map (fun ω ↦ ((T n ω : ℝ), U ω)) := by
  intro D Y U
  have := hindep.isProbabilityMeasure
  let S := Iio (n + 1)
  have hm := blockSigma_le (Iio (n + 1)) (fun i _ ↦ hT i)
  have hp : Measurable[blockSigma T S] (fun ω (i : Fin n) ↦ T i ω) := by
    let : MeasurableSpace Ω := blockSigma T S
    exact Measurable.of_eval fun i ↦ measurable_blockSigma_of_mem
      (Z := T) (S := S) (i := i) (by simp [S])
  have ha {k : ℕ} (hk : k ≤ n + 1) : Measurable[blockSigma T S] (arrival T k) :=
    measurable_arrival_of_lt fun _ hi ↦ measurable_blockSigma_of_mem (hi.trans_le hk)
  have hD : MeasurableSet[blockSigma T S] D := (hp hB).inter
    ((measurableSet_le (ha (by omega)) measurable_const).inter
      (measurableSet_lt measurable_const (ha le_rfl)))
  have hX : Measurable[blockSigma T S] (fun ω ↦ (T n ω : ℝ)) :=
    (measurable_blockSigma_of_mem (Z := T) (S := Iio (n + 1)) (i := n)
      (by simp)).coe_nnreal_real
  have hY : Measurable[blockSigma T S] Y :=
    hX.sub (measurable_const.sub (ha (by omega)).coe_nnreal_real)
  have hU : Measurable U := Measurable.of_eval fun k ↦ hT _
  have hu : Measurable[blockSigma T (Ici (n + 1))] U := by
    let : MeasurableSpace Ω := blockSigma T (Ici (n + 1))
    exact Measurable.of_eval fun k ↦ measurable_blockSigma_of_mem
      (Z := T) (S := Ici (n + 1)) (i := n + k + 1) (by simp)
  have hi := (indep_blockSigma_of_disjoint hindep hT
    (Iio_disjoint_Ici (a := n + 1) le_rfl)).symm
  have hi' : IndepFun (fun ω ↦ (T n ω : ℝ)) U P :=
    indep_of_indep_of_le hi.symm hX.comap_le hu.comap_le
  rw [map_restrict_prodMk_eq_prod_of_indep hm hY hU
    (indep_of_indep_of_le hi hu.comap_le le_rfl) hD,
    map_gap_sub_elapsed_restrict hT hindep hlaw hB t, Measure.prod_smul_left,
    hi'.map_prod_eq_prod_map_map hlaw.aemeasurable hU.aemeasurable, hlaw.map_eq]

/-- Given the first `n` completed increments and count `n` at `t`, restarting gives the
law of the sequence beginning at `n`. Assuming almost sure nonexplosion, only the
straddling gap must be exponential. -/
theorem map_renewalRestart_restrict_prefix_count_of_expMeasure
    (hT : ∀ k, Measurable (T k)) (hindep : iIndepFun T P)
    (hlaw : HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure r) P)
    (hne : ∀ᵐ ω ∂P, Tendsto (fun k ↦ arrival T k ω) atTop atTop)
    (hB : MeasurableSet B) (t : ℝ≥0) :
    (P.restrict {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ renewalCountNat T t ω = n}).map
        (fun ω k ↦ renewalRestart T t k ω) =
      P {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ renewalCountNat T t ω = n} •
        P.map (fun ω k ↦ T (n + k) ω) := by
  let D := {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ arrival T n ω ≤ t ∧ t < arrival T (n + 1) ω}
  let H := {ω | (fun i : Fin n ↦ T i ω) ∈ B ∧ renewalCountNat T t ω = n}
  have he : H =ᵐ[P] D := by
    filter_upwards [hne] with ω hω
    simp [H, D, renewalCountNat_eq_iff hω]
  have hH : MeasurableSet H := ((Measurable.of_eval fun i : Fin n ↦ hT i) hB).inter
    ((measurable_renewalCountNat hT t) (measurableSet_singleton n))
  let join := processCons (fun p : ℝ × (ℕ → ℝ≥0) ↦ p.1.toNNReal) Prod.snd
  have hj : Measurable join := measurable_processCons (by fun_prop)
    (fun k ↦ (measurable_pi_apply k).comp measurable_snd)
  let U := fun ω k ↦ T (n + k + 1) ω
  let Y := fun ω ↦ (T n ω : ℝ) - (t - (arrival T n ω : ℝ))
  have hU : Measurable U := Measurable.of_eval fun _ ↦ hT _
  have hY : Measurable Y := (hT n).coe_nnreal_real.sub
    (measurable_const (a := (t : ℝ)) |>.sub (measurable_arrival hT n).coe_nnreal_real)
  have hjY : (fun ω k ↦ renewalRestart T t k ω) =ᵐ[P.restrict H]
      join ∘ (fun ω ↦ (Y ω, U ω)) := by
    filter_upwards [ae_restrict_mem hH] with ω hω
    have hn : renewalCountNat T t ω = n := hω.2
    funext k
    cases k with
    | zero =>
      simp only [renewalRestart_zero, renewalExcess_def, hn, arrival_succ, Function.comp_apply,
        join, processCons_zero, Y, sub_sub_eq_add_sub, ← NNReal.coe_add,
        NNReal.sub_def, add_comm (T n ω)]
    | succ k => simp [join, U, hn]
  have hjX : join ∘ (fun ω ↦ ((T n ω : ℝ), U ω)) = (fun ω k ↦ T (n + k) ω) := by
    funext ω k
    cases k <;> simp [join, U, Nat.add_assoc]
  have h := congrArg (fun μ ↦ Measure.map join μ)
    (map_gap_sub_elapsed_tail_restrict hT hindep hlaw hB t)
  rw [Measure.map_map hj (hY.prodMk hU), Measure.map_smul _ hj.aemeasurable,
    Measure.map_map hj ((hT n).coe_nnreal_real.prodMk hU), hjX] at h
  rw [Measure.map_congr hjY, Measure.restrict_congr_set he, measure_congr he]
  exact h

end TauCeti.Probability
