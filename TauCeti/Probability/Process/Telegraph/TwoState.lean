/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Restart.CountSlice
public import TauCeti.Probability.Renewal.Exponential.Basic
public import TauCeti.Analysis.Matrix.Exponential.TwoStateGenerator
import TauCeti.Probability.Renewal.History
import TauCeti.MeasureTheory.Measure.Restrict
import Mathlib.Probability.IdentDistribIndep
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecificLimits.Multiplicative

/-!
# The two-state process with alternating exponential holding times

Starting from state zero, flip the state at every arrival. For independent exponential
gaps whose rates depend on parity, the state at the observation time determines the law
of all subsequent waiting times, even given the entire count history.
`measureReal_inter_twoStateProcess_eq_mul` gives the Markov property with transition
matrix `exp (t • Q)`, where `Q` is the two-state generator. Iterating it gives
`measureReal_twoStateProcess_eq`, the joint law at any finite list of ordered times.

To identify the matrix, let `p(t)` and `q(t)` be the probabilities of changing state
over time `t` starting from zero and one respectively. The Markov property makes
`1 - p(t) - q(t)` multiplicative under addition of times. Its slope at zero determines
it by `TauCeti.eq_exp_mul_of_add_eq_mul_of_tendsto_div`. Commuting two time steps
also gives `p(t) q(s) = q(t) p(s)`, so the two initial slopes determine the separate
probabilities. The formulas agree with `TauCeti.exp_smul_twoStateGenerator_apply`.

## References

* Rick Durrett, *Essentials of Stochastic Processes*, version 3.9 (May 2021), §4.1,
  pp. 127–128, (4.3), the construction by holding times, and §4.2, Example 4.8, p. 132.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Fin.NatCast

namespace TauCeti.Probability

variable {Ω : Type*} {T : ℕ → Ω → ℝ≥0}

/-- The state, starting at zero and switching at each arrival up to and including time
`t`. Negative times are read at zero. On explosive paths the count convention gives zero. -/
def twoStateProcess (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) : Fin 2 :=
  (renewalCountNat T t.toNNReal ω : Fin 2)

/-- The state is the renewal count reduced modulo two. -/
theorem twoStateProcess_def (T : ℕ → Ω → ℝ≥0) (t : ℝ) (ω : Ω) :
    twoStateProcess T t ω = (renewalCountNat T t.toNNReal ω : Fin 2) := (rfl)

/-- Changing the sample space commutes with taking the state. -/
@[simp]
theorem twoStateProcess_comp {Ω' : Type*} (f : Ω' → Ω) (t : ℝ) (ω : Ω') :
    twoStateProcess (fun n ω ↦ T n (f ω)) t ω = twoStateProcess T t (f ω) := by
  simp [twoStateProcess_def]

/-- The state after a further wait is the current state plus the parity of the new arrivals. -/
theorem twoStateProcess_add (t u : ℝ≥0) (ω : Ω) :
    twoStateProcess T (t + u : ℝ≥0) ω =
      twoStateProcess T t ω + twoStateProcess (renewalRestart T t) u ω := by
  by_cases hω : Tendsto (fun n ↦ arrival T n ω) atTop atTop
  · have hle := monotone_renewalCountNat T ω (le_self_add : t ≤ t + u)
    simp only [twoStateProcess_def, Real.toNNReal_coe, renewalCountNat_renewalRestart hω,
      ← Nat.cast_add, Nat.add_sub_of_le hle]
  -- On an explosive path the restart only shortens the first gap.
  have hle (k : ℕ) : renewalRestart T t k ω ≤ T k ω := by
    cases k <;> simp [renewalExcess_def, renewalCountNat_eq_zero_of_not_tendsto T hω, arrival_succ]
  have hr : ¬ Tendsto (fun n ↦ arrival (renewalRestart T t) n ω) atTop atTop :=
    fun h ↦ hω (tendsto_atTop_mono (fun _ ↦ arrival_mono _ (fun k _ ↦ hle k)) h)
  simp [twoStateProcess_def, renewalCountNat_eq_zero_of_not_tendsto T hω,
    renewalCountNat_eq_zero_of_not_tendsto _ hr]

/-- At any earlier time the state is measurable for the count history through `t`.
This gives history events to use with the Markov property. -/
theorem measurable_twoStateProcess_history {s t : ℝ} (hst : s ≤ t) :
    Measurable[MeasurableSpace.comap
      (fun ω (u : Iic t.toNNReal) ↦ renewalCountNat T u ω) inferInstance]
      (twoStateProcess T s) := by
  let u : Iic t.toNNReal := ⟨_, Real.toNNReal_mono hst⟩
  have h := comap_measurable (m := inferInstance)
    (fun ω (u : Iic t.toNNReal) ↦ renewalCountNat T u ω)
  rw [funext (twoStateProcess_def T s)]
  exact (measurable_of_countable (fun n : ℕ ↦ (n : Fin 2))).comp
    ((measurable_pi_apply u).comp h)

variable [MeasurableSpace Ω] {P : Measure Ω} {ρ : Fin 2 → ℝ≥0}

/-- Measurable holding times give measurable state observations. -/
@[fun_prop]
theorem measurable_twoStateProcess (hT : ∀ n, Measurable (T n)) (t : ℝ) :
    Measurable (twoStateProcess T t) := by
  simp only [funext (twoStateProcess_def T t)]
  exact (measurable_of_countable (fun n : ℕ ↦ (n : Fin 2))).comp
    (measurable_renewalCountNat hT _)

-- First factor the restricted law for pointwise measurable gaps on each count slice.
private theorem map_renewalRestart_restrict_twoStateProcess_of_measurable
    (hT : ∀ n, Measurable (T n)) (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P)
    (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Iic t) ↦ renewalCountNat T s ω) inferInstance] A)
    (i : Fin 2) {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {U : ℕ → Ω' → ℝ≥0}
    (hindU : iIndepFun U Q)
    (hlawU : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (ρ (i + (n : Fin 2)))) Q) :
    (P.restrict (A ∩ {ω | twoStateProcess T t ω = i})).map (fun ω n ↦ renewalRestart T t n ω) =
      P (A ∩ {ω | twoStateProcess T t ω = i}) • Q.map (fun ω n ↦ U n ω) := by
  have hR := Measurable.of_eval (measurable_renewalRestart hT t)
  have hne := hindep.ae_tendsto_arrival_atTop_of_alternating_expMeasure hlaw
  let E := {ω | twoStateProcess T t ω = i}
  have hE : MeasurableSet E := (measurable_twoStateProcess hT t) (measurableSet_singleton i)
  rw [map_restrict_eq_smul_iff hR]
  intro C hC
  have hfactor := measure_inter_eq_mul_of_renewal_prefix_slices (P := P.restrict E)
    hT t (hR hC) (Q.map (fun ω n ↦ U n ω) C)
  have hs (n : ℕ) (B : Set (Fin n → ℝ≥0)) (hB : MeasurableSet B) :
      let D := {ω | renewalCountNat T t ω = n ∧ (fun j : Fin n ↦ T j ω) ∈ B}
      P.restrict E (D ∩ (fun ω k ↦ renewalRestart T t k ω) ⁻¹' C) =
        P.restrict E D * Q.map (fun ω k ↦ U k ω) C := by
    intro D
    rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE, inter_right_comm]
    have hstate (ω : Ω) (hω : ω ∈ D) : twoStateProcess T t ω = (n : Fin 2) := by
      simp only [twoStateProcess_def, Real.toNNReal_coe, hω.1]
    by_cases hi : (n : Fin 2) = i
    · have hshift : P.map (fun ω k ↦ T (n + k) ω) = Q.map (fun ω k ↦ U k ω) := by
        refine (IdentDistrib.pi (X := fun k ↦ T (n + k)) (Y := U) ?_
          (hindep.precomp (add_right_injective n)) hindU).map_eq
        intro k
        have h := hlaw (n + k)
        rw [Nat.cast_add, hi] at h
        exact h.identDistrib_nnreal (hlawU k)
      rw [inter_eq_self_of_subset_left (show D ⊆ E from fun ω hω ↦ (hstate ω hω).trans hi),
        ← hshift]
      simpa only [D, inter_comm, and_comm] using
        measure_preimage_inter_eq_of_map_restrict_eq_smul hR hC
          (map_renewalRestart_restrict_prefix_count_of_expMeasure hT hindep (hlaw n) hne hB t)
    · have hd : Disjoint D E := disjoint_left.mpr fun ω hω hw ↦ hi ((hstate ω hω).symm.trans hw)
      simp [hd.inter_eq]
  simpa only [Measure.restrict_apply' hE, inter_assoc, inter_comm, inter_left_comm] using
    hfactor hs hA

/-- **Restart law given the state.** For any event `A` in the count history through `t`,
on `A` and state `i` the sequence of future waits has the law of independent gaps `U`
starting with the rate of state `i`, scaled by the probability of the observed event. -/
theorem _root_.ProbabilityTheory.iIndepFun.map_renewalRestart_restrict_twoStateProcess
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P)
    (t : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Iic t) ↦ renewalCountNat T s ω) inferInstance] A)
    (i : Fin 2) {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {U : ℕ → Ω' → ℝ≥0}
    (hindU : iIndepFun U Q)
    (hlawU : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (ρ (i + (n : Fin 2)))) Q) :
    (P.restrict (A ∩ {ω | twoStateProcess T t ω = i})).map (fun ω n ↦ renewalRestart T t n ω) =
      P (A ∩ {ω | twoStateProcess T t ω = i}) • Q.map (fun ω n ↦ U n ω) := by
  -- Replace the gaps simultaneously and pull the same history event back along both counts.
  have hm (k : ℕ) := aemeasurable_coe_nnreal_real_iff.mp (hlaw k).aemeasurable
  let V := fun k ↦ (hm k).mk (T k)
  have he (k : ℕ) : T k =ᵐ[P] V k := (hm k).ae_eq_mk
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  let H := fun W : ℕ → Ω → ℝ≥0 ↦
    (fun ω (s : Iic t) ↦ renewalCountNat W s ω) ⁻¹' B ∩ {ω | twoStateProcess W t ω = i}
  have hH : H T =ᵐ[P] H V := by
    filter_upwards [renewalCountNat_congr_ae he] with ω hω
    simp only [H, mem_inter_iff, mem_preimage, mem_ofPred_eq, twoStateProcess_def, hω]
  have hR : (fun ω k ↦ renewalRestart T t k ω) =ᵐ[P] fun ω k ↦ renewalRestart V t k ω := by
    filter_upwards [ae_all_iff.mpr he, renewalCountNat_congr_ae he, renewalExcess_congr_ae he]
      with ω hgap hcount hexcess
    funext k
    cases k <;> simp only [renewalRestart_zero, renewalRestart_succ, hcount, hexcess, hgap]
  rw [Measure.restrict_congr_set hH, measure_congr hH, Measure.map_congr (ae_restrict_of_ae hR)]
  exact map_renewalRestart_restrict_twoStateProcess_of_measurable (fun k ↦ (hm k).measurable_mk)
    (hindep.congr he) (fun k ↦ (hlaw k).congr ((he k).symm.fun_comp (fun x ↦ (x : ℝ))))
    t (MeasurableSpace.measurableSet_comap.mpr ⟨B, hB, rfl⟩) i hindU hlawU

omit [MeasurableSpace Ω] in
private theorem preimage_twoStateProcess (W : ℕ → Ω → ℝ≥0) (i j : Fin 2) (u : ℝ≥0) :
    (fun ω n ↦ W n ω) ⁻¹' {w : ℕ → ℝ≥0 | i + twoStateProcess (fun n w ↦ w n) u w = j} =
      {ω | i + twoStateProcess W u ω = j} := by
  ext ω
  simp only [mem_preimage, mem_ofPred_eq]
  rw [← twoStateProcess_comp (T := fun n (w : ℕ → ℝ≥0) ↦ w n) (fun ω n ↦ W n ω)]

/-- **Markov step.** On any count-history event and state `i`, the probability of a
subsequent observation factors using a fresh sequence `U` starting at rate `ρ i`. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_inter_twoStateProcess_add
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P)
    (t u : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Iic t) ↦ renewalCountNat T s ω) inferInstance] A)
    (i j : Fin 2) {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {U : ℕ → Ω' → ℝ≥0}
    (hindU : iIndepFun U Q)
    (hlawU : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (ρ (i + (n : Fin 2)))) Q) :
    P.real ((A ∩ {ω | twoStateProcess T t ω = i}) ∩ {ω | twoStateProcess T (t + u : ℝ≥0) ω = j}) =
      P.real (A ∩ {ω | twoStateProcess T t ω = i}) *
        Q.real {ω | i + twoStateProcess U u ω = j} := by
  let C := {w : ℕ → ℝ≥0 | i + twoStateProcess (fun n w ↦ w n) u w = j}
  have hC : MeasurableSet C :=
    ((measurable_twoStateProcess (fun n ↦ measurable_pi_apply n) u).const_add i)
      (measurableSet_singleton j)
  have hT : AEMeasurable (fun ω n ↦ T n ω) P := .of_eval fun n ↦
    aemeasurable_coe_nnreal_real_iff.mp (hlaw n).aemeasurable
  have hR : AEMeasurable (fun ω n ↦ renewalRestart T t n ω) P := by
    have hm := Measurable.of_eval (measurable_renewalRestart (fun n ↦ measurable_pi_apply n) t)
    refine (hm.comp_aemeasurable hT).congr (Eventually.of_forall fun ω ↦ funext fun n ↦ ?_)
    exact (renewalRestart_comp (fun k (w : ℕ → ℝ≥0) ↦ w k) (fun x k ↦ T k x) t n ω).symm
  have h := congrArg (fun μ : Measure (ℕ → ℝ≥0) ↦ μ C)
    (hindep.map_renewalRestart_restrict_twoStateProcess hlaw t hA i hindU hlawU)
  rw [Measure.map_apply_of_aemeasurable hR.restrict hC,
    Measure.restrict_apply₀ (hR.restrict.nullMeasurableSet_preimage hC), smul_apply,
    smul_eq_mul] at h
  have hU : AEMeasurable (fun ω n ↦ U n ω) Q := .of_eval fun n ↦
    aemeasurable_coe_nnreal_real_iff.mp (hlawU n).aemeasurable
  rw [Measure.map_apply_of_aemeasurable hU hC, preimage_twoStateProcess U i j u] at h
  have he : (A ∩ {ω | twoStateProcess T t ω = i}) ∩ {ω | twoStateProcess T (t + u : ℝ≥0) ω = j}
      = (fun ω n ↦ renewalRestart T t n ω) ⁻¹' C ∩ (A ∩ {ω | twoStateProcess T t ω = i}) := by
    rw [preimage_twoStateProcess (renewalRestart T t) i j u]
    ext ω
    by_cases hi : twoStateProcess T t ω = i <;>
      simp [twoStateProcess_add, hi, and_comm, -NNReal.coe_add]
  simp only [measureReal_def, he, h, ENNReal.toReal_mul]

/-! ## Short-time transition probabilities -/

/-- An odd count requires the first wait to end by `t`. If it does and the second
wait lasts longer than `t`, the count is exactly one. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_twoStateProcess_one_mem_Icc
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P) (t : ℝ≥0) :
    P.real {ω | twoStateProcess T t ω = 1} ∈
      Icc ((1 - Real.exp (-(ρ 0 * t : ℝ))) * Real.exp (-(ρ 1 * t : ℝ)))
        (1 - Real.exp (-(ρ 0 * t : ℝ))) := by
  have := hindep.isProbabilityMeasure
  have h₀ : P.real (T 0 ⁻¹' Iic t) = 1 - Real.exp (-(ρ 0 * t : ℝ)) := by
    have := isProbabilityMeasure_expMeasure (pos_of_hasLaw_expMeasure (hlaw 0))
    have h := (hlaw 0).measureReal_le_eq_cdf (t : ℝ)
    rw [cdf_expMeasure_eq (pos_of_hasLaw_expMeasure (hlaw 0)), ite_eq_left t.coe_nonneg] at h
    simpa [Iic] using h
  have h₁ : P.real (T 1 ⁻¹' Ioi t) = Real.exp (-(ρ 1 * t : ℝ)) := by
    have h := (hlaw 1).measureReal_eq (p := fun x ↦ (t : ℝ) < x) measurableSet_Ioi
    simpa [Ioi] using
      h.trans ((measureReal_Ioi_expMeasure (pos_of_hasLaw_expMeasure (hlaw 1)) t).trans
        (ite_eq_left t.coe_nonneg))
  rw [← h₀, ← h₁]
  constructor
  · simp only [measureReal_def, ← ENNReal.toReal_mul,
      ← (hindep.indepFun (show (0 : ℕ) ≠ 1 by decide)).measure_inter_preimage_eq_mul
        (Iic t) (Ioi t) measurableSet_Iic measurableSet_Ioi]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hindep.ae_tendsto_arrival_atTop_of_alternating_expMeasure hlaw] with ω hω
    rintro ⟨hfirst, hsecond⟩
    have hcount : renewalCountNat T t ω = 1 := by
      apply (renewalCountNat_eq_iff hω).mpr
      simp only [arrival_succ, arrival_zero, zero_add]
      exact ⟨hfirst, lt_of_lt_of_le hsecond le_add_self⟩
    simp [twoStateProcess_def, hcount]
  · refine measureReal_mono ?_
    intro ω hω
    by_contra h
    have ht : t < T 0 ω := lt_of_not_ge h
    simp [twoStateProcess_def, renewalCountNat_eq_zero_of_lt ht] at hω

/-- The probability of an odd number of switches divided by elapsed time tends to the
initial rate as time decreases to zero. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_measureReal_twoStateProcess_one_div
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P) :
    Tendsto (fun t : ℝ≥0 ↦ P.real {ω | twoStateProcess T t ω = 1} / (t : ℝ))
      (𝓝[>] 0) (𝓝 (ρ 0 : ℝ)) := by
  have hc : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    rw [Tendsto, NNReal.map_coe_nhdsGT, NNReal.coe_zero]
    exact nhdsGT_le_nhdsNE 0
  have hlim : Tendsto (fun t : ℝ≥0 ↦ (1 - Real.exp (-(ρ 0 * t : ℝ))) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (ρ 0 : ℝ)) := by
    simpa only [Function.comp_def, neg_mul, ← neg_div, neg_sub, neg_neg] using
      ((Real.tendsto_exp_mul_sub_one_div (-(ρ 0 : ℝ))).comp hc).neg
  have he : Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(ρ 1 * t : ℝ))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((hc.mono_right nhdsWithin_le_nhds).const_mul (ρ 1 : ℝ)).neg.rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [mul_one] using hlim.mul he) hlim ?_ ?_
  · intro t
    dsimp only
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hindep.measureReal_twoStateProcess_one_mem_Icc hlaw t).1
      t.coe_nonneg
  · exact fun t ↦ div_le_div_of_nonneg_right
      (hindep.measureReal_twoStateProcess_one_mem_Icc hlaw t).2 t.coe_nonneg

/-! ## Identification of the transition probabilities -/

private theorem nullMeasurableSet_twoStateProcess_one
    (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ) :
    NullMeasurableSet {ω | twoStateProcess T t ω = 1} P := by
  have hm := (measurable_of_countable (fun n : ℕ ↦ (n : Fin 2))).comp_aemeasurable
    (aemeasurable_renewalCountNat hT t.toNNReal)
  exact hm.nullMeasurableSet_preimage (measurableSet_singleton 1)

private theorem measureReal_twoStateProcess_zero_eq_sub [IsProbabilityMeasure P]
    (hT : ∀ n, AEMeasurable (T n) P) (t : ℝ) :
    P.real {ω | twoStateProcess T t ω = 0} = 1 - P.real {ω | twoStateProcess T t ω = 1} := by
  have he : {ω | twoStateProcess T t ω = 0} = {ω | twoStateProcess T t ω = 1}ᶜ := by
    ext ω
    simp only [mem_compl_iff, mem_ofPred_eq]
    exact (by decide : ∀ i : Fin 2, i = 0 ↔ i ≠ 1) _
  rw [he, probReal_compl_eq_one_sub₀ (nullMeasurableSet_twoStateProcess_one hT t)]

-- Split at the intermediate state. The process U starts with the other rate.
private theorem measureReal_twoStateProcess_one_add
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P)
    {U : ℕ → Ω → ℝ≥0} (hindU : iIndepFun U P)
    (hlawU : ∀ n, HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (ρ (1 + (n : Fin 2)))) P)
    (t u : ℝ≥0) :
    let p := fun s : ℝ≥0 ↦ P.real {ω | twoStateProcess T s ω = 1}
    let q := fun s : ℝ≥0 ↦ P.real {ω | twoStateProcess U s ω = 1}
    p (t + u) = (1 - p t) * p u + p t * (1 - q u) := by
  have := hindep.isProbabilityMeasure
  have hT (n : ℕ) := aemeasurable_coe_nnreal_real_iff.mp (hlaw n).aemeasurable
  have hU (n : ℕ) := aemeasurable_coe_nnreal_real_iff.mp (hlawU n).aemeasurable
  have h₀ := hindep.measureReal_inter_twoStateProcess_add hlaw t u MeasurableSet.univ 0 1
    hindep (fun n ↦ by simpa using hlaw n)
  have h₁ := hindep.measureReal_inter_twoStateProcess_add hlaw t u MeasurableSet.univ 1 1
    hindU hlawU
  have hflip : ∀ i : Fin 2, 1 + i = 1 ↔ i = 0 := by decide
  simp only [univ_inter, zero_add, hflip, measureReal_twoStateProcess_zero_eq_sub hT,
    measureReal_twoStateProcess_zero_eq_sub hU] at h₀ h₁
  let F := {ω | twoStateProcess T (t + u : ℝ≥0) ω = 1}
  have he : F \ {ω | twoStateProcess T t ω = 1} = {ω | twoStateProcess T t ω = 0} ∩ F := by
    ext ω
    simp only [Set.mem_sdiff, mem_inter_iff, mem_ofPred_eq, and_comm,
      (by decide : ∀ i : Fin 2, i ≠ 1 ↔ i = 0)]
  have hs := measureReal_inter_add_sdiff₀ (s := F) (nullMeasurableSet_twoStateProcess_one hT t)
  rw [he, inter_comm F, add_comm] at hs
  exact hs.symm.trans (congrArg₂ (· + ·) h₀ h₁)

-- The two composition laws and initial slopes determine the off-diagonal entries.
private theorem twoState_transition_of_tendsto_div {p q : ℝ≥0 → ℝ} {a b : ℝ}
    (hp₀ : p 0 = 0) (hq₀ : q 0 = 0)
    (hp : ∀ s u, p (s + u) = (1 - p s) * p u + p s * (1 - q u))
    (hq : ∀ s u, q (s + u) = (1 - q s) * q u + q s * (1 - p u))
    (dp : Tendsto (fun s ↦ p s / (s : ℝ)) (𝓝[>] 0) (𝓝 a))
    (dq : Tendsto (fun s ↦ q s / (s : ℝ)) (𝓝[>] 0) (𝓝 b))
    (hab : a + b ≠ 0) (t : ℝ≥0) :
    p t = a / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  -- The determinant of the transition matrix is multiplicative.
  have hd := eq_exp_mul_of_add_eq_mul_of_tendsto_div
    (f := fun s ↦ 1 - (p s + q s)) (a := -(a + b)) (by simp [hp₀, hq₀])
    (by intro s u; rw [hp, hq]; ring)
    (by simpa only [sub_sub_cancel_left, neg_div, add_div] using (dp.add dq).neg) t
  -- Commuting two time steps gives detailed balance by taking the short-time limit.
  have hbal : p t * b = q t * a := by
    have he (s : ℝ≥0) : p t * q s = q t * p s := by
      have h := hp t s
      rw [add_comm t s, hp] at h
      linarith
    have hlim := dq.const_mul (p t)
    apply tendsto_nhds_unique _ (dp.const_mul (q t))
    simpa only [← mul_div_assoc, he] using hlim
  rw [neg_mul] at hd
  rw [← hd]
  field_simp
  linarith

/-- The probability of state one at time `t`. Both rates are positive as a consequence
of the law and independence assumptions. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_twoStateProcess_one
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P) (t : ℝ≥0) :
    P.real {ω | twoStateProcess T t ω = 1} =
      (ρ 0 : ℝ) / (ρ 0 + ρ 1 : ℝ) * (1 - Real.exp (-((ρ 0 + ρ 1 : ℝ) * t))) := by
  have := hindep.isProbabilityMeasure
  let U := fun n ↦ T (1 + n)
  have hindU : iIndepFun U P := hindep.precomp (add_right_injective 1)
  let σ := fun i : Fin 2 ↦ ρ (1 + i)
  have hlawU (n : ℕ) : HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (σ n)) P := by
    simpa [U, σ] using hlaw (1 + n)
  have hflip : ∀ i : Fin 2, 1 + (1 + i) = i := by decide
  let p := fun s : ℝ≥0 ↦ P.real {ω | twoStateProcess T s ω = 1}
  let q := fun s : ℝ≥0 ↦ P.real {ω | twoStateProcess U s ω = 1}
  have hp (s u : ℝ≥0) : p (s + u) = (1 - p s) * p u + p s * (1 - q u) :=
    measureReal_twoStateProcess_one_add hindep hlaw hindU hlawU s u
  have hq (s u : ℝ≥0) : q (s + u) = (1 - q s) * q u + q s * (1 - p u) :=
    measureReal_twoStateProcess_one_add hindU hlawU hindep
      (fun n ↦ by simpa only [σ, hflip] using hlaw n) s u
  have dp : Tendsto (fun s ↦ p s / (s : ℝ)) (𝓝[>] 0) (𝓝 (ρ 0 : ℝ)) :=
    hindep.tendsto_measureReal_twoStateProcess_one_div hlaw
  have dq : Tendsto (fun s ↦ q s / (s : ℝ)) (𝓝[>] 0) (𝓝 (ρ 1 : ℝ)) := by
    simpa only [σ, add_zero, q] using hindU.tendsto_measureReal_twoStateProcess_one_div hlawU
  have ha : 0 < (ρ 0 : ℝ) := by simpa using pos_of_hasLaw_expMeasure (hlaw 0)
  refine twoState_transition_of_tendsto_div ?_ ?_ hp hq dp dq (by positivity) t
  · simpa [p] using hindep.measureReal_twoStateProcess_one_mem_Icc hlaw 0
  · simpa [q] using hindU.measureReal_twoStateProcess_one_mem_Icc hlawU 0

/-- The one-time probabilities starting at either state are the entries of the
matrix exponential, with the rate of the starting state used for the first gap. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_add_twoStateProcess_eq_exp
    (hindep : iIndepFun T P) (i j : Fin 2)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ (i + (n : Fin 2)))) P)
    (t : ℝ≥0) :
    P.real {ω | i + twoStateProcess T t ω = j} =
      NormedSpace.exp ((t : ℝ) • twoStateGenerator (ρ 0) (ρ 1)) i j := by
  have := hindep.isProbabilityMeasure
  have hT (n : ℕ) := aemeasurable_coe_nnreal_real_iff.mp (hlaw n).aemeasurable
  have hp := hindep.measureReal_twoStateProcess_one (ρ := fun k ↦ ρ (i + k)) hlaw t
  have hpos : (ρ 0 : ℝ) + ρ 1 ≠ 0 := by
    have h : 0 < (ρ i : ℝ) := by simpa using pos_of_hasLaw_expMeasure (hlaw 0)
    fin_cases i <;> simp at h <;> positivity
  have hflip : ∀ k : Fin 2, 1 + k = 0 ↔ k = 1 := by decide
  have hstay : ∀ k : Fin 2, 1 + k = 1 ↔ k = 0 := by decide
  rw [exp_smul_twoStateGenerator_apply hpos]
  fin_cases i <;> fin_cases j <;>
    simp [hflip, hstay, measureReal_twoStateProcess_zero_eq_sub hT, hp,
      show (1 : Fin 2) + 1 = 0 by decide] <;> ring_nf

/-- **Markov property with explicit transitions.** For a count-history event `A`
through time `t`, adjoining observations at `t` and `u ≥ t` multiplies the probability
of `A` and the first observation by the corresponding transition matrix entry. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_inter_twoStateProcess_eq_mul
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (ρ n)) P)
    {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (s : Iic t.toNNReal) ↦ renewalCountNat T s ω) inferInstance] A) (i j : Fin 2) :
    P.real ((A ∩ {ω | twoStateProcess T t ω = i}) ∩ {ω | twoStateProcess T u ω = j}) =
      P.real (A ∩ {ω | twoStateProcess T t ω = i}) *
        NormedSpace.exp ((u - t) • twoStateGenerator (ρ 0) (ρ 1)) i j := by
  let U := fun n ↦ T (i.val + n)
  have hindU : iIndepFun U P := hindep.precomp (add_right_injective i.val)
  have hlawU (n : ℕ) : HasLaw (fun ω ↦ (U n ω : ℝ)) (expMeasure (ρ (i + (n : Fin 2)))) P := by
    simpa only [Nat.cast_add, Fin.cast_val_eq_self, U] using hlaw (i.val + n)
  have h := hindep.measureReal_inter_twoStateProcess_add hlaw t.toNNReal (u - t).toNNReal
    hA i j hindU hlawU
  rw [hindU.measureReal_add_twoStateProcess_eq_exp i j hlawU, NNReal.coe_add,
    Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.mpr htu), add_sub_cancel] at h
  exact h

/-- **Finite-dimensional laws of the two-state process.** For independent holding times
of rate `a` at even indices and `b` at odd indices, the probability of prescribed states at
nondecreasing nonnegative times is the product of the transition entries, starting at zero.
An observation at time zero or a repeated observation time gives an identity matrix. -/
theorem _root_.ProbabilityTheory.iIndepFun.measureReal_twoStateProcess_eq {a b : ℝ≥0}
    (hindep : iIndepFun T P)
    (hlaw : ∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure (if Even n then (a : ℝ) else b)) P)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht₀ : 0 ≤ t 0) (ht : Monotone t) (i : Fin (n + 1) → Fin 2) :
    P.real {ω | ∀ k, twoStateProcess T (t k) ω = i k} =
      NormedSpace.exp (t 0 • twoStateGenerator a b) 0 (i 0) *
        ∏ k : Fin n, NormedSpace.exp ((t k.succ - t k.castSucc) • twoStateGenerator a b)
          (i k.castSucc) (i k.succ) := by
  let ρ := fun j : Fin 2 ↦ if j = 0 then a else b
  have hρ (k : ℕ) : HasLaw (fun ω ↦ (T k ω : ℝ)) (expMeasure (ρ k)) P := by
    simpa [ρ, Nat.even_iff, Nat.dvd_iff_mod_eq_zero, apply_ite] using hlaw k
  induction n with
  | zero =>
    have h := hindep.measureReal_add_twoStateProcess_eq_exp (ρ := ρ) 0 (i 0)
      (fun k ↦ by simpa using hρ k) (t 0).toNNReal
    simpa [ρ, Real.coe_toNNReal _ ht₀, Fin.forall_fin_one] using h
  | succ n ih =>
    let l := (Fin.last n).castSucc
    let A := {ω | ∀ k : Fin n, twoStateProcess T (t k.castSucc.castSucc) ω = i k.castSucc.castSucc}
    have hA : MeasurableSet[MeasurableSpace.comap
        (fun ω (s : Iic (t l).toNNReal) ↦ renewalCountNat T s ω) inferInstance] A := by
      simp only [A, Set.ofPred_forall]
      apply MeasurableSet.iInter
      intro k
      exact (measurable_twoStateProcess_history (T := T)
        (ht (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k.castSucc))))
        (measurableSet_singleton _)
    have hstep := hindep.measureReal_inter_twoStateProcess_eq_mul hρ
      (ht₀.trans (ht (Fin.zero_le l))) (ht (Fin.le_last l)) hA (i l) (i (Fin.last _))
    have hprev := ih (fun k ↦ t k.castSucc) ht₀
      (ht.comp (Fin.strictMono_castSucc.monotone)) (fun k ↦ i k.castSucc)
    have he : {ω | ∀ k : Fin (n + 1), twoStateProcess T (t k.castSucc) ω = i k.castSucc} =
        A ∩ {ω | twoStateProcess T (t l) ω = i l} := by
      ext ω
      exact Fin.forall_fin_succ'
    rw [← he, hprev] at hstep
    have hall : {ω | ∀ k, twoStateProcess T (t k) ω = i k} =
        {ω | ∀ k : Fin (n + 1), twoStateProcess T (t k.castSucc) ω = i k.castSucc} ∩
          {ω | twoStateProcess T (t (Fin.last _)) ω = i (Fin.last _)} := by
      ext ω
      exact Fin.forall_fin_succ'
    rw [hall, Fin.prod_univ_castSucc, ← mul_assoc]
    simpa only [ρ, ite_true, ite_false, one_ne_zero, l, Fin.castSucc_zero, Fin.succ_last,
      Fin.succ_castSucc] using hstep

end TauCeti.Probability
