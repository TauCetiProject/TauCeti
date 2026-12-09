/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Exponential.Memoryless
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Ruin.Overshoot

/-!
# Ruin probability for exponential claims

Let the increments of the walk be `Y i = Z i - W i`, where the pairs `(Z i, W i)` are independent
and identically distributed, the claim `Z 0` has the exponential law of rate `δ` and is
independent of the premium income `W 0 ≥ 0`, and let `R > 0` be the adjustment coefficient,
`mgf (Z 0 - W 0) P R = 1`. Then the ruin probability from every capital `u ≥ 0` is

  `ruinProb P (fun i ω ↦ Z i ω - W i ω) u = (1 - R / δ) exp (-(R u))`.

So Lundberg's bound `exp (-(R u))` has the exact exponent and is too large by the constant factor
`δ / (δ - R)`.

The walk can only cross a level `u ≥ 0` by a claim: if ruin happens at time `n + 1`, the claim
`Z n` exceeded the threshold `u - Sₙ + W n ≥ 0`, which is determined by the earlier pairs and by
`W n` and so is independent of `Z n`. By memorylessness above an independent threshold
(`TauCeti.Probability.setLIntegral_comp_sub_of_indep_expMeasure`), the overshoot is again
exponential of rate `δ` on each event `{τ = n + 1}`, so the mean of `exp (R ξ)` over the event of
ruin is `δ / (δ - R)` times the ruin probability. The overshoot identity
`TauCeti.Probability.setIntegral_exp_overshoot` then gives the formula. The hypothesis forces
`R < δ`, since `exp (R Z 0)` is not integrable for `R ≥ δ`.

## Main results

* `TauCeti.Probability.setLIntegral_comp_overshoot_of_hasLaw_expMeasure`: on the event of ruin
  from a capital `u ≥ 0`, the overshoot has the exponential law of rate `δ`.
* `TauCeti.Probability.ruinProb_eq_of_hasLaw_expMeasure`: the exact ruin probability for
  exponential claims and any nonnegative premium income independent of the claim.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Corollary 3, pp. 80–81: the formula for exponential claims and
  exponential waiting times in the Cramér–Lundberg model, by the memoryless overshoot.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Z W : ℕ → Ω → ℝ} {δ R u : ℝ}

/-- An adjustment coefficient of `Z - W`, for `Z` exponential of rate `δ` and independent of `W`,
lies below `δ`. -/
private theorem lt_of_mgf_sub_eq_one [IsProbabilityMeasure P] {Z W : Ω → ℝ}
    (hZ : Measurable Z) (hW : Measurable W) (hZW : IndepFun Z W P)
    (hlaw : HasLaw Z (expMeasure δ) P) (hmgf : mgf (fun ω ↦ Z ω - W ω) P R = 1) : R < δ := by
  have hδ := pos_of_hasLaw_expMeasure hlaw
  have hint : Integrable (fun ω ↦ exp (R * Z ω) * exp (-(R * W ω))) P := by
    refine (integrable_of_integral_eq_one hmgf).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [← exp_add]
    ring_nf
  have hZint : Integrable (fun ω ↦ exp (R * Z ω)) P := by
    refine (hZW.comp (measurable_exp.comp (measurable_const_mul R))
      (measurable_exp.comp (measurable_const_mul R).neg)).integrable_left_of_integrable_op
      (· * ·) 1 one_ne_zero (fun x y ↦ by simp) hint
      (by fun_prop) (by fun_prop) fun h ↦ ?_
    obtain ⟨ω, hω⟩ := h.exists
    exact (exp_pos _).ne' hω
  rw [← integrable_exp_mul_expMeasure_iff hδ, ← hlaw.map_eq,
    integrable_map_measure (by fun_prop) hZ.aemeasurable]
  exact hZint

/-- Before the claim `Z n` arrives, the information in the earlier pairs and in `W n` is
independent of `Z n`: the σ-algebra they generate is independent of `Z n` and makes them
measurable. -/
private theorem exists_indep_comap_claim (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (n : ℕ) :
    ∃ 𝒢 : MeasurableSpace Ω, 𝒢 ≤ mΩ ∧ Indep (MeasurableSpace.comap (Z n) inferInstance) 𝒢 P ∧
      (∀ i < n, Measurable[𝒢] fun ω ↦ (Z i ω, W i ω)) ∧ Measurable[𝒢] (W n) := by
  have := hind.isProbabilityMeasure
  have hpair (i : ℕ) : Measurable fun ω ↦ (Z i ω, W i ω) := (hZ i).prodMk (hW i)
  -- The coordinates of the `n`-th pair are independent, like those of the first pair.
  have hZWn : IndepFun (Z n) (W n) P := by
    have hZn : P.map (Z n) = P.map (Z 0) := ((hident n).comp (u := Prod.fst) measurable_fst).map_eq
    have hWn : P.map (W n) = P.map (W 0) := ((hident n).comp (u := Prod.snd) measurable_snd).map_eq
    rw [indepFun_iff_map_prod_eq_prod_map_map (hZ n).aemeasurable (hW n).aemeasurable,
      (hident n).map_eq, hZn, hWn]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hZ 0).aemeasurable (hW 0).aemeasurable).1 hZW
  have h𝒜le : ⨆ i ∈ Iio n, MeasurableSpace.comap (fun ω ↦ (Z i ω, W i ω)) inferInstance ≤ mΩ :=
    iSup₂_le fun i _ ↦ (hpair i).comap_le
  -- The pairs before time `n` are independent of the `n`-th pair.
  have h₂ := indep_iSup_of_disjoint (fun i ↦ (hpair i).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).1 hind) (S := Iio n) (T := {n})
    (disjoint_singleton_right.2 (lt_irrefl n))
  have hcomap : MeasurableSpace.comap (fun ω ↦ (Z n ω, W n ω)) inferInstance =
      MeasurableSpace.comap (Z n) inferInstance ⊔ MeasurableSpace.comap (W n) inferInstance :=
    MeasurableSpace.comap_prodMk (Z n) (W n)
  rw [iSup_singleton, hcomap, sup_comm] at h₂
  refine ⟨_, sup_le (hW n).comap_le h𝒜le, (Indep.sup_left ((IndepFun_iff_Indep _ _ _).1
    hZWn).symm h₂ (hW n).comap_le h𝒜le (hZ n).comap_le).symm, fun i hi ↦ ?_,
    (comap_measurable (W n)).mono le_sup_left le_rfl⟩
  exact (comap_measurable _).mono (le_sup_of_le_right (le_iSup₂ (f := fun i (_ : i ∈ Iio n) ↦
    MeasurableSpace.comap (fun ω ↦ (Z i ω, W i ω)) inferInstance) i hi)) le_rfl

/-- At the step from time `n` to time `n + 1`, ruin happens exactly when the claim `Z n` exceeds
`u - Sₙ + W n`, a threshold determined by the earlier pairs and by `W n`, and the overshoot is the
excess of `Z n` over it. By memorylessness this excess is exponential and independent of the
event. -/
private theorem setLIntegral_ruinTime_eq_add_one (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hlaw : HasLaw (Z 0) (expMeasure δ) P)
    (hW0 : 0 ≤ᵐ[P] W 0) (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)},
        g (∑ i ∈ Finset.range (n + 1), (Z i ω - W i ω) - u) ∂P =
      P {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)} *
        ∫⁻ x, g x ∂expMeasure δ := by
  have := hind.isProbabilityMeasure
  have hlawn : HasLaw (Z n) (expMeasure δ) P :=
    ⟨(hZ n).aemeasurable, ((hident n).comp (u := Prod.fst) measurable_fst).map_eq.trans hlaw.map_eq⟩
  have hXA : ∀ᵐ ω ∂P, ω ∈ {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, (Z i ω - W i ω) ≤ u} →
      0 ≤ u - ∑ i ∈ Finset.range n, (Z i ω - W i ω) + W n ω := by
    have hW0' : ∀ᵐ ω ∂P, W 0 ω ∈ Ici 0 := hW0
    filter_upwards [((hident n).comp (u := Prod.snd) measurable_snd).symm.ae_mem_snd
      measurableSet_Ici hW0'] with ω hω hωA
    have := hωA n le_rfl
    simp only [Function.comp_apply, mem_Ici] at hω
    linarith
  -- Ruin at time `n + 1` is the event that the walk stays below `u` up to time `n` and the claim
  -- `Z n` then exceeds the threshold.
  have hset : {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)} =
      {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, (Z i ω - W i ω) ≤ u} ∩
        {ω | u - ∑ i ∈ Finset.range n, (Z i ω - W i ω) + W n ω < Z n ω} := by
    ext ω
    simp only [mem_ofPred_eq, ruinTime_eq_add_one_iff, Finset.sum_range_succ, mem_inter_iff]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  have hξ (ω : Ω) : ∑ i ∈ Finset.range (n + 1), (Z i ω - W i ω) - u =
      Z n ω - (u - ∑ i ∈ Finset.range n, (Z i ω - W i ω) + W n ω) := by
    rw [Finset.sum_range_succ]
    ring
  -- The walk up to time `n` and the threshold are measurable for a σ-algebra independent of `Z n`.
  obtain ⟨𝒢, h𝒢le, hindep, hpair𝒢, hW𝒢⟩ := exists_indep_comap_claim hZ hW hind hident hZW n
  have hS (k : ℕ) (hk : k ≤ n) : Measurable[𝒢] fun ω ↦ ∑ i ∈ Finset.range k, (Z i ω - W i ω) :=
    Finset.measurable_sum _ fun i hi ↦
      (measurable_fst.sub measurable_snd).comp (hpair𝒢 i ((Finset.mem_range.1 hi).trans_le hk))
  have hX : Measurable[𝒢] fun ω ↦ u - ∑ i ∈ Finset.range n, (Z i ω - W i ω) + W n ω :=
    (measurable_const.sub (hS n le_rfl)).add hW𝒢
  have hA : MeasurableSet[𝒢] {ω | ∀ k ≤ n, ∑ i ∈ Finset.range k, (Z i ω - W i ω) ≤ u} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun hk ↦
      measurableSet_le (hS k hk) measurable_const
  simp_rw [hξ, hset]
  exact setLIntegral_comp_sub_of_indep_expMeasure h𝒢le hX (hZ n) hlawn hindep hA hXA hg

/-- **The overshoot of exponential claims is exponential.** Let the pairs `(Z i, W i)` be
measurable, independent and identically distributed, with the claim `Z 0` of exponential law of
rate `δ`, independent of the premium income `W 0 ≥ 0`. For a capital `u ≥ 0`, the overshoot
`ξ = S_τ - u` of the walk with increments `Z i - W i` at the time of ruin `τ` has, on the event of
ruin, the exponential law of rate `δ`: integrating `g (ξ)` over the event of ruin gives the ruin
probability times the integral of `g` against `expMeasure δ`. -/
theorem setLIntegral_comp_overshoot_of_hasLaw_expMeasure (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hlaw : HasLaw (Z 0) (expMeasure δ) P)
    (hW0 : 0 ≤ᵐ[P] W 0) (hu : 0 ≤ u) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω in {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω ≠ ⊤},
        g (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, (Z i ω - W i ω))
          (ruinTime (fun i ω ↦ Z i ω - W i ω) u) ω - u) ∂P =
      ruinProb P (fun i ω ↦ Z i ω - W i ω) u * ∫⁻ x, g x ∂expMeasure δ := by
  set τ := ruinTime (fun i ω ↦ Z i ω - W i ω) u
  set E : ℕ → Set Ω := fun n ↦ {ω | τ ω = ((n + 1 : ℕ) : WithTop ℕ)} with hE
  have hEm (n : ℕ) : MeasurableSet (E n) :=
    Filtration.le _ _ _ ((isStoppingTime_ruinTime _ (fun i ↦ (hZ i).sub (hW i)) u
      ).measurableSet_eq (n + 1))
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦
    disjoint_left.2 fun ω hi hj ↦ hij (by simpa using hi.symm.trans hj)
  -- From nonnegative capital, ruin can only happen at a time `n + 1`.
  have hU : {ω | τ ω ≠ ⊤} = ⋃ n, E n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, hE]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ by simp [hn]⟩
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
    rcases k with _ | n
    · exact absurd (ruinTime_eq_zero_iff.1 hk.symm) hu.not_gt
    · exact ⟨n, hk.symm⟩
  rw [hU, lintegral_iUnion hEm hdisj, ruinProb_eq_measure_ruinTime_ne_top, hU,
    measure_iUnion hdisj hEm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun (hEm n) fun ω (hω : τ ω = _) ↦ by
    rw [stoppedValue_of_eq (hω.trans (Nat.cast_withTop _))]]
  exact setLIntegral_ruinTime_eq_add_one hZ hW hind hident hZW hlaw hW0 n hg

/-- **Ruin probability for exponential claims.** Let the pairs `(Z i, W i)` be measurable,
independent and identically distributed, with the claim `Z 0` of exponential law of rate `δ`,
independent of the premium income `W 0 ≥ 0`, and let `R > 0` be an adjustment coefficient of
`Z 0 - W 0`. Then for every capital `u ≥ 0` the ruin probability of the walk with increments
`Z i - W i` is `(1 - R / δ) exp (-(R u))`. -/
theorem ruinProb_eq_of_hasLaw_expMeasure (hZ : ∀ i, Measurable (Z i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hlaw : HasLaw (Z 0) (expMeasure δ) P)
    (hW0 : 0 ≤ᵐ[P] W 0) (hR : 0 < R) (hmgf : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = 1) (hu : 0 ≤ u) :
    ruinProb P (fun i ω ↦ Z i ω - W i ω) u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
  have := hind.isProbabilityMeasure
  set Y : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - W i ω
  have hY (i : ℕ) : Measurable (Y i) := (hZ i).sub (hW i)
  have hindY : iIndepFun Y P := hind.comp (fun _ p ↦ p.1 - p.2) fun _ ↦ by fun_prop
  have hidentY (i : ℕ) : IdentDistrib (Y i) (Y 0) P P :=
    (hident i).comp (u := fun p : ℝ × ℝ ↦ p.1 - p.2) (by fun_prop)
  have hδ := pos_of_hasLaw_expMeasure hlaw
  have hRδ := lt_of_mgf_sub_eq_one (hZ 0) (hW 0) hZW hlaw hmgf
  -- `Z 0` has no atoms, so `Y 0` is not almost surely zero.
  have hne : ¬ Y 0 =ᵐ[P] 0 := fun h ↦ IsProbabilityMeasure.ne_zero P <| ae_eq_bot.1 <|
    Filter.eventually_false_iff_eq_bot.1 <| (h.and (hZW.ae_ne_of_hasLaw hlaw (hW 0).aemeasurable)
      ).mono fun ω ⟨h1, h2⟩ ↦ h2 (sub_eq_zero.1 h1)
  have hos := setIntegral_exp_overshoot hY hindY hidentY hne hR hmgf u
  have hC : ∫⁻ x, ENNReal.ofReal (exp (R * x)) ∂expMeasure δ = ENNReal.ofReal (δ / (δ - R)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_mul_expMeasure_iff hδ).2 hRδ) (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    exact congrArg ENNReal.ofReal (mgf_id_expMeasure hδ hRδ)
  -- Since the overshoot is exponential, the overshoot identity reads
  -- `exp (-(R u)) = ruinProb P Y u * δ / (δ - R)`.
  have hlin : ENNReal.ofReal (exp (-(R * u))) = ruinProb P Y u * ENNReal.ofReal (δ / (δ - R)) := by
    rw [← hos, ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (hos ▸ (exp_pos _).ne')) (ae_of_all _ fun _ ↦ (exp_pos _).le),
      ← hC]
    exact setLIntegral_comp_overshoot_of_hasLaw_expMeasure hZ hW hind hident hZW hlaw hW0 hu
      (measurable_exp.comp (measurable_const_mul R)).ennreal_ofReal
  have hδR : 0 < δ - R := sub_pos.2 hRδ
  calc ruinProb P Y u = ruinProb P Y u * ENNReal.ofReal (δ / (δ - R) * ((δ - R) / δ)) := by
        rw [div_mul_div_cancel₀ hδR.ne' |>.trans (div_self hδ.ne'), ENNReal.ofReal_one, mul_one]
    _ = ENNReal.ofReal (exp (-(R * u))) * ENNReal.ofReal ((δ - R) / δ) := by
        rw [ENNReal.ofReal_mul (by positivity), ← mul_assoc, hlin]
    _ = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le, mul_comm, one_sub_div hδ.ne']

end TauCeti.Probability
