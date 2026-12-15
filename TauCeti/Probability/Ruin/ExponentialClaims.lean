/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Independence
import TauCeti.Probability.Ruin.Overshoot
import TauCeti.Probability.Independence.Sup
import TauCeti.Probability.Process.StoppedValue

/-!
# Exact ruin probabilities for exponential claims

Let the increments of the walk be `Y i = Z i - W i`, where the pairs `(Z i, W i)` are
independent and identically distributed, the claim `Z 0` has the exponential law of rate `δ`,
the income `W 0` is nonnegative and independent of the claim, and `R > 0` is an adjustment
coefficient, `mgf (Y 0) P R = 1`. Then for every capital `u ≥ 0`

  `ruinProb P Y u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u)))`.

Write `Sₙ = ∑ i ∈ Finset.range n, Y i` for the walk and `ξ = S_τ - u` for its overshoot at the
time of ruin `τ`. If `τ = n + 1`, the walk was at most `u` at time `n`, so the claim `Z n`
exceeded the threshold `u - Sₙ + W n ≥ 0`, which is independent of `Z n`. By the memoryless
property, `ProbabilityTheory.HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun`, the overshoot
is again exponential of rate `δ`, so the mean of `exp (R ξ)` over the event of ruin is
`δ / (δ - R)` times its probability. The overshoot identity
`TauCeti.Probability.setIntegral_exp_overshoot` then gives the formula.

With exponential waiting times `T i` of rate `λ` and premium rate `c`, so that `W i = c * T i`,
the adjustment coefficient is `δ - λ / c` and the ruin probability is
`λ / (c δ) * exp (-((δ - λ / c) * u))`: the Cramér–Lundberg model with exponential claims.

## Main results

* `TauCeti.Probability.ruinProb_eq_of_hasLaw_expMeasure`: the exact ruin probability for
  exponential claims and any nonnegative income independent of the claim.
* `TauCeti.Probability.ruinProb_eq_of_exponential_claims_and_waiting_times`: the exact ruin
  probability for exponential claims and exponential waiting times.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, Corollary 3, pp. 80–81: the ruin probability of the Cramér–Lundberg
  model with exponential claims, by the memoryless overshoot.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {δ R u : ℝ} {Z W : ℕ → Ω → ℝ}

/-- The partial sums up to time `n` and the income `W n` are independent of the claim `Z n`. -/
private theorem indepFun_sums_prodMk (hZ : ∀ i, Measurable (Z i)) (hW : ∀ i, Measurable (W i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (n : ℕ) :
    IndepFun (fun ω ↦ ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω))
      (Z n) P := by
  have := hind.isProbabilityMeasure
  have hpair (i : ℕ) : Measurable fun ω ↦ (Z i ω, W i ω) := (hZ i).prodMk (hW i)
  let m : ℕ → MeasurableSpace Ω := fun i ↦
    MeasurableSpace.comap (fun ω ↦ (Z i ω, W i ω)) inferInstance
  -- The earlier pairs are independent of the pair at time `n`.
  have h₂ : Indep (⨆ i ∈ Iio n, m i) (MeasurableSpace.comap (W n) inferInstance ⊔
      MeasurableSpace.comap (Z n) inferInstance) P := by
    rw [sup_comm, ← MeasurableSpace.comap_prodMk]
    exact indep_of_indep_of_le_right (indep_iSup_of_disjoint (fun i ↦ (hpair i).comap_le)
      hind.iIndep (S := Iio n) (T := {n}) (by simp)) (le_iSup₂ (f := fun i (_ : i ∈ ({n} : Set ℕ))
        ↦ m i) n rfl)
  have h₁ : Indep (MeasurableSpace.comap (W n) inferInstance)
      (MeasurableSpace.comap (Z n) inferInstance) P :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_of_identDistrib_pair hZW (hident n).symm).symm
  have h := h₁.sup_left h₂ (hW n).comap_le (iSup₂_le fun i _ ↦ (hpair i).comap_le) (hZ n).comap_le
  -- The partial sums up to time `n` only involve the pairs before time `n`.
  let 𝓗 := MeasurableSpace.comap (W n) inferInstance ⊔ ⨆ i ∈ Iio n, m i
  have hpast (i : ℕ) (hi : i < n) : Measurable[𝓗] fun ω ↦ Z i ω - W i ω := by
    have hle : m i ≤ 𝓗 := le_sup_of_le_right (le_iSup₂ (f := fun k (_ : k ∈ Iio n) ↦ m k) i hi)
    exact ((measurable_fst.comp (comap_measurable _)).mono hle le_rfl).sub
      ((measurable_snd.comp (comap_measurable _)).mono hle le_rfl)
  have hV : Measurable[𝓗]
      fun ω ↦ ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω) :=
    (@Measurable.of_eval Ω (Fin (n + 1)) (fun _ ↦ ℝ) 𝓗 _ _ fun j ↦
      Finset.measurable_sum _ fun i hi ↦
      hpast i ((Finset.mem_range.1 hi).trans_le (Nat.lt_succ_iff.1 j.isLt))).prodMk
      ((comap_measurable (W n)).mono le_sup_left le_rfl)
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left h hV.comap_le

/-- On the event that ruin happens at time `n + 1`, the mean of `exp (R ξ)`, where `ξ` is the
overshoot, is `δ / (δ - R)` times the probability of the event. -/
private theorem setLIntegral_exp_overshoot_ruinTime_eq_succ (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hRδ : R < δ) (u : ℝ) (n : ℕ) :
    ∫⁻ ω in {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)},
      ENNReal.ofReal (exp (R * (stoppedValue (fun n ω ↦ ∑ i ∈ Finset.range n, (Z i ω - W i ω))
        (ruinTime (fun i ω ↦ Z i ω - W i ω) u) ω - u))) ∂P =
      ENNReal.ofReal (δ / (δ - R)) *
        P {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
  have := hind.isProbabilityMeasure
  have hδ := pos_of_hasLaw_expMeasure hZ0
  have hZn : HasLaw (Z n) (expMeasure δ) P :=
    ⟨(hZ n).aemeasurable, ((hident n).comp measurable_fst).map_eq.trans hZ0.map_eq⟩
  have hWn : ∀ᵐ ω ∂P, 0 ≤ W n ω := ((hident n).comp measurable_snd).symm.ae_snd
    (p := fun x ↦ 0 ≤ x) (measurableSet_le measurable_const measurable_id) hW0
  have hV : Measurable fun ω ↦
      ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω) :=
    (Measurable.of_eval fun j ↦ Finset.measurable_sum _ fun i _ ↦ (hZ i).sub (hW i)).prodMk
      (hW n)
  have hB : MeasurableSet {p : (Fin (n + 1) → ℝ) × ℝ | ∀ j, p.1 j ≤ u} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ measurableSet_le (by fun_prop) measurable_const
  have hset : {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)} =
      (fun ω ↦ ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω)) ⁻¹'
        {p | ∀ j, p.1 j ≤ u} ∩
        {ω | u - ∑ i ∈ Finset.range (Fin.last n), (Z i ω - W i ω) + W n ω < Z n ω} := by
    ext ω
    simp only [mem_ofPred_eq, ruinTime_eq_add_one_iff, mem_inter_iff, mem_preimage,
      Fin.forall_iff, Nat.lt_succ_iff, Fin.val_last, Finset.sum_range_succ]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  rw [setLIntegral_congr_fun (hset ▸ (hV hB).inter (measurableSet_lt (by fun_prop) (hZ n)))
    (g := fun ω ↦ ENNReal.ofReal (exp (R * (Z n ω -
      (u - ∑ i ∈ Finset.range (Fin.last n), (Z i ω - W i ω) + W n ω))))) fun ω hω ↦ ?_]
  · have key := HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun
      (θ := fun p ↦ u - p.1 (Fin.last n) + p.2) (g := fun x ↦ ENNReal.ofReal (exp (R * x)))
      hZn hV.aemeasurable (by fun_prop) hB (by fun_prop)
      (indepFun_sums_prodMk hZ hW hind hident hZW n) ?_
    · rw [hset, key, mul_comm, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_exp_mul_expMeasure_iff hδ).2 hRδ) (ae_of_all _ fun _ ↦ (exp_pos _).le)]
      have hmgf := mgf_id_expMeasure hδ hRδ
      simp only [mgf, id] at hmgf
      rw [hmgf]
    · filter_upwards [hWn] with ω hω hmem
      linarith [hmem (Fin.last n)]
  · rw [stoppedValue_of_eq hω, Nat.cast_id, Finset.sum_range_succ, Fin.val_last]
    congr 3
    ring

/-- The rate of an exponential claim exceeds every adjustment coefficient: `exp (R Z 0)` is
integrable, since `exp (-(R W 0))` is positive and independent of it. -/
private theorem lt_of_mgf_sub_eq_one [IsProbabilityMeasure P] (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hZW : IndepFun (Z 0) (W 0) P)
    (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hmgf : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = 1) : R < δ := by
  have hind : IndepFun (Z 0) (fun ω ↦ -W 0 ω) P := hZW.comp measurable_id measurable_neg
  have hsplit : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = mgf (Z 0) P R * mgf (fun ω ↦ -W 0 ω) P R := by
    rw [show (fun ω ↦ Z 0 ω - W 0 ω) = Z 0 + fun ω ↦ -W 0 ω by
      ext ω
      simp [sub_eq_add_neg]]
    exact hind.mgf_add' (hZ 0).aestronglyMeasurable (hW 0).neg.aestronglyMeasurable
  by_contra hle
  rw [hsplit, mgf_undef (mt (hZ0.integrable_exp_mul_expMeasure_iff
    (pos_of_hasLaw_expMeasure hZ0) R).1 hle), zero_mul] at hmgf
  exact zero_ne_one hmgf

/-- **The ruin probability for exponential claims.** Let the pairs `(Z i, W i)` of claims and
incomes be measurable, independent and identically distributed, with `Z 0` and `W 0`
independent, `Z 0` of law `expMeasure δ` and `W 0 ≥ 0` almost surely, and let `R > 0` be an
adjustment coefficient of the increments `Z i - W i`. Then the ruin probability from every capital
`u ≥ 0` is `(1 - R / δ) * exp (-(R * u))`. -/
theorem ruinProb_eq_of_hasLaw_expMeasure (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hR : 0 < R) (hmgf : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = 1) (hu : 0 ≤ u) :
    ruinProb P (fun i ω ↦ Z i ω - W i ω) u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
  have := hind.isProbabilityMeasure
  have hδ := pos_of_hasLaw_expMeasure hZ0
  have hRδ := lt_of_mgf_sub_eq_one hZ hW hZW hZ0 hmgf
  set Y : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - W i ω
  have hYm (i : ℕ) : Measurable (Y i) := (hZ i).sub (hW i)
  have hover := setIntegral_exp_overshoot hYm
    (hind.comp (fun _ p ↦ p.1 - p.2) fun _ ↦ measurable_fst.sub measurable_snd)
    (fun i ↦ (hident i).comp (measurable_fst.sub measurable_snd))
    (fun h0 ↦ hZ0.not_ae_eq_of_indepFun_expMeasure hδ hZW (h0.mono fun _ ↦ sub_eq_zero.1))
    hR hmgf u
  -- Ruin happens at a positive time, and the events `{τ = n + 1}` partition the event of ruin.
  have hU : {ω | ruinTime Y u ω ≠ ⊤} =
      ⋃ n : ℕ, {ω | ruinTime Y u ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ WithTop.coe_ne_top⟩
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 h
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one_of_ne_zero fun hm0 ↦
      (not_lt.2 hu) (ruinTime_eq_zero_iff.1 (by rw [← hm, hm0, WithTop.coe_zero]))
    exact ⟨n, hm.symm⟩
  have hmeas (n : ℕ) : MeasurableSet {ω | ruinTime Y u ω = ((n + 1 : ℕ) : WithTop ℕ)} :=
    Filtration.le _ _ _ ((isStoppingTime_ruinTime Y hYm u).measurableSet_eq (n + 1))
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦
      {ω | ruinTime Y u ω = ((n + 1 : ℕ) : WithTop ℕ)}) := by
    refine fun i j hij ↦ disjoint_left.2 fun ω hi hj ↦ hij ?_
    rw [mem_ofPred_eq] at hi hj
    rw [hi] at hj
    exact Nat.succ_injective (by exact_mod_cast hj)
  -- The mean of `exp (R ξ)` over the event of ruin is `δ / (δ - R)` times its probability.
  have hlin : ENNReal.ofReal (exp (-(R * u))) =
      ENNReal.ofReal (δ / (δ - R)) * P {ω | ruinTime Y u ω ≠ ⊤} := by
    rw [← hover, ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_integral_ne_zero (by rw [hover]; exact (exp_pos _).ne'))
      (ae_of_all _ fun _ ↦ (exp_pos _).le), hU, lintegral_iUnion hmeas hdisj,
      measure_iUnion hdisj hmeas, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ setLIntegral_exp_overshoot_ruinTime_eq_succ hZ hW hind hident hZW
      hZ0 hW0 hRδ u n
  have hpos : 0 ≤ (δ - R) / δ := div_nonneg (sub_nonneg.2 hRδ.le) hδ.le
  have hδR : δ - R ≠ 0 := (sub_pos.2 hRδ).ne'
  rw [ruinProb_eq_measure_ruinTime_ne_top, show (1 - R / δ) * exp (-(R * u)) =
    (δ - R) / δ * exp (-(R * u)) by field_simp, ENNReal.ofReal_mul hpos, hlin, ← mul_assoc,
    ← ENNReal.ofReal_mul hpos, show (δ - R) / δ * (δ / (δ - R)) = 1 by field_simp,
    ENNReal.ofReal_one, one_mul]

/-- **The ruin probability with exponential claims and exponential waiting times.** Let the pairs
`(Z i, T i)` of claims and waiting times be measurable, independent and identically distributed,
with `Z 0` and `T 0` independent of laws `expMeasure δ` and `expMeasure lam`, and let the premium
rate `c` satisfy the net-profit condition `lam < c * δ`. Then the ruin probability of the walk
with increments `Z i - c * T i` from every capital `u ≥ 0` is
`lam / (c * δ) * exp (-((δ - lam / c) * u))`. -/
theorem ruinProb_eq_of_exponential_claims_and_waiting_times {T : ℕ → Ω → ℝ} {lam c : ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hT : ∀ i, Measurable (T i))
    (hind : iIndepFun (fun i ω ↦ (Z i ω, T i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, T i ω)) (fun ω ↦ (Z 0 ω, T 0 ω)) P P)
    (hZT : IndepFun (Z 0) (T 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P)
    (hT0 : HasLaw (T 0) (expMeasure lam) P) (hnet : lam < c * δ) (hu : 0 ≤ u) :
    ruinProb P (fun i ω ↦ Z i ω - c * T i ω) u =
      ENNReal.ofReal (lam / (c * δ) * exp (-((δ - lam / c) * u))) := by
  have := hind.isProbabilityMeasure
  have hδ := pos_of_hasLaw_expMeasure hZ0
  have hlam := pos_of_hasLaw_expMeasure hT0
  have hc : 0 < c := by
    by_contra h
    nlinarith
  have hR : 0 < δ - lam / c := sub_pos.2 ((div_lt_iff₀ hc).2 (by linarith))
  have := hδ.ne'
  have := hlam.ne'
  have := hc.ne'
  have hcT : Measurable fun p : ℝ × ℝ ↦ (p.1, c * p.2) :=
    measurable_fst.prodMk (measurable_snd.const_mul c)
  rw [ruinProb_eq_of_hasLaw_expMeasure (W := fun i ω ↦ c * T i ω) hZ (fun i ↦ (hT i).const_mul c)
    (hind.comp (fun _ p ↦ (p.1, c * p.2)) fun _ ↦ hcT) (fun i ↦ (hident i).comp hcT)
    (hZT.comp measurable_id (measurable_const_mul c)) hZ0
    (by filter_upwards [ae_pos_of_hasLaw_expMeasure hT0] with ω hω using (mul_pos hc hω).le)
    hR ?_ hu]
  · congr 2
    field_simp
    ring
  -- The moment-generating function factorises, by independence of the claim and the waiting time.
  have hind' : IndepFun (Z 0) (fun ω ↦ -(c * T 0 ω)) P :=
    hZT.comp measurable_id ((measurable_const_mul c).neg)
  have hneg : mgf (fun ω ↦ -(c * T 0 ω)) P (δ - lam / c) = mgf (T 0) P (-c * (δ - lam / c)) := by
    simp only [← neg_mul, mgf_const_mul]
  rw [show (fun ω ↦ Z 0 ω - c * T 0 ω) = Z 0 + fun ω ↦ -(c * T 0 ω) by
      ext ω
      simp [sub_eq_add_neg],
    hind'.mgf_add' (hZ 0).aestronglyMeasurable ((hT 0).const_mul c).neg.aestronglyMeasurable, hneg,
    hZ0.mgf_expMeasure hδ (sub_lt_self δ (div_pos hlam hc)),
    hT0.mgf_expMeasure hlam (by nlinarith [mul_div_cancel₀ lam hc.ne'])]
  rw [show δ - (δ - lam / c) = lam / c by ring,
    show lam - -c * (δ - lam / c) = c * δ by field_simp; ring]
  field_simp

end TauCeti.Probability
