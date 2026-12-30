/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.AsymmetricLaplace.Transforms
import TauCeti.Probability.Distributions.Exponential.Independence
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Ruin.Overshoot

/-!
# Exact ruin probabilities for exponential claims

Let the increments of the walk be `Y i = Z i - W i`, where the pairs `(Z i, W i)` are
independent and identically distributed, the claim `Z 0` has the exponential law of rate `δ`,
the income `W 0` is nonnegative and independent of the claim, and `R > 0` is an adjustment
coefficient, `mgf (Y 0) P R = 1`. Then for every capital `u ≥ 0`

  `ruinProb P Y u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u)))`.

Write `Sₙ = ∑ i ∈ Finset.range n, Y i` for the walk and `ξ = S_τ - u` for its overshoot at the
time of ruin `τ`. On the event that all partial sums through time `n` are at most `u`, the
threshold `u - Sₙ + W n` is almost surely nonnegative, and it is independent of `Z n`; ruin
happens at time `n + 1` exactly when the claim `Z n` exceeds it. By the memoryless property,
`ProbabilityTheory.HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun`, the overshoot is again
exponential of rate `δ`, so the integral of `exp (R ξ)` over the event of ruin is `δ / (δ - R)`
times its probability. The overshoot identity `TauCeti.Probability.setIntegral_exp_overshoot`
then gives the formula.

With exponential waiting times `T i` of rate `λ` and premium rate `c`, so that `W i = c * T i`,
the adjustment coefficient is `δ - λ / c` and the ruin probability is
`λ / (c δ) * exp (-((δ - λ / c) * u))`: the Cramér–Lundberg model with exponential claims.

Neither formula assumes that the claims and incomes are measurable: the proofs pass to a
measurable version of the independent, identically distributed pairs, which changes neither the
hypotheses nor the ruin probability.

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
  -- The partial sums up to time `n` are a measurable function of the pairs before time `n`.
  set φ : (Fin n → ℝ × ℝ) × ℝ → (Fin (n + 1) → ℝ) × ℝ := fun p ↦
    (fun j ↦ ∑ i : Fin j, ((p.1 (Fin.castLE (Nat.lt_succ_iff.1 j.isLt) i)).1 -
      (p.1 (Fin.castLE (Nat.lt_succ_iff.1 j.isLt) i)).2), p.2)
  have hφ : Measurable φ :=
    (Measurable.of_eval fun j ↦ Finset.measurable_sum _ fun i _ ↦ by fun_prop).prodMk
      measurable_snd
  have hcomp : (fun ω ↦ ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω)) =
      φ ∘ fun ω ↦ ((fun i : Fin n ↦ (Z i ω, W i ω)), W n ω) := by
    funext ω
    simp only [φ, comp_apply, Fin.val_castLE]
    congr 1
    exact funext fun j ↦ (Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω - W i ω) j).symm
  rw [hcomp]
  exact (hind.indepFun_prefix_prodMk_of_indepFun hZ hW
    (indepFun_of_identDistrib_pair hZW (hident n).symm)).comp hφ measurable_id

/-- On the event that ruin happens at time `n + 1`, the integral of `exp (R ξ)`, where
`ξ = Sₙ₊₁ - u` is the overshoot, is `δ / (δ - R)` times the probability of the event. -/
private theorem setLIntegral_exp_overshoot_ruinTime_eq_succ (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hRδ : R < δ) (u : ℝ) (n : ℕ) :
    ∫⁻ ω in {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)},
      ENNReal.ofReal (exp (R * (∑ i ∈ Finset.range (n + 1), (Z i ω - W i ω) - u))) ∂P =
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
  -- Ruin at time `n + 1` means that the walk stayed at most `u` through time `n` and that the
  -- claim `Z n` exceeded the threshold `u - Sₙ + W n`.
  have hset : {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω = ((n + 1 : ℕ) : WithTop ℕ)} =
      (fun ω ↦ ((fun j : Fin (n + 1) ↦ ∑ i ∈ Finset.range j, (Z i ω - W i ω)), W n ω)) ⁻¹'
        {p | ∀ j, p.1 j ≤ u} ∩
        {ω | u - ∑ i ∈ Finset.range (Fin.last n), (Z i ω - W i ω) + W n ω < Z n ω} := by
    ext ω
    simp only [mem_ofPred_eq, Nat.cast_add, Nat.cast_one, ruinTime_eq_add_one_iff, mem_inter_iff,
      mem_preimage, Fin.forall_iff, Nat.lt_succ_iff, Fin.val_last, Finset.sum_range_succ]
    exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
  -- The overshoot is the excess of the claim `Z n` over that threshold.
  have hξ : (fun ω ↦ ENNReal.ofReal (exp (R * (∑ i ∈ Finset.range (n + 1), (Z i ω - W i ω) - u))))
      = fun ω ↦ ENNReal.ofReal (exp (R * (Z n ω -
        (u - ∑ i ∈ Finset.range (Fin.last n), (Z i ω - W i ω) + W n ω)))) := by
    funext ω
    rw [Finset.sum_range_succ, Fin.val_last]
    congr 3
    ring
  have hpos : ∀ᵐ ω ∂P, (∀ j : Fin (n + 1), ∑ i ∈ Finset.range j, (Z i ω - W i ω) ≤ u) →
      0 ≤ u - ∑ i ∈ Finset.range (Fin.last n), (Z i ω - W i ω) + W n ω := by
    filter_upwards [hWn] with ω hω hmem
    linarith [hmem (Fin.last n)]
  have key := HasLaw.setLIntegral_comp_sub_expMeasure_of_indepFun
    (θ := fun p ↦ u - p.1 (Fin.last n) + p.2) (g := fun x ↦ ENNReal.ofReal (exp (R * x)))
    hZn hV.aemeasurable (by fun_prop) hB (by fun_prop)
    (indepFun_sums_prodMk hZ hW hind hident hZW n)
    (by simpa only [mem_ofPred_eq] using hpos)
  -- The exponential moment of the exponential law at `R` is `δ / (δ - R)`.
  have hmgf : ∫⁻ x, ENNReal.ofReal (exp (R * x)) ∂expMeasure δ = ENNReal.ofReal (δ / (δ - R)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_mul_expMeasure_iff hδ).2 hRδ)
      (ae_of_all _ fun _ ↦ (exp_pos _).le), ← mgf_id_expMeasure hδ hRδ]
    simp only [mgf, id_eq]
  rw [hξ, hset, key, hmgf, mul_comm]

/-- Summing over the ruin times `n + 1`: the integral of `exp (R ξ)` over the event of ruin, where
`ξ = S_τ - u` is the overshoot, is `δ / (δ - R)` times the probability of ruin. -/
private theorem setLIntegral_exp_overshoot_eq_mul (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hRδ : R < δ) (hu : 0 ≤ u) :
    ∫⁻ ω in {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω ≠ ⊤},
      stoppedValue (fun j ω ↦ ENNReal.ofReal (exp (R * (∑ i ∈ Finset.range j, (Z i ω - W i ω) -
        u)))) (ruinTime (fun i ω ↦ Z i ω - W i ω) u) ω ∂P =
      ENNReal.ofReal (δ / (δ - R)) * P {ω | ruinTime (fun i ω ↦ Z i ω - W i ω) u ω ≠ ⊤} := by
  set Y : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - W i ω
  set τ := ruinTime Y u
  -- An integral over the event of ruin is the sum of the integrals over the events `τ = n + 1`,
  -- since ruin does not happen at time zero.
  have hYm (i : ℕ) : Measurable (Y i) := (hZ i).sub (hW i)
  have hτ (j : ℕ) : MeasurableSet {ω | τ ω = j} :=
    Filtration.le _ _ _ ((isStoppingTime_ruinTime Y hYm u).measurableSet_eq j)
  have hsplit (f : ℕ → Ω → ℝ≥0∞) : ∫⁻ ω in {ω | τ ω ≠ ⊤}, stoppedValue f τ ω ∂P =
      ∑' n : ℕ, ∫⁻ ω in {ω | τ ω = ((n + 1 : ℕ) : WithTop ℕ)}, f (n + 1) ω ∂P := by
    rw [← univ_inter {ω | τ ω ≠ ⊤}, setLIntegral_stoppedValue_eq_tsum hτ MeasurableSet.univ,
      tsum_eq_zero_add' CompleteLattice.summable]
    simp [τ, ruinTime_eq_zero_iff, not_lt.2 hu]
  have hmass : P {ω | τ ω ≠ ⊤} = ∑' n : ℕ, P {ω | τ ω = ((n + 1 : ℕ) : WithTop ℕ)} := by
    -- Unfolding `stoppedValue` turns the stopped constant process `1` into `1`.
    simpa only [stoppedValue, setLIntegral_one] using hsplit fun _ _ ↦ 1
  rw [hsplit, hmass, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n ↦ setLIntegral_exp_overshoot_ruinTime_eq_succ hZ hW hind hident hZW hZ0
    hW0 hRδ u n

/-- **The ruin probability for exponential claims, for measurable claims and incomes.** -/
private theorem ruinProb_eq_of_hasLaw_expMeasure_of_measurable (hZ : ∀ i, Measurable (Z i))
    (hW : ∀ i, Measurable (W i)) (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hR : 0 < R) (hmgf : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = 1) (hu : 0 ≤ u) :
    ruinProb P (fun i ω ↦ Z i ω - W i ω) u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
  have := hind.isProbabilityMeasure
  have hδ := pos_of_hasLaw_expMeasure hZ0
  have hRδ : R < δ :=
    hZ0.lt_of_mgf_sub_ne_zero_of_expMeasure (hW 0).aemeasurable hZW (hmgf ▸ one_ne_zero)
  set Y : ℕ → Ω → ℝ := fun i ω ↦ Z i ω - W i ω
  set τ := ruinTime Y u
  -- The claim has no atoms and is independent of the income, so the increment is not a.s. zero.
  have : NullSingletonClass (P.map (Z 0)) := hZ0.map_eq ▸ nullSingletonClass_expMeasure δ
  have hne : ¬ Y 0 =ᵐ[P] 0 := fun h0 ↦ by
    obtain ⟨ω, hω0, hωne⟩ :=
      (h0.and (hZW.symm.ae_ne (hW 0).aemeasurable (hZ 0).aemeasurable)).exists
    rw [Pi.zero_apply, sub_eq_zero] at hω0
    exact hωne hω0.symm
  have hover := setIntegral_exp_overshoot (fun i ↦ (hZ i).sub (hW i))
    (hind.comp (fun _ p ↦ p.1 - p.2) fun _ ↦ measurable_fst.sub measurable_snd)
    (fun i ↦ (hident i).comp (measurable_fst.sub measurable_snd)) hne hR hmgf u
  -- The integral of `exp (R ξ)` over the event of ruin is `δ / (δ - R)` times its probability.
  have hlin : ENNReal.ofReal (exp (-(R * u))) =
      ENNReal.ofReal (δ / (δ - R)) * P {ω | τ ω ≠ ⊤} := by
    rw [← setLIntegral_exp_overshoot_eq_mul hZ hW hind hident hZW hZ0 hW0 hRδ hu, ← hover,
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_integral_ne_zero (by rw [hover]; exact (exp_pos _).ne'))
        (ae_of_all _ fun _ ↦ (exp_pos _).le)]
    -- The integrand of `hover` is the stopped value of `exp (R (S_n - u))`.
    simp only [stoppedValue_comp (fun x ↦ ENNReal.ofReal (exp (R * (x - u)))), Pi.sub_def]
  have hpos : 0 ≤ (δ - R) / δ := div_nonneg (sub_nonneg.2 hRδ.le) hδ.le
  have hcoef : 1 - R / δ = (δ - R) / δ := by field_simp
  have hδR : δ - R ≠ 0 := (sub_pos.2 hRδ).ne'
  have hinv : (δ - R) / δ * (δ / (δ - R)) = 1 := by field_simp
  have hcancel : ENNReal.ofReal ((δ - R) / δ) * ENNReal.ofReal (δ / (δ - R)) = 1 := by
    rw [← ENNReal.ofReal_mul hpos, hinv, ENNReal.ofReal_one]
  calc ruinProb P Y u = P {ω | τ ω ≠ ⊤} := ruinProb_eq_measure_ruinTime_ne_top P Y u
    _ = ENNReal.ofReal ((δ - R) / δ) * (ENNReal.ofReal (δ / (δ - R)) * P {ω | τ ω ≠ ⊤}) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
        rw [← hlin, ← ENNReal.ofReal_mul hpos, hcoef]

/-- **The ruin probability for exponential claims.** Let the pairs `(Z i, W i)` of claims and
incomes be independent and identically distributed, with `Z 0` and `W 0` independent, `Z 0` of law
`expMeasure δ` and `W 0 ≥ 0` almost surely, and let `R > 0` be an adjustment coefficient of the
increments `Z i - W i`. Then the ruin probability from every capital `u ≥ 0` is
`(1 - R / δ) * exp (-(R * u))`. -/
theorem ruinProb_eq_of_hasLaw_expMeasure (hind : iIndepFun (fun i ω ↦ (Z i ω, W i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, W i ω)) (fun ω ↦ (Z 0 ω, W 0 ω)) P P)
    (hZW : IndepFun (Z 0) (W 0) P) (hZ0 : HasLaw (Z 0) (expMeasure δ) P) (hW0 : 0 ≤ᵐ[P] W 0)
    (hR : 0 < R) (hmgf : mgf (fun ω ↦ Z 0 ω - W 0 ω) P R = 1) (hu : 0 ≤ u) :
    ruinProb P (fun i ω ↦ Z i ω - W i ω) u = ENNReal.ofReal ((1 - R / δ) * exp (-(R * u))) := by
  -- Pass to a measurable version of the pairs; it changes neither the hypotheses nor the ruin
  -- probability.
  obtain ⟨X, hXm, hae, hindX, hidentX, -⟩ := hind.exists_measurable_ae_eq_of_identDistrib hident
  have hZ (i : ℕ) : Z i =ᵐ[P] fun ω ↦ (X i ω).1 := (hae i).mono fun _ h ↦ congrArg Prod.fst h
  have hW (i : ℕ) : W i =ᵐ[P] fun ω ↦ (X i ω).2 := (hae i).mono fun _ h ↦ congrArg Prod.snd h
  rw [ruinProb_congr_ae (Y := fun i ω ↦ Z i ω - W i ω) (Y' := fun i ω ↦ (X i ω).1 - (X i ω).2)
    fun i ↦ (hZ i).sub (hW i)]
  exact ruinProb_eq_of_hasLaw_expMeasure_of_measurable (fun i ↦ (hXm i).fst) (fun i ↦ (hXm i).snd)
    hindX hidentX (hZW.congr (hZ 0) (hW 0)) (hZ0.congr (hZ 0).symm)
    (by filter_upwards [hW0, hW 0] with ω h h' using h.trans_eq h')
    hR ((mgf_congr ((hZ 0).sub (hW 0))).symm.trans hmgf) hu

/-- **The ruin probability with exponential claims and exponential waiting times.** Let the pairs
`(Z i, T i)` of claims and waiting times be independent and identically distributed, with `Z 0`
and `T 0` independent of laws `expMeasure δ` and `expMeasure lam`, and let the premium rate `c`
satisfy the net-profit condition `lam < c * δ`. Then the ruin probability of the walk with
increments `Z i - c * T i` from every capital `u ≥ 0` is
`lam / (c * δ) * exp (-((δ - lam / c) * u))`. -/
theorem ruinProb_eq_of_exponential_claims_and_waiting_times {T : ℕ → Ω → ℝ} {lam c : ℝ}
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
  have hlc : 0 < lam / c := div_pos hlam hc
  have hR : 0 < δ - lam / c := sub_pos.2 ((div_lt_iff₀ hc).2 (by linarith))
  have hcT : Measurable fun p : ℝ × ℝ ↦ (p.1, c * p.2) :=
    measurable_fst.prodMk (measurable_snd.const_mul c)
  have hZcT : IndepFun (Z 0) (fun ω ↦ c * T 0 ω) P :=
    hZT.comp measurable_id (measurable_const_mul c)
  -- The income `c * T 0` is exponential of rate `lam / c`, so the increment has an asymmetric
  -- Laplace law, whose moment-generating function is explicit.
  have hY0 : HasLaw (fun ω ↦ Z 0 ω - c * T 0 ω) (asymmetricLaplaceMeasure 0 (lam / c) δ) P := by
    simpa only [zero_add] using
      hZcT.hasLaw_asymmetricLaplaceMeasure hZ0 (hT0.const_mul_expMeasure hc) 0
  -- At `t = δ - lam / c` the two factors of the denominator are `lam / c` and `δ`.
  have hden₁ : δ - (δ - lam / c) = lam / c := by ring
  have hden₂ : lam / c + (δ - lam / c) = δ := by ring
  have hmgf : mgf (fun ω ↦ Z 0 ω - c * T 0 ω) P (δ - lam / c) = 1 := by
    rw [hY0.mgf_eq, mgf_id_asymmetricLaplaceMeasure hlc hδ (by linarith) (sub_lt_self δ hlc),
      hden₁, hden₂, zero_mul, exp_zero, one_mul]
    field_simp
  rw [ruinProb_eq_of_hasLaw_expMeasure (W := fun i ω ↦ c * T i ω)
    (hind.comp (fun _ p ↦ (p.1, c * p.2)) fun _ ↦ hcT) (fun i ↦ (hident i).comp hcT) hZcT hZ0
    (by filter_upwards [ae_pos_of_hasLaw_expMeasure hT0] with ω hω using (mul_pos hc hω).le)
    hR hmgf hu]
  -- The coefficient `1 - R / δ` at `R = δ - lam / c`.
  have hcoef : 1 - (δ - lam / c) / δ = lam / (c * δ) := by
    field_simp
    ring
  rw [hcoef]

end TauCeti.Probability
