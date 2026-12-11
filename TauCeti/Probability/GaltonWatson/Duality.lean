/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.TiltedLaw
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Galton–Watson processes conditioned on extinction

If the extinction probability is `q > 0`, conditioning a Galton–Watson process on extinction
gives another Galton–Watson process. Its offspring mass at `k` is the original mass multiplied
by `q^k / q`. This is the exponential tilt of the offspring masses at `q`.

The Markov property gives an extinction factor `q^j` for a history ending in state `j`.
In the conditioned path law this factor comes from multiplying the tilted transition masses:
each transition from `i` to `j` contributes a factor `q^j / q^i`, so only the endpoint powers
remain.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University
  Press, 2017, Theorem 3.7.
-/

public section

noncomputable section

open Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal BigOperators

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

local notation "q" => ENNReal.ofReal ν.extinctionProb

/-- The normalizing series of the exponential tilt at the extinction probability equals that
probability. -/
private theorem tsum_mul_extinctionProb_pow :
    ∑' k : ℕ, ν {k} * q ^ k = q := by
  have hq := ν.extinctionProb_nonneg
  have h := hasSum_pgf ν (t := ν.extinctionProb)
    (by simpa [abs_of_nonneg hq] using ν.extinctionProb_le_one)
  rw [ν.pgf_extinctionProb] at h
  calc
    _ = ENNReal.ofReal (∑' k : ℕ, ν.real {k} * ν.extinctionProb ^ k) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
      refine tsum_congr fun k => ?_
      rw [ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_pow hq,
        ofReal_measureReal (measure_ne_top ν {k})]
    _ = q := congrArg ENNReal.ofReal h.tsum_eq

/-- The tilt of the offspring masses at a positive extinction probability is a probability law. -/
theorem isProbabilityMeasure_tiltedLaw_extinctionProb (hq : 0 < ν.extinctionProb) :
    IsProbabilityMeasure (tiltedLaw (fun k => ν {k}) q) :=
  isProbabilityMeasure_tiltedLaw (fun k => ν {k}) (by rw [tsum_mul_extinctionProb_pow]; positivity)
    (by rw [tsum_mul_extinctionProb_pow]; exact ENNReal.ofReal_ne_top)

/-- The offspring tilt at the extinction probability has mass `ν{k} q^k / q` at `k`. -/
theorem tiltedLaw_extinctionProb_singleton (k : ℕ) :
    tiltedLaw (fun j => ν {j}) q {k} = ν {k} * q ^ k / q := by
  rw [tiltedLaw_singleton, tsum_mul_extinctionProb_pow]

/-- The change of offspring weights multiplies the transition from `j` to `k` by
`q^k / q^j`, expressed without division. -/
private theorem pow_mul_gwKernel_singleton {ν' : Measure ℕ}
    (hν' : ∀ k : ℕ, q * ν' {k} = q ^ k * ν {k}) (j k : ℕ) :
    q ^ j * ν'.gwKernel j {k} = q ^ k * ν.gwKernel j {k} := by
  induction j generalizing k with
  | zero =>
    by_cases hk : k = 0 <;> simp [hk, eq_comm]
  | succ j ih =>
    simp only [gwKernel_apply] at ih ⊢
    rw [convolutionPower_succ, convolutionPower_succ, conv_apply_singleton_nat,
      conv_apply_singleton_nat, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := by simpa using hi
    calc
      q ^ (j + 1) * (ν'.convolutionPower j {i} * ν' {k - i}) =
          (q ^ j * ν'.convolutionPower j {i}) * (q * ν' {k - i}) := by rw [pow_succ]; ring
      _ = q ^ k * (ν.convolutionPower j {i} * ν {k - i}) := by
        rw [ih, hν', mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' hi']

/-- The transition weights telescope along a finite path. -/
private theorem pow_mul_prod_gwKernel_singleton {ν' : Measure ℕ}
    (hν' : ∀ k : ℕ, q * ν' {k} = q ^ k * ν {k}) (n : ℕ) (w : Fin (n + 1) → ℕ) :
    q ^ w 0 * (∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ}) =
      q ^ w (Fin.last n) * (∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ}) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprefix := ih (fun i => w i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprefix
    simp only [Fin.prod_univ_castSucc, Fin.succ_last, ← mul_assoc]
    rw [hprefix, mul_right_comm, pow_mul_gwKernel_singleton hν', mul_right_comm]

/-- Extinction is the same event up to a null set when tested from any fixed generation onwards. -/
private theorem IsGaltonWatson.extinction_eventuallyEq_future
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
    (h : IsGaltonWatson ν Z μ) (n : ℕ) :
    {ω | ∃ k, Z k ω = 0} =ᵐ[μ] {ω | ∃ k, processShift Z n ω k = 0} := by
  have habs (m : ℕ) (hm : m ≤ n) : ∀ᵐ ω ∂μ, Z m ω = 0 → Z n ω = 0 :=
    ((isGaltonWatson_iff.1 h).ae_iff (p := fun x => x m = 0 → x n = 0)
      (by measurability)).2 <|
      (ν.ae_markovChainLaw_gwKernel_eq_zero_of_le (dirac 1)).mono fun x hx => hx m n hm
  have hall : ∀ᵐ ω ∂μ, ∀ m ≤ n, Z m ω = 0 → Z n ω = 0 := ae_all_iff.2 fun m => by
    by_cases hm : m ≤ n
    · filter_upwards [habs m hm] with ω hω using fun _ => hω
    · exact Filter.Eventually.of_forall fun _ hm' => (hm hm').elim
  filter_upwards [hall] with ω hω
  simp only [processShift_apply]
  constructor
  · rintro ⟨m, hm⟩
    by_cases hmn : m ≤ n
    · exact ⟨0, by simpa using hω m hmn hm⟩
    · exact ⟨m - n, by simpa [Nat.add_sub_of_le (Nat.le_of_not_ge hmn)] using hm⟩
  · rintro ⟨k, hk⟩
    exact ⟨_, hk⟩

/-- The mass of a history followed by extinction is its original mass times the extinction
probability from its last state. -/
private theorem IsGaltonWatson.measure_extinct_inter_prefix
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
    (h : IsGaltonWatson ν Z μ) (n : ℕ) (w : Fin (n + 1) → ℕ) :
    μ ({ω | ∃ k, Z k ω = 0} ∩ {ω | ∀ i : Fin (n + 1), Z i ω = w i}) =
      q ^ w (Fin.last n) * prefixLaw μ Z (n + 1) {w} := by
  let E : Set (ℕ → ℕ) := {x | ∃ k, x k = 0}
  have hE : MeasurableSet E := by
    dsimp only [E]
    rw [Set.ofPred_exists]
    exact .iUnion fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  have hjoint := (isGaltonWatson_iff.1 h).prefix_processShift_markovChainLaw n
  have hprod : μ ((fun ω => ((fun i : Fin (n + 1) => Z i ω), processShift Z n ω)) ⁻¹'
      ({w} ×ˢ E)) = _ :=
    hjoint.measure_eq (p := fun z => z ∈ {w} ×ˢ E) ((measurableSet_singleton w).prod hE)
  have hpre : (fun ω => ((fun i : Fin (n + 1) => Z i ω), processShift Z n ω)) ⁻¹'
      ({w} ×ˢ E) = {ω | ∃ k, processShift Z n ω k = 0} ∩ {ω | ∀ i : Fin (n + 1), Z i ω = w i} := by
    ext ω
    simp [E, funext_iff, and_comm]
  rw [hpre, Set.ofPred_mem_eq, Measure.compProd_apply_prod (measurableSet_singleton w) hE,
    lintegral_singleton, Kernel.comap_apply, Kernel.markovChainKernel_apply] at hprod
  rw [← ofReal_measureReal (μ := markovChainLaw (dirac (w (Fin.last n))) ν.gwKernel) (s := E),
    measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero,
    ENNReal.ofReal_pow ν.extinctionProb_nonneg] at hprod
  exact (measure_congr ((h.extinction_eventuallyEq_future n).inter .rfl)).trans hprod

/-- **Extinction duality.** Conditioning a Galton–Watson process on extinction gives a
Galton–Watson process with offspring law `ν'` if `q ν'{k} = q^k ν{k}` for each `k`,
where `q > 0` is the extinction probability. -/
theorem IsGaltonWatson.cond_extinct
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
    (h : IsGaltonWatson ν Z μ) (hq : 0 < ν.extinctionProb)
    {ν' : Measure ℕ} [IsProbabilityMeasure ν'] (hν' : ∀ k : ℕ, q * ν' {k} = q ^ k * ν {k}) :
    IsGaltonWatson ν' Z μ[|{ω | ∃ k, Z k ω = 0}] := by
  have hZ (n : ℕ) := (h.hasLaw n).aemeasurable
  have hZ' (n : ℕ) : AEMeasurable (Z n) μ[|{ω | ∃ k, Z k ω = 0}] :=
    (hZ n).mono_ac cond_absolutelyContinuous
  have := h.isProbabilityMeasure
  have hmass : μ {ω | ∃ k, Z k ω = 0} = q := by
    rw [← ofReal_measureReal, h.measureReal_exists_eq_zero]
  refine isGaltonWatson_iff.2
    ((hasLaw_markovChainLaw_iff_prefixLaw_singleton (dirac 1) ν'.gwKernel hZ').2 ?_)
  intro n w
  have hprefix := (hasLaw_markovChainLaw_iff_prefixLaw_singleton (dirac 1) ν.gwKernel hZ).1
    (isGaltonWatson_iff.1 h) n w
  have hmeas : NullMeasurableSet {ω | ∀ i : Fin (n + 1), Z i ω = w i}
      (μ.restrict {ω | ∃ k, Z k ω = 0}) := by
    rw [Set.ofPred_forall]
    exact (NullMeasurableSet.iInter fun i : Fin (n + 1) => (hZ i).nullMeasurableSet_preimage
      (measurableSet_singleton (w i))).mono_ac Measure.restrict_le_self.absolutelyContinuous
  rw [prefixLaw_singleton_eq_measure (fun i => hZ' i), ProbabilityTheory.cond, smul_apply,
    smul_eq_mul, Measure.restrict_apply₀ hmeas, Set.inter_comm, h.measure_extinct_inter_prefix,
    hmass, hprefix]
  by_cases hw : w 0 = 1
  · have hstart : (dirac 1 : Measure ℕ) {w 0} = 1 := dirac_apply_of_mem (by simp [hw])
    simp only [hstart, one_mul]
    have hp := pow_mul_prod_gwKernel_singleton hν' n w
    rw [hw, pow_one] at hp
    rw [← hp, ← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
  · simp [hw]

/-- Conditioned on extinction with positive probability, the process has the offspring tilt at
the extinction probability. -/
theorem IsGaltonWatson.cond_extinct_tiltedLaw
    {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}
    (h : IsGaltonWatson ν Z μ) (hq : 0 < ν.extinctionProb) :
    letI := isProbabilityMeasure_tiltedLaw_extinctionProb hq
    IsGaltonWatson (tiltedLaw (fun k => ν {k}) q) Z μ[|{ω | ∃ k, Z k ω = 0}] := by
  let := isProbabilityMeasure_tiltedLaw_extinctionProb hq
  refine h.cond_extinct hq fun k => ?_
  rw [tiltedLaw_extinctionProb_singleton, mul_comm q, ENNReal.div_mul_cancel
    (by positivity) ENNReal.ofReal_ne_top, mul_comm]

end MeasureTheory.Measure
