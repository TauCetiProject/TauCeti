/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Tilted
import TauCeti.Probability.GaltonWatson.PoissonExtinction
import TauCeti.Probability.HasLaw
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.MarkovChain.Reachability

/-!
# The duality principle for Galton–Watson processes

Let `ν` be an offspring law with extinction probability `q = ν.extinctionProb > 0`, and let `ν'` be
the offspring law with masses `ν' {k} = q ^ (k - 1) ν {k}`. These masses add up to `f(q) / q = 1`,
where `f` is the generating function of `ν`. The **duality principle** says that a Galton–Watson
process with offspring law `ν`, conditioned to die out, is a Galton–Watson process with offspring
law `ν'`. For a supercritical law the dual law is subcritical; for instance, the dual of the
Poisson law of mean `c > 1` is the Poisson law of mean `c q < 1`. This is how the subcritical
theory enters the analysis of a supercritical process, as for the small clusters of a
supercritical random graph.

The proof computes the finite path masses of the conditioned process. By the Markov property at
time `n`, the chain dies out after following a finite path `w₀, …, wₙ` with conditional
probability `q ^ wₙ` (`MeasureTheory.Measure.markovChainLaw_gwKernel_inter_exists_eq_zero`), since
the descendants of `wₙ` individuals die out with probability `q ^ wₙ`. Exponential tilting commutes
with convolution powers (`MeasureTheory.Measure.pow_mul_convolutionPower_singleton`), so
`ν'^{*a} {b} = q ^ (b - a) ν^{*a} {b}`, and along a path started from `j` individuals the factors
`q ^ (wᵢ₊₁ - wᵢ)` telescope to `q ^ (wₙ - j)`, the factor that conditioning on extinction
produces, since the chain started from `j` individuals dies out with probability `q ^ j`.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_inter_exists_eq_zero`: the joint mass of the
  chain following a finite path `w₀, …, wₙ` and then dying out is `P(w₀, …, wₙ) q ^ wₙ`.
* `MeasureTheory.Measure.cond_markovChainLaw_gwKernel_exists_eq_zero`: the path law of the chain
  started from `j` individuals, conditioned on extinction, is the path law of the chain with
  offspring law `ν'` started from `j` individuals.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`: a Galton–Watson process with offspring law
  `ν`, under the measure conditioned on its extinction, is a Galton–Watson process with offspring
  law `ν'`.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_poissonMeasure`: conditioned on extinction, a
  process with Poisson offspring of mean `c` has Poisson offspring of mean `c q`.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_bernoulliMeasure_two_zero`: for
  `1 / 2 ≤ a < 1`, conditioned on extinction, binary splitting `(1 - a) δ₀ + a δ₂` is binary
  splitting with `a` and `1 - a` exchanged.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 3.7.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.1.8.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

variable {ν ν' : Measure ℕ} [IsProbabilityMeasure ν]

/-- **The mass of dying out after a given history.** For any initial measure, the joint mass of
the Galton–Watson chain following a finite path `w₀, …, wₙ` and then dying out is
`P(X₀ = w₀, …, Xₙ = wₙ) q ^ wₙ`, where `q` is the extinction probability. For a probability initial
measure these are probabilities. -/
theorem markovChainLaw_gwKernel_inter_exists_eq_zero (ρ : Measure ℕ) (n : ℕ)
    (w : Fin (n + 1) → ℕ) :
    markovChainLaw ρ ν.gwKernel ({x | ∀ i : Fin (n + 1), x i = w i} ∩ {x | ∃ m, x m = 0}) =
      markovChainLaw ρ ν.gwKernel {x | ∀ i : Fin (n + 1), x i = w i} *
        ENNReal.ofReal (ν.extinctionProb ^ w (Fin.last n)) := by
  set P := markovChainLaw ρ ν.gwKernel
  set H := {x : ℕ → ℕ | ∀ i : Fin (n + 1), x i = w i}
  have hE : MeasurableSet {x : ℕ → ℕ | ∃ m, x m = 0} := by measurability
  -- the strong Markov property at the constant time `n`, where the chain sits at `wₙ` on `H`
  have hτ := isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ => ℕ)) n
  have hH : MeasurableSet[hτ.measurableSpace] H := by
    rw [IsStoppingTime.measurableSpace_const, Filtration.piLE_eq_comap_prefix]
    exact ⟨{w}, measurableSet_singleton w, by ext x; simp [H, funext_iff]⟩
  have hlaw := markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul ρ ν.gwKernel hτ hH
    (y := w (Fin.last n)) fun x hx => by
      simpa only [stoppedValue_const, Fin.val_last] using hx.1 (Fin.last n)
  simp only [stoppedValue_const, ne_eq, WithTop.coe_ne_top, not_false_eq_true, ofPred_true,
    inter_univ] at hlaw
  -- `0` is absorbing, so up to a null set a path dies out exactly when it dies out after time `n`
  have hae : {x : ℕ → ℕ | ∃ m, x m = 0} =ᵐ[P] (shift ℕ)^[n] ⁻¹' {x | ∃ m, x m = 0} := by
    filter_upwards [Kernel.ae_markovChainLaw_eq_of_le gwKernel_zero ρ] with x hx
    simp only [mem_ofPred_eq, mem_preimage, shift_iterate_apply]
    refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ⟨m + n, hm⟩⟩
    rcases le_total m n with hmn | hnm
    · exact ⟨0, by simpa using hx m n hmn hm⟩
    · exact ⟨m - n, by rwa [Nat.sub_add_cancel hnm]⟩
  -- on `H`, the chain restarted at time `n` is the chain started from `wₙ`
  have hrestart : P (H ∩ (shift ℕ)^[n] ⁻¹' {x | ∃ m, x m = 0}) =
      P H * markovChainLaw (dirac (w (Fin.last n))) ν.gwKernel {x | ∃ m, x m = 0} := by
    rw [inter_comm, ← restrict_apply (hE.preimage (measurable_shift_iterate n)),
      ← map_apply (measurable_shift_iterate n) hE, hlaw, smul_apply, smul_eq_mul]
  -- the chain started from `wₙ` individuals dies out with probability `q ^ wₙ`
  rw [measure_congr (Filter.EventuallyEqSet.rfl.inter hae), hrestart,
    ← ofReal_measureReal (μ := markovChainLaw (dirac (w (Fin.last n))) ν.gwKernel),
    measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero]

/-- The masses `ν' {k} = q ^ (k - 1) ν {k}`, in the form `q ν' {k} = q ^ k ν {k}` in `ℝ≥0∞`. -/
private theorem ofReal_mul_measure_singleton [IsProbabilityMeasure ν'] (hq : 0 < ν.extinctionProb)
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) (k : ℕ) :
    ENNReal.ofReal ν.extinctionProb * ν' {k} = ENNReal.ofReal ν.extinctionProb ^ k * ν {k} := by
  have h : ν.extinctionProb * ν'.real {k} = ν.extinctionProb ^ k * ν.real {k} := by
    rw [hν', ← mul_assoc, ← zpow_one_add₀ hq.ne', add_sub_cancel, zpow_natCast]
  simpa [ENNReal.ofReal_mul, hq.le, ENNReal.ofReal_pow] using congrArg ENNReal.ofReal h

omit [IsProbabilityMeasure ν] in
/-- Along a finite path `w₀, …, wₙ`, the transition masses of the dual chain and of the original
chain satisfy `c ^ w₀ ∏ ν'^{*wᵢ} {wᵢ₊₁} = c ^ wₙ ∏ ν^{*wᵢ} {wᵢ₊₁}`, by telescoping the tilting
factors of `pow_mul_convolutionPower_singleton`. When `0 < c < ∞` this says that the dual masses are
the original ones times `c ^ (wₙ - w₀)`. -/
private theorem pow_mul_prod_gwKernel {c : ℝ≥0∞}
    (h : ∀ a b, c ^ a * ν'.gwKernel a {b} = c ^ b * ν.gwKernel a {b}) (n : ℕ)
    (w : Fin (n + 1) → ℕ) :
    c ^ w 0 * ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} =
      c ^ w (Fin.last n) * ∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ} := by
  induction n with
  | zero => simp [Fin.last_zero]
  | succ n ih =>
    have ih' := ih (fun i => w i.castSucc)
    simp only [Fin.castSucc_zero] at ih'
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last, Nat.succ_eq_add_one]
    rw [← mul_assoc, ih', mul_right_comm, h]
    ring

/-- **The duality principle, in path space.** Let `q = ν.extinctionProb > 0` and let `ν'` be the
offspring law with masses `ν' {k} = q ^ (k - 1) ν {k}`. The path law of the Galton–Watson chain
with offspring law `ν` started from `j` individuals, conditioned on extinction, is the path law of
the chain with offspring law `ν'` started from `j` individuals. -/
theorem cond_markovChainLaw_gwKernel_exists_eq_zero [IsProbabilityMeasure ν']
    (hq : 0 < ν.extinctionProb)
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) (j : ℕ) :
    (markovChainLaw (dirac j) ν.gwKernel)[|{x | ∃ n, x n = 0}] =
      markovChainLaw (dirac j) ν'.gwKernel := by
  set c := ENNReal.ofReal ν.extinctionProb
  have hcj : c ^ j ≠ 0 := pow_ne_zero j (ENNReal.ofReal_pos.2 hq).ne'
  have hconv : ∀ a b, c ^ a * ν'.gwKernel a {b} = c ^ b * ν.gwKernel a {b} := fun a b => by
    simpa only [gwKernel_apply] using
      pow_mul_convolutionPower_singleton (ofReal_mul_measure_singleton hq hν') a b
  set P := markovChainLaw (dirac j) ν.gwKernel
  have hPE : P {x | ∃ n, x n = 0} = c ^ j := by
    rw [← ofReal_measureReal, measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero,
      ENNReal.ofReal_pow hq.le]
  have hX : ∀ i, AEMeasurable (fun x : ℕ → ℕ => x i) (P[|{x | ∃ n, x n = 0}]) := fun i =>
    (measurable_pi_apply i).aemeasurable
  have hpath (n : ℕ) (w : Fin (n + 1) → ℕ) : P {x | ∀ i : Fin (n + 1), x i = w i} =
      dirac j {w 0} * ∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ} := by
    rw [← markovChainLaw_prefixLaw_singleton,
      prefixLaw_singleton_eq_measure fun i => (measurable_pi_apply _).aemeasurable]
  -- the conditioned measure has the path masses of the dual chain
  refine ((hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun i (x : ℕ → ℕ) => x i)
    (dirac j) ν'.gwKernel hX).2 fun n w => ?_).map_eq.symm.trans map_id' |>.symm
  -- conditioning divides the mass of dying out after the path `w` by `c ^ j`
  have hcond : P[|{x | ∃ n, x n = 0}] {x | ∀ i : Fin (n + 1), x i = w i} =
      (c ^ j)⁻¹ * (P {x | ∀ i : Fin (n + 1), x i = w i} * c ^ w (Fin.last n)) := by
    rw [cond_apply (by measurability), hPE, inter_comm,
      markovChainLaw_gwKernel_inter_exists_eq_zero, ENNReal.ofReal_pow hq.le]
  rw [prefixLaw_singleton_eq_measure fun i => hX i, hcond, hpath]
  -- both sides vanish unless the path starts at `j`, where the tilting factors telescope
  by_cases hw : w 0 = j
  · have h := pow_mul_prod_gwKernel hconv n w
    rw [hw] at h
    simp only [hw, dirac_apply_of_mem (mem_singleton j), one_mul]
    rw [mul_comm _ (c ^ _), ← h,
      ENNReal.inv_mul_cancel_left hcj (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  · simp [dirac_apply' _ (measurableSet_singleton _), Ne.symm hw]

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **The duality principle.** Let `Z` be a Galton–Watson process with offspring law `ν` and
extinction probability `q = ν.extinctionProb > 0`, and let `ν'` be the offspring law with masses
`ν' {k} = q ^ (k - 1) ν {k}`. Under the measure conditioned on the extinction of `Z`, `Z` is a
Galton–Watson process with offspring law `ν'`. -/
theorem IsGaltonWatson.cond_extinct [IsProbabilityMeasure ν'] (h : IsGaltonWatson ν Z μ)
    (hq : 0 < ν.extinctionProb)
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    IsGaltonWatson ν' Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have h' := (isGaltonWatson_iff.1 h).cond (s := {x : ℕ → ℕ | ∃ n, x n = 0}) (by measurability)
  rw [cond_markovChainLaw_gwKernel_exists_eq_zero hq hν' 1] at h'
  rw [isGaltonWatson_iff]
  exact h'

/-- **The duality principle for Poisson offspring.** A Galton–Watson process with Poisson offspring
of mean `c`, conditioned on its extinction, is a Galton–Watson process with Poisson offspring of
mean `c q`, where `q` is its extinction probability. -/
theorem IsGaltonWatson.cond_extinct_poissonMeasure {c : ℝ≥0}
    (h : IsGaltonWatson (poissonMeasure c) Z μ) :
    IsGaltonWatson (poissonMeasure (c * (poissonMeasure c).extinctionProb.toNNReal)) Z
      μ[|{ω | ∃ n, Z n ω = 0}] := by
  set q := (poissonMeasure c).extinctionProb
  have hfix : Real.exp (c * (q - 1)) = q := exp_mul_extinctionProb_poissonMeasure_sub_one c
  have hq : 0 < q := extinctionProb_poissonMeasure_pos c
  -- the dual law is the tilt of the Poisson law by `exp (t k) = q ^ k`, where `t = c (q - 1)`
  set t : ℝ := c * (q - 1)
  have hexp (k : ℕ) : Real.exp (t * k) = q ^ k := by rw [Real.exp_mul_natCast, hfix]
  have hZ : ∫ k, Real.exp (t * k) ∂poissonMeasure c = q := by
    simp_rw [hexp]
    simpa only [pgf_def, id] using pgf_extinctionProb (ν := poissonMeasure c)
  have hdual : poissonMeasure (c * q.toNNReal) = (poissonMeasure c).tilted fun k => t * k := by
    rw [poissonMeasure_tilted_mul, hfix]
  refine h.cond_extinct hq fun k => ?_
  -- the mass of `k` under the tilted law
  have hmass : (poissonMeasure (c * q.toNNReal)) {k} =
      ENNReal.ofReal (q ^ ((k : ℤ) - 1)) * poissonMeasure c {k} := by
    rw [hdual, TauCeti.tilted_singleton, hZ, hexp, ← zpow_natCast_sub_one₀ hq.ne' k]
  rw [measureReal_def, hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_nonneg hq.le _),
    ← measureReal_def]

/-- **The dual of binary splitting.** For `1 / 2 ≤ a < 1`, binary splitting with probability `a`,
conditioned to die out, is binary splitting with probability `1 - a`. For `a = 1` the process almost
surely never dies out, and the conditioned measure is `0`. -/
theorem IsGaltonWatson.cond_extinct_bernoulliMeasure_two_zero {a : unitInterval}
    (ha : 1 / 2 ≤ (a : ℝ)) (ha1 : a ≠ 1) (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ) :
    IsGaltonWatson (bernoulliMeasure 2 0 (unitInterval.symm a)) Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have hq := extinctionProb_bernoulliMeasure_two_zero_of_half_le ha
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1' : (0 : ℝ) < 1 - a := by grind
  refine h.cond_extinct (hq ▸ div_pos ha1' ha0) fun k => ?_
  rw [hq]
  obtain rfl | rfl | hk : k = 0 ∨ k = 2 ∨ (k ≠ 0 ∧ k ≠ 2) := by omega
  · simp [field]
  · norm_num [field]
  · simp [hk.1.symm, hk.2.symm]

end MeasureTheory.Measure
