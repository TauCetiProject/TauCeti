/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.HasLaw
import TauCeti.Probability.MarkovChain.MarkovProperty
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
time `n`, the chain dies out after following a finite path `w₀, …, wₙ` with probability
`q ^ wₙ` (`MeasureTheory.Measure.markovChainLaw_gwKernel_inter_exists_eq_zero`), since the
descendants of `wₙ` individuals die out with probability `q ^ wₙ`. Exponential tilting commutes
with convolution powers (`MeasureTheory.Measure.pow_mul_convolutionPower_singleton`), so
`ν'^{*a} {b} = q ^ (b - a) ν^{*a} {b}`, and along a path started from one individual the factors
`q ^ (wᵢ₊₁ - wᵢ)` telescope to `q ^ (wₙ - 1)`, the factor that conditioning on extinction
produces.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_inter_exists_eq_zero`: the chain follows a
  finite path `w₀, …, wₙ` and then dies out with probability `P(w₀, …, wₙ) q ^ wₙ`.
* `MeasureTheory.Measure.cond_markovChainLaw_gwKernel_exists_eq_zero`: the path law of the chain
  started from one individual, conditioned on extinction, is the path law of the chain with
  offspring law `ν'`.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`: a Galton–Watson process with offspring law
  `ν`, under the measure conditioned on its extinction, is a Galton–Watson process with offspring
  law `ν'`.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_poissonMeasure`: conditioned on extinction, a
  process with Poisson offspring of mean `c` has Poisson offspring of mean `c q`.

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

/-- **The probability of dying out after a given history.** The Galton–Watson chain, from any
initial measure, follows a finite path `w₀, …, wₙ` and then dies out with probability
`P(X₀ = w₀, …, Xₙ = wₙ) q ^ wₙ`, where `q` is the extinction probability. -/
theorem markovChainLaw_gwKernel_inter_exists_eq_zero (ρ : Measure ℕ) (n : ℕ)
    (w : Fin (n + 1) → ℕ) :
    markovChainLaw ρ ν.gwKernel ({x | ∀ i : Fin (n + 1), x i = w i} ∩ {x | ∃ m, x m = 0}) =
      markovChainLaw ρ ν.gwKernel {x | ∀ i : Fin (n + 1), x i = w i} *
        ENNReal.ofReal (ν.extinctionProb ^ w (Fin.last n)) := by
  set H := (fun (x : ℕ → ℕ) (i : Fin (n + 1)) => x i.val) ⁻¹' {w}
  have hC : {x : ℕ → ℕ | ∀ i : Fin (n + 1), x i = w i} = H := by
    ext x
    simp [H, funext_iff]
  have hH : MeasurableSet H := measurableSet_singleton w |>.preimage (by fun_prop)
  have hE : MeasurableSet {x : ℕ → ℕ | ∃ m, x m = 0} := by measurability
  -- it suffices to treat a chain started at a single state `a`
  rw [hC, markovChainLaw_eq_comp, bind_apply (hH.inter hE) (Kernel.aemeasurable _),
    bind_apply hH (Kernel.aemeasurable _), ← lintegral_mul_const _ (Kernel.measurable_coe _ hH)]
  refine lintegral_congr fun a => ?_
  rw [Kernel.markovChainKernel_apply]
  set P := markovChainLaw (dirac a) ν.gwKernel
  have hHn : ∀ x ∈ H, x n = w (Fin.last n) := fun x hx => by
    simpa using congrFun (mem_singleton_iff.1 (mem_preimage.1 hx)) (Fin.last n)
  -- `0` is absorbing, so up to a null set a path dies out exactly when it dies out after time `n`
  have hae : {x : ℕ → ℕ | ∃ m, x m = 0} =ᵐ[P] (shift ℕ)^[n] ⁻¹' {x | ∃ m, x m = 0} := by
    filter_upwards [Kernel.ae_markovChainLaw_eq_of_le gwKernel_zero (dirac a)] with x hx
    simp only [mem_ofPred_eq, mem_preimage, shift_iterate_apply]
    refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ⟨m + n, hm⟩⟩
    rcases le_total m n with hmn | hnm
    · exact ⟨0, by simpa using hx m n hmn hm⟩
    · exact ⟨m - n, by rwa [Nat.sub_add_cancel hnm]⟩
  -- on the history event `H`, the state at time `n` is `wₙ`
  have hmap : (P.restrict H).map (fun x => x n) = P H • dirac (w (Fin.last n)) := by
    ext s hs
    rw [map_apply (measurable_pi_apply n) hs, restrict_apply (measurable_pi_apply n hs),
      smul_apply, dirac_apply' _ hs, smul_eq_mul]
    by_cases hw : w (Fin.last n) ∈ s
    · rw [indicator_of_mem hw, Pi.one_apply, mul_one,
        inter_eq_right.2 fun x hx => by simpa [hHn x hx]]
    · rw [indicator_of_notMem hw, mul_zero, ← measure_empty (μ := P)]
      exact congrArg P (eq_empty_of_forall_notMem fun x hx => hw (hHn x hx.2 ▸ hx.1))
  rw [measure_congr (Filter.EventuallyEqSet.rfl.inter hae), inter_comm,
    ← restrict_apply (hE.preimage (measurable_shift_iterate n)),
    ← map_apply (measurable_shift_iterate n) hE,
    markovChainLaw_restrict_map_shift_iterate _ ν.gwKernel n (measurableSet_singleton w), hmap,
    markovChainLaw_eq_comp, comp_smul, ← markovChainLaw_eq_comp, smul_apply, smul_eq_mul,
    ← ofReal_measureReal (μ := markovChainLaw (dirac (w (Fin.last n))) ν.gwKernel),
    measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero]

/-- The masses `ν' {k} = q ^ (k - 1) ν {k}`, in the form `q ν' {k} = q ^ k ν {k}` in `ℝ≥0∞`. -/
private theorem ofReal_mul_measure_singleton [IsProbabilityMeasure ν'] (hq : 0 < ν.extinctionProb)
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) (k : ℕ) :
    ENNReal.ofReal ν.extinctionProb * ν' {k} = ENNReal.ofReal ν.extinctionProb ^ k * ν {k} := by
  rw [← ofReal_measureReal (μ := ν'), ← ofReal_measureReal (μ := ν), hν',
    ← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul hq.le,
    ← ENNReal.ofReal_mul (pow_nonneg hq.le k), ← mul_assoc, ← zpow_one_add₀ hq.ne',
    show (1 : ℤ) + (k - 1) = k by ring, zpow_natCast]

omit [IsProbabilityMeasure ν] in
/-- Along a finite path started from one individual, the transition masses of the dual chain are
those of the original chain times `c ^ (wₙ - 1)`, by telescoping the tilting factors of
`pow_mul_convolutionPower_singleton`. -/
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
with offspring law `ν` started from one individual, conditioned on extinction, is the path law of
the chain with offspring law `ν'` started from one individual. -/
theorem cond_markovChainLaw_gwKernel_exists_eq_zero [IsProbabilityMeasure ν']
    (hq : 0 < ν.extinctionProb)
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    (markovChainLaw (dirac 1) ν.gwKernel)[|{x | ∃ n, x n = 0}] =
      markovChainLaw (dirac 1) ν'.gwKernel := by
  set c := ENNReal.ofReal ν.extinctionProb with hc
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hconv : ∀ a b, c ^ a * ν'.gwKernel a {b} = c ^ b * ν.gwKernel a {b} := fun a b => by
    simpa only [gwKernel_apply] using
      pow_mul_convolutionPower_singleton (ofReal_mul_measure_singleton hq hν') a b
  set P := markovChainLaw (dirac 1) ν.gwKernel
  have hPE : P {x | ∃ n, x n = 0} = c := by
    rw [← ofReal_measureReal, ← extinctionProb_def]
  have hX : ∀ i, AEMeasurable (fun x : ℕ → ℕ => x i) (P[|{x | ∃ n, x n = 0}]) := fun i =>
    (measurable_pi_apply i).aemeasurable
  have hpath (n : ℕ) (w : Fin (n + 1) → ℕ) : P {x | ∀ i : Fin (n + 1), x i = w i} =
      dirac 1 {w 0} * ∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ} := by
    rw [← markovChainLaw_prefixLaw_singleton,
      prefixLaw_singleton_eq_measure fun i => (measurable_pi_apply _).aemeasurable]
  -- the conditioned measure has the path masses of the dual chain
  refine ((hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun i (x : ℕ → ℕ) => x i)
    (dirac 1) ν'.gwKernel hX).2 fun n w => ?_).map_eq.symm.trans map_id' |>.symm
  rw [prefixLaw_singleton_eq_measure fun i => hX i, cond_apply (by measurability), hPE,
    inter_comm, markovChainLaw_gwKernel_inter_exists_eq_zero, hpath, ENNReal.ofReal_pow hq.le, ← hc]
  by_cases hw : w 0 = 1
  · have h := pow_mul_prod_gwKernel hconv n w
    rw [hw, pow_one] at h
    rw [hw, dirac_apply_of_mem (mem_singleton 1), one_mul, one_mul, mul_comm _ (c ^ _), ← h,
      ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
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
  rw [cond_markovChainLaw_gwKernel_exists_eq_zero hq hν'] at h'
  rw [isGaltonWatson_iff]
  exact h'

/-- **The duality principle for Poisson offspring.** A Galton–Watson process with Poisson offspring
of mean `c`, conditioned on its extinction, is a Galton–Watson process with Poisson offspring of
mean `c q`, where `q` is its extinction probability. For `c > 1` the dual mean `c q` is less than
`1`. -/
theorem IsGaltonWatson.cond_extinct_poissonMeasure {c : ℝ≥0}
    (h : IsGaltonWatson (poissonMeasure c) Z μ) :
    IsGaltonWatson (poissonMeasure (c * (poissonMeasure c).extinctionProb.toNNReal)) Z
      μ[|{ω | ∃ n, Z n ω = 0}] := by
  set q := (poissonMeasure c).extinctionProb
  -- `q` is a fixed point of the generating function `s ↦ exp (c (s - 1))`
  have hfix : Real.exp (c * (q - 1)) = q := by
    rw [← pgf_poissonMeasure]
    exact pgf_extinctionProb
  have hq : 0 < q := hfix ▸ Real.exp_pos _
  have hexp : Real.exp (-(c * q)) * q = Real.exp (-c) :=
    calc Real.exp (-(c * q)) * q = Real.exp (-(c * q)) * Real.exp (c * (q - 1)) := by rw [hfix]
      _ = Real.exp (-c) := by rw [← Real.exp_add]; ring_nf
  refine h.cond_extinct hq fun k => ?_
  rw [poissonMeasure_real_singleton, poissonMeasure_real_singleton, NNReal.coe_mul,
    Real.coe_toNNReal _ hq.le, zpow_sub_one₀ hq.ne', zpow_natCast, ← hexp]
  field_simp
  ring

end MeasureTheory.Measure
