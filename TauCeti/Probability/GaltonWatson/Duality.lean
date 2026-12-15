/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.TiltedLaw
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.SizeBias
import TauCeti.Probability.HasLaw
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# The duality principle for Galton–Watson processes

Let `ν` be an offspring law with extinction probability `q = ν.extinctionProb > 0`. The
*duality principle* says that a Galton–Watson process with offspring law `ν`, conditioned to die
out, is again a Galton–Watson process, whose offspring law `ν'` has masses

  `ν'{k} = q ^ (k - 1) ν{k}`,

where the exponent `k - 1` is an integer, so that `ν'{0} = ν{0} / q`. These masses add up to
`f(q) / q = 1`, where `f` is the generating function of `ν`, so `ν'` is a probability measure; it
is the tilted law `tiltedLaw (fun k => ν {k}) q` of the masses of `ν`. For a supercritical law
(`q < 1`) the dual law is subcritical, and it describes the families of a supercritical process
that die out. For example, for the Poisson law `Poisson(c)` with a fixed `c > 1`, the dual law is
the subcritical Poisson law `Poisson(c q)`. It is the branching-process approximation, in the limit
`n → ∞`, of the exploration of the component of a vertex outside the giant component of the
Erdős–Rényi graph `G(n, c / n)`. That limit statement about random graphs is not proved here.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_cond_extinct`: the path law of the chain started
  from `j` individuals, conditioned on extinction, is the path law of the chain with offspring
  law `ν'` started from `j` individuals.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`: **the duality principle**, for a
  Galton–Watson process `Z` on an arbitrary probability space.
* `TauCeti.Probability.isProbabilityMeasure_tiltedLaw_extinctionProb` and
  `TauCeti.Probability.tiltedLaw_extinctionProb_singleton`: the dual law exists, as the
  tilted law of the masses of `ν` at `q`.
* `TauCeti.Probability.tiltedLaw_extinctionProb_poissonMeasure` and
  `TauCeti.Probability.mul_extinctionProb_poissonMeasure_mem_Ioo`: the dual of `Poisson(c)` is
  `Poisson(c q)`, and `0 < c q < 1` for `c > 1`; with the duality principle,
  `MeasureTheory.Measure.IsGaltonWatson.cond_extinct_poissonMeasure`.

## Implementation notes

The proof compares the cylinder masses of the generation sizes. For the chain started from `j`
individuals, the cylinder of a path `w 0, …, w n` with `w 0 = j` has mass
`∏ ν^{*w i}{w (i + 1)}`, and by the Markov property at time `n`
(`MeasureTheory.Measure.markovChainLaw_gwKernel_setOf_forall_eq_inter_exists_eq_zero`) the paths
that follow it and then die out have mass `∏ ν^{*w i}{w (i + 1)} · q ^ (w n)`: the `w n`
individuals of generation `n` start independent families that each die out with probability `q`.
Tilting commutes with convolution powers
(`MeasureTheory.Measure.pow_mul_convolutionPower_singleton`), so
`q ^ a ν'^{*a}{b} = q ^ b ν^{*a}{b}`, and the product of these factors telescopes
(`TauCeti.mul_prod_univ_eq_prod_univ_mul`) to `q ^ j ∏ ν'^{*w i}{w (i + 1)}`. Dividing by the
extinction probability `q ^ j` gives the cylinder masses of the chain with offspring law `ν'`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), Theorem 3.7.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.1.8.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

/-- The weight `t ^ (k - 1)`, with an integer exponent, as a quotient in `ℝ≥0∞`. -/
private theorem ofReal_zpow_natCast_sub_one {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ENNReal.ofReal (t ^ ((k : ℤ) - 1)) = ENNReal.ofReal t ^ k / ENNReal.ofReal t := by
  rw [zpow_natCast_sub_one₀ ht.ne', ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_pow ht.le]

namespace MeasureTheory.Measure

/-- **The duality principle, on path space.** Let `q = ν.extinctionProb > 0` and let `ν'` be a
probability measure with masses `ν'{k} = q ^ (k - 1) ν{k}`, with an integer exponent, so that
`ν'{0} = ν{0} / q`. Then the path law of the Galton–Watson chain with offspring law `ν` started
from `j` individuals, conditioned on extinction, is the path law of the chain with offspring law
`ν'` started from `j` individuals. -/
theorem markovChainLaw_gwKernel_cond_extinct (ν : Measure ℕ) [IsProbabilityMeasure ν] (j : ℕ)
    (hq : 0 < ν.extinctionProb) {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν' {k} = ν {k} * ENNReal.ofReal (ν.extinctionProb ^ ((k : ℤ) - 1))) :
    (markovChainLaw (dirac j) ν.gwKernel)[|{x | ∃ n, x n = 0}] =
      markovChainLaw (dirac j) ν'.gwKernel := by
  set P := markovChainLaw (dirac j) ν.gwKernel
  set Q := ENNReal.ofReal ν.extinctionProb
  have hQj : Q ^ j ≠ 0 := pow_ne_zero _ (by simpa [Q] using hq)
  -- the masses of `ν'` in multiplicative form, `q ν'{k} = q ^ k ν{k}`
  have hmass (k : ℕ) : Q * ν' {k} = Q ^ k * ν {k} := by
    calc Q * ν' {k} = Q * (ν {k} * (Q ^ k / Q)) := by rw [hν', ofReal_zpow_natCast_sub_one hq]
      _ = ν {k} * (Q * (Q ^ k / Q)) := mul_left_comm _ _ _
      _ = ν {k} * Q ^ k := by
        rw [ENNReal.mul_div_cancel (by simpa [Q] using hq) ENNReal.ofReal_ne_top]
      _ = Q ^ k * ν {k} := mul_comm _ _
  -- the transition weights of the two chains along a path telescope
  have htele (n : ℕ) (w : Fin (n + 1) → ℕ) :
      Q ^ w 0 * ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} =
        (∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ}) * Q ^ w (Fin.last n) :=
    TauCeti.mul_prod_univ_eq_prod_univ_mul (u := fun i => Q ^ w i) fun i => by
      simp only [gwKernel_apply]
      exact (pow_mul_convolutionPower_singleton ν hmass _ _).trans (mul_comm _ _)
  have hext : P {x | ∃ n, x n = 0} = Q ^ j := markovChainLaw_dirac_gwKernel_exists_eq_zero ν j
  have hcoord (ρ : Measure (ℕ → ℕ)) (i : ℕ) : AEMeasurable (fun x : ℕ → ℕ => x i) ρ :=
    (measurable_pi_apply i).aemeasurable
  -- the cylinder masses of the unconditioned chain
  have hcyl (n : ℕ) (w : Fin (n + 1) → ℕ) : P {x | ∀ i : Fin (n + 1), x i = w i} =
      dirac j {w 0} * ∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ} := by
    rw [← prefixLaw_singleton_eq_measure (X := fun i (x : ℕ → ℕ) => x i) fun i => hcoord _ i,
      markovChainLaw_prefixLaw_singleton]
  -- compare the cylinder masses
  have hlaw := (hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun i (x : ℕ → ℕ) => x i)
    (μ := P[|{x | ∃ n, x n = 0}]) (dirac j) ν'.gwKernel fun i => hcoord _ i).2 fun n w => ?_
  · simpa using hlaw.map_eq
  calc prefixLaw P[|{x | ∃ n, x n = 0}] (fun i x => x i) (n + 1) {w}
      = (Q ^ j)⁻¹ * P ({x | ∀ i : Fin (n + 1), x i = w i} ∩ {x | ∃ m, x m = 0}) := by
        rw [prefixLaw_singleton_eq_measure fun i => hcoord _ i, cond_apply (by measurability),
          hext, inter_comm]
    _ = (Q ^ j)⁻¹ * (dirac j {w 0} *
          ((∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ}) * Q ^ w (Fin.last n))) := by
        rw [markovChainLaw_gwKernel_setOf_forall_eq_inter_exists_eq_zero, hcyl, mul_assoc]
    _ = dirac j {w 0} * ((Q ^ j)⁻¹ * Q ^ w 0) *
          ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} := by
        rw [← htele]
        ring
    _ = dirac j {w 0} * ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} := by
        by_cases hw : w 0 = j
        · rw [hw, ENNReal.inv_mul_cancel hQj (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), mul_one]
        · simp [dirac_apply', Ne.symm hw]

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]
variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **The duality principle.** Let `Z` be a Galton–Watson process with offspring law `ν` and
extinction probability `q = ν.extinctionProb > 0`, and let `ν'` be a probability measure with
masses `ν'{k} = q ^ (k - 1) ν{k}`, with an integer exponent, so that `ν'{0} = ν{0} / q`. Then,
under `μ` conditioned on extinction, `Z` is a Galton–Watson process with offspring law `ν'`.

The hypothesis `q > 0` is needed: if `q = 0`, the conditioning event is null and the conditioned
measure is `0`. For `q > 0` such a `ν'` exists: the tilted law of the masses of `ν` at `q`
(`TauCeti.Probability.isProbabilityMeasure_tiltedLaw_extinctionProb`,
`TauCeti.Probability.tiltedLaw_extinctionProb_singleton`). If `q = 1`, then `ν' = ν`. -/
theorem IsGaltonWatson.cond_extinct (h : IsGaltonWatson ν Z μ) (hq : 0 < ν.extinctionProb)
    {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν' {k} = ν {k} * ENNReal.ofReal (ν.extinctionProb ^ ((k : ℤ) - 1))) :
    IsGaltonWatson ν' Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have hext : MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by measurability
  have hcond := (isGaltonWatson_iff.1 h).cond hext
  rw [markovChainLaw_gwKernel_cond_extinct ν 1 hq hν'] at hcond
  exact isGaltonWatson_iff.2 (by simpa only [preimage_ofPred_eq] using hcond)

end MeasureTheory.Measure

/-! ### The dual offspring law -/

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- **The dual offspring law is a probability measure.** If the extinction probability `q` is
positive, the tilted law of the masses of `ν` at `q`, with masses `q ^ (k - 1) ν{k}` (an integer
exponent, so the mass at `0` is `ν{0} / q`), is a probability measure. -/
theorem isProbabilityMeasure_tiltedLaw_extinctionProb (hq : 0 < ν.extinctionProb) :
    IsProbabilityMeasure (tiltedLaw (fun k => ν {k}) (ENNReal.ofReal ν.extinctionProb)) :=
  isProbabilityMeasure_tiltedLaw _
    (by rw [ν.tsum_mul_ofReal_extinctionProb_pow]; simpa using hq)
    (by rw [ν.tsum_mul_ofReal_extinctionProb_pow]; exact ENNReal.ofReal_ne_top)

/-- **The masses of the dual offspring law.** If the extinction probability `q` is positive, the
tilted law of the masses of `ν` at `q` has masses `q ^ (k - 1) ν{k}`, with an integer exponent (so
the mass at `0` is `ν{0} / q`), as required by the duality principle
`MeasureTheory.Measure.IsGaltonWatson.cond_extinct`. -/
theorem tiltedLaw_extinctionProb_singleton (hq : 0 < ν.extinctionProb) (k : ℕ) :
    tiltedLaw (fun k => ν {k}) (ENNReal.ofReal ν.extinctionProb) {k} =
      ν {k} * ENNReal.ofReal (ν.extinctionProb ^ ((k : ℤ) - 1)) := by
  rw [tiltedLaw_singleton, ν.tsum_mul_ofReal_extinctionProb_pow, ofReal_zpow_natCast_sub_one hq,
    mul_div_assoc]

/-! ### Poisson offspring -/

/-- A Galton–Watson process with Poisson offspring dies out with positive probability. -/
theorem extinctionProb_poissonMeasure_pos (c : ℝ≥0) : 0 < (poissonMeasure c).extinctionProb := by
  rw [← Measure.pgf_extinctionProb, pgf_poissonMeasure]
  exact Real.exp_pos _

/-- **The dual of a Poisson law is Poisson.** If `q` is the extinction probability for the
offspring law `Poisson(c)`, the dual offspring law is `Poisson(c q)`. -/
theorem tiltedLaw_extinctionProb_poissonMeasure (c : ℝ≥0) :
    tiltedLaw (fun k => poissonMeasure c {k})
        (ENNReal.ofReal (poissonMeasure c).extinctionProb) =
      poissonMeasure (c * (poissonMeasure c).extinctionProb.toNNReal) :=
  tiltedLaw_poissonMeasure c _

/-- **The dual of a supercritical Poisson law is subcritical.** If `c > 1` and `q` is the
extinction probability for the offspring law `Poisson(c)`, the rate `c q` of the dual law lies
strictly between `0` and `1`. -/
theorem mul_extinctionProb_poissonMeasure_mem_Ioo {c : ℝ≥0} (hc : 1 < c) :
    c * (poissonMeasure c).extinctionProb.toNNReal ∈ Ioo 0 1 := by
  set q := (poissonMeasure c).extinctionProb with hq
  have hq0 : 0 < q := extinctionProb_poissonMeasure_pos c
  have hq1 : q < 1 := by
    refine Measure.extinctionProb_le_one.lt_of_ne fun h => hc.not_ge ?_
    have hmean := (Measure.extinctionProb_eq_one_iff.1 h).1
    rwa [Measure.offspringMean_def, lintegral_natCast_poissonMeasure, ENNReal.coe_le_one_iff]
      at hmean
  refine ⟨mul_pos (zero_lt_one.trans hc) (Real.toNNReal_pos.2 hq0), ?_⟩
  -- `q = e^(c (q - 1))`, so `q⁻¹ = e^(c (1 - q)) > 1 + c (1 - q)`
  have hfix : Real.exp (c * (q - 1)) = q := by
    rw [← pgf_poissonMeasure, hq, Measure.pgf_extinctionProb]
  have hc0 : (0 : ℝ) < c := NNReal.coe_pos.2 (zero_lt_one.trans hc)
  have hexp : c * (1 - q) + 1 < q⁻¹ := by
    rw [← hfix, ← Real.exp_neg, hfix, ← mul_neg, neg_sub]
    exact Real.add_one_lt_exp (mul_pos hc0 (sub_pos.2 hq1)).ne'
  have hmul : q * (c * (1 - q) + 1) < 1 := by
    simpa [hq0.ne'] using mul_lt_mul_of_pos_left hexp hq0
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hq0.le, NNReal.coe_one]
  exact lt_of_mul_lt_mul_right (by linarith) (sub_pos.2 hq1).le

end TauCeti.Probability

/-- **The duality principle for Poisson offspring.** A Galton–Watson process with offspring law
`Poisson(c)`, conditioned to die out, is a Galton–Watson process with offspring law
`Poisson(c q)`, where `q` is the extinction probability. For `c > 1` this law is subcritical
(`TauCeti.Probability.mul_extinctionProb_poissonMeasure_mem_Ioo`). -/
theorem MeasureTheory.Measure.IsGaltonWatson.cond_extinct_poissonMeasure {Ω : Type*}
    [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω} {c : ℝ≥0}
    (h : IsGaltonWatson (poissonMeasure c) Z μ) :
    IsGaltonWatson (poissonMeasure (c * (poissonMeasure c).extinctionProb.toNNReal)) Z
      μ[|{ω | ∃ n, Z n ω = 0}] :=
  h.cond_extinct (extinctionProb_poissonMeasure_pos c) fun k => by
    rw [← tiltedLaw_extinctionProb_poissonMeasure,
      tiltedLaw_extinctionProb_singleton (extinctionProb_poissonMeasure_pos c)]
