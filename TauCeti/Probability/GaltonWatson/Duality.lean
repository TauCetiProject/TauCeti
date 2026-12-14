/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.TiltedLaw
public import TauCeti.Probability.HasLaw
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Group.Convolution.Nat

/-!
# The duality principle for Galton–Watson processes

Let `ν` be an offspring law with extinction probability `q = ν.extinctionProb > 0`. The
*duality principle* says that a Galton–Watson process with offspring law `ν`, conditioned to die
out, is again a Galton–Watson process, whose offspring law `ν'` has masses

  `ν'{k} = q ^ (k - 1) ν{k}`.

These masses add up to `f(q) / q = 1`, where `f` is the generating function of `ν`, so `ν'` is a
probability measure; it is the tilted law `tiltedLaw (fun k => ν {k}) q` of the masses of `ν`. For
a supercritical law (`q < 1`) the dual law is subcritical, and it describes the families of a
supercritical process that die out. Through the branching-process approximation of the
exploration of a component, this is the law that governs the small components of a supercritical
Erdős–Rényi random graph.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_cond_extinct`: the path law of the chain started
  from `j` individuals, conditioned on extinction, is the path law of the chain with offspring
  law `ν'` started from `j` individuals.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`: **the duality principle**, for a
  Galton–Watson process `Z` on an arbitrary probability space.
* `TauCeti.Probability.isProbabilityMeasure_tiltedLaw_extinctionProb` and
  `TauCeti.Probability.tiltedLaw_extinctionProb_real_singleton`: the dual law exists, as the
  tilted law of the masses of `ν` at `q`.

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
(`Fin.mul_prod_univ_eq_prod_univ_mul`) to `q ^ j ∏ ν'^{*w i}{w (i + 1)}`. Dividing by the
extinction probability `q ^ j` gives the cylinder masses of the chain with offspring law `ν'`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), Theorem 3.7.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.1.8.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-- With an integer exponent, `q * q ^ (k - 1) = q ^ k` for `q ≠ 0`. -/
private theorem mul_zpow_natCast_sub_one {q : ℝ} (hq : q ≠ 0) (k : ℕ) :
    q * q ^ ((k : ℤ) - 1) = q ^ k := by
  rw [← zpow_one_add₀ hq, add_sub_cancel, zpow_natCast]

namespace MeasureTheory.Measure

/-- **The duality principle, on path space.** Let `q = ν.extinctionProb > 0` and let `ν'` be a
probability measure with masses `ν'{k} = q ^ (k - 1) ν{k}`. Then the path law of the Galton–Watson
chain with offspring law `ν` started from `j` individuals, conditioned on extinction, is the path
law of the chain with offspring law `ν'` started from `j` individuals. -/
theorem markovChainLaw_gwKernel_cond_extinct (ν : Measure ℕ) [IsProbabilityMeasure ν] (j : ℕ)
    (hq : 0 < ν.extinctionProb) {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    (markovChainLaw (dirac j) ν.gwKernel)[|{x | ∃ n, x n = 0}] =
      markovChainLaw (dirac j) ν'.gwKernel := by
  set P := markovChainLaw (dirac j) ν.gwKernel
  set Q := ENNReal.ofReal ν.extinctionProb
  have hQj : Q ^ j ≠ 0 := pow_ne_zero _ (by simpa [Q] using hq)
  -- the masses of `ν'` in multiplicative form, `q ν'{k} = q ^ k ν{k}`
  have hmass (k : ℕ) : Q * ν' {k} = Q ^ k * ν {k} := by
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_pow hq.le,
      ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul (by positivity), hν', ← mul_assoc,
      mul_zpow_natCast_sub_one hq.ne']
  -- the transition weights of the two chains along a path telescope
  have htele (n : ℕ) (w : Fin (n + 1) → ℕ) :
      Q ^ w 0 * ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} =
        (∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ}) * Q ^ w (Fin.last n) :=
    Fin.mul_prod_univ_eq_prod_univ_mul (u := fun i => Q ^ w i) fun i => by
      simp only [gwKernel_apply]
      rw [pow_mul_convolutionPower_singleton ν hmass, mul_comm]
  have hext : P {x | ∃ n, x n = 0} = Q ^ j := by
    rw [← ofReal_measureReal, measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero,
      ENNReal.ofReal_pow hq.le]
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
masses `ν'{k} = q ^ (k - 1) ν{k}`. Then, under `μ` conditioned on extinction, `Z` is a
Galton–Watson process with offspring law `ν'`.

The hypothesis `q > 0` is needed: if `q = 0`, the conditioning event is null and the conditioned
measure is `0`. For `q > 0` such a `ν'` exists: the tilted law of the masses of `ν` at `q`
(`TauCeti.Probability.isProbabilityMeasure_tiltedLaw_extinctionProb`,
`TauCeti.Probability.tiltedLaw_extinctionProb_real_singleton`). If `q = 1`, then `ν' = ν`. -/
theorem IsGaltonWatson.cond_extinct (h : IsGaltonWatson ν Z μ) (hq : 0 < ν.extinctionProb)
    {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    IsGaltonWatson ν' Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have hcond := (isGaltonWatson_iff.1 h).cond
    (show MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} by measurability)
  rw [markovChainLaw_gwKernel_cond_extinct ν 1 hq hν'] at hcond
  exact isGaltonWatson_iff.2 (by simpa only [preimage_ofPred_eq] using hcond)

end MeasureTheory.Measure

/-! ### The dual offspring law -/

namespace TauCeti.Probability

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The total mass `∑ ν{k} q ^ k` of the tilted masses at the extinction probability `q` is
`f(q) = q`, where `f` is the generating function of `ν`. -/
private theorem tsum_mul_ofReal_extinctionProb_pow :
    ∑' k, ν {k} * ENNReal.ofReal ν.extinctionProb ^ k = ENNReal.ofReal ν.extinctionProb := by
  have hq0 : 0 ≤ ν.extinctionProb := Measure.extinctionProb_nonneg
  have hsum := hasSum_pgf ν (abs_le.2 ⟨by linarith, Measure.extinctionProb_le_one⟩)
  rw [Measure.pgf_extinctionProb] at hsum
  calc ∑' k, ν {k} * ENNReal.ofReal ν.extinctionProb ^ k
      = ∑' k, ENNReal.ofReal (ν.real {k} * ν.extinctionProb ^ k) := tsum_congr fun k => by
        rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ENNReal.ofReal_pow hq0]
    _ = ENNReal.ofReal (∑' k, ν.real {k} * ν.extinctionProb ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable).symm
    _ = ENNReal.ofReal ν.extinctionProb := by rw [hsum.tsum_eq]

/-- **The dual offspring law is a probability measure.** If the extinction probability `q` is
positive, the tilted law of the masses of `ν` at `q`, with masses `q ^ (k - 1) ν{k}`, is a
probability measure. -/
theorem isProbabilityMeasure_tiltedLaw_extinctionProb (hq : 0 < ν.extinctionProb) :
    IsProbabilityMeasure (tiltedLaw (fun k => ν {k}) (ENNReal.ofReal ν.extinctionProb)) :=
  isProbabilityMeasure_tiltedLaw _ (by rw [tsum_mul_ofReal_extinctionProb_pow]; simpa using hq)
    (by rw [tsum_mul_ofReal_extinctionProb_pow]; exact ENNReal.ofReal_ne_top)

/-- **The masses of the dual offspring law.** If the extinction probability `q` is positive, the
tilted law of the masses of `ν` at `q` has masses `q ^ (k - 1) ν{k}`, as required by the duality
principle `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`. -/
@[simp]
theorem tiltedLaw_extinctionProb_real_singleton (hq : 0 < ν.extinctionProb) (k : ℕ) :
    (tiltedLaw (fun k => ν {k}) (ENNReal.ofReal ν.extinctionProb)).real {k} =
      ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k} := by
  have hQ : (ENNReal.ofReal ν.extinctionProb).toReal = ν.extinctionProb :=
    ENNReal.toReal_ofReal Measure.extinctionProb_nonneg
  rw [measureReal_def, tiltedLaw_singleton, tsum_mul_ofReal_extinctionProb_pow,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, hQ, ← measureReal_def,
    div_eq_iff hq.ne', ← mul_zpow_natCast_sub_one hq.ne']
  ring

end TauCeti.Probability
