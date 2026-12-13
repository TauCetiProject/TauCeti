/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Nat
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.TiltedLaw
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# The duality principle for Galton–Watson processes

Let `ν` be an offspring law with extinction probability `q = ν.extinctionProb > 0`. The
*duality principle* says that a Galton–Watson process with offspring law `ν`, conditioned to die
out, is again a Galton–Watson process, whose offspring law `ν'` has masses

  `ν'{k} = q ^ (k - 1) ν{k}`.

These masses add up to `f(q) / q = 1`, where `f` is the generating function of `ν`, so `ν'` is a
probability measure; it is the tilted law `tiltedLaw (fun k => ν {k}) q` of the masses of `ν`. For
a supercritical law (`q < 1`) the dual law is subcritical, and it describes the finite families
of a supercritical process, for instance the small clusters of a supercritical random graph.

## Main results

* `MeasureTheory.Measure.markovChainLaw_gwKernel_setOf_forall_eq_inter_exists_eq_zero`: the chain
  follows a finite path `w 0, …, w n` and then dies out with probability
  `P(w 0, …, w n) q ^ (w n)`.
* `MeasureTheory.Measure.markovChainLaw_gwKernel_cond_extinct`: the path law of the chain started
  from one individual, conditioned on extinction, is the path law of the chain with offspring
  law `ν'`.
* `MeasureTheory.Measure.IsGaltonWatson.cond_extinct`: **the duality principle**, for a
  Galton–Watson process `Z` on an arbitrary probability space.
* `MeasureTheory.Measure.isProbabilityMeasure_tiltedLaw_extinctionProb` and
  `MeasureTheory.Measure.tiltedLaw_extinctionProb_real_singleton`: the dual law exists, as the
  tilted law of the masses of `ν` at `q`.

## Implementation notes

The proof works with the cylinder probabilities of the generation sizes. By the Markov property at
time `n`, and because the `w n` individuals of generation `n` start independent families that
each die out with probability `q`, the probability of following `w 0, …, w n` and then dying out
is `∏ ν^{*w i}{w (i + 1)} · q ^ (w n)`. Tilting commutes with convolution powers
(`MeasureTheory.Measure.pow_mul_convolutionPower_singleton`), so
`ν'^{*a}{b} = q ^ (b - a) ν^{*a}{b}`, and with `w 0 = 1` the product of these factors telescopes
to `q ∏ ν'^{*w i}{w (i + 1)}`. Dividing by the extinction probability `q` gives the cylinder
probabilities of the chain with offspring law `ν'`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University Press
  (2017), Theorem 3.7.
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press (2007), Theorem 2.1.8.
-/

public section

noncomputable section

open Filter Set ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace MeasureTheory.Measure

variable {ν : Measure ℕ} [IsProbabilityMeasure ν]

/-- The extinction event on path space, the paths that reach `0`, is measurable: it is the event
that the coordinate process enters `{0}`. -/
private theorem measurableSet_setOf_exists_eq_zero :
    MeasurableSet {x : ℕ → ℕ | ∃ n, x n = 0} := by
  simpa only [ne_eq, Function.hittingAfter_eq_top_iff, zero_le, forall_const,
    Set.mem_singleton_iff, not_forall, not_not] using
    measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton (0 : ℕ)) 0

/-- Since `0` is absorbing, almost every path of a Galton–Watson chain reaches `0` exactly when the
path seen from time `n` does. -/
private theorem setOf_exists_eq_zero_ae_eq_preimage_shift_iterate (ρ : Measure ℕ) (n : ℕ) :
    {x : ℕ → ℕ | ∃ m, x m = 0} =ᵐ[markovChainLaw ρ ν.gwKernel]
      (shift ℕ)^[n] ⁻¹' {x | ∃ m, x m = 0} := by
  filter_upwards [ae_markovChainLaw_gwKernel_eq_zero_of_le ρ] with x hx
  simp only [preimage_ofPred_eq, shift_iterate_apply]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, hx m (m + n) (by omega) hm⟩, fun ⟨m, hm⟩ => ⟨m + n, hm⟩⟩

/-- **Extinction after a finite path.** For a Galton–Watson chain with a finite initial law, the
probability of following the finite path `w 0, …, w n` and then dying out is the probability of
the path times `q ^ (w n)`, where `q` is the extinction probability: the `w n` individuals of
generation `n` start independent families, each of which dies out with probability `q`. -/
theorem markovChainLaw_gwKernel_setOf_forall_eq_inter_exists_eq_zero (ρ : Measure ℕ)
    [IsFiniteMeasure ρ] (n : ℕ) (w : Fin (n + 1) → ℕ) :
    markovChainLaw ρ ν.gwKernel ({x | ∀ i : Fin (n + 1), x i = w i} ∩ {x | ∃ m, x m = 0}) =
      markovChainLaw ρ ν.gwKernel {x | ∀ i : Fin (n + 1), x i = w i} *
        ENNReal.ofReal ν.extinctionProb ^ w (Fin.last n) := by
  have hpre : Measurable fun x : ℕ → ℕ => fun i : Fin (n + 1) => x i.val := by fun_prop
  have hC : {x : ℕ → ℕ | ∀ i : Fin (n + 1), x i = w i} =
      (fun x (i : Fin (n + 1)) => x i.val) ⁻¹' {w} := by
    ext x
    simp [funext_iff]
  rw [measure_congr (EventuallyEqSet.rfl.inter
      (setOf_exists_eq_zero_ae_eq_preimage_shift_iterate ρ n)),
    hC, ← mk_preimage_prod, ← map_apply (hpre.prodMk (measurable_shift_iterate n))
      ((measurableSet_singleton w).prod measurableSet_setOf_exists_eq_zero),
    markovChainLaw_map_prefix_shift_iterate_eq_compProd,
    compProd_apply_prod (measurableSet_singleton w) measurableSet_setOf_exists_eq_zero,
    lintegral_singleton, Kernel.comap_apply, Kernel.markovChainKernel_apply,
    ← map_apply hpre (measurableSet_singleton w), ← ofReal_measureReal,
    measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero,
    ENNReal.ofReal_pow extinctionProb_nonneg, mul_comm]

omit [IsProbabilityMeasure ν] in
/-- The transition weights of the tilted chain telescope along a finite path: if
`t ν'{k} = t ^ k ν{k}` for every `k`, then
`t ^ (w 0) ∏ ν'^{*w i}{w (i + 1)} = ∏ ν^{*w i}{w (i + 1)} · t ^ (w n)`. -/
private theorem pow_mul_prod_gwKernel_singleton [SFinite ν] {ν' : Measure ℕ} [SFinite ν']
    {t : ℝ≥0∞} (h : ∀ k, t * ν' {k} = t ^ k * ν {k}) (n : ℕ) (w : Fin (n + 1) → ℕ) :
    t ^ w 0 * ∏ i : Fin n, ν'.gwKernel (w i.castSucc) {w i.succ} =
      (∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ}) * t ^ w (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (Fin.init w)
    simp only [Fin.init, Fin.castSucc_zero, gwKernel_apply] at ih'
    simp only [Fin.prod_univ_castSucc, Fin.succ_castSucc, gwKernel_apply]
    rw [← mul_assoc, ih', mul_assoc, pow_mul_convolutionPower_singleton h, Fin.succ_last]
    ring

/-- **The duality principle, on path space.** Let `q = ν.extinctionProb > 0` and let `ν'` be a
probability measure with masses `ν'{k} = q ^ (k - 1) ν{k}`. Then the path law of the Galton–Watson
chain with offspring law `ν` started from one individual, conditioned on extinction, is the path
law of the chain with offspring law `ν'`. -/
theorem markovChainLaw_gwKernel_cond_extinct (hq : 0 < ν.extinctionProb) {ν' : Measure ℕ}
    [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    (markovChainLaw (dirac 1) ν.gwKernel)[|{x | ∃ n, x n = 0}] =
      markovChainLaw (dirac 1) ν'.gwKernel := by
  set q := ν.extinctionProb
  have hQ0 : ENNReal.ofReal q ≠ 0 := by simpa using hq
  -- the masses of `ν'` in multiplicative form, `q ν'{k} = q ^ k ν{k}`
  have hmass (k : ℕ) : ENNReal.ofReal q * ν' {k} = ENNReal.ofReal q ^ k * ν {k} := by
    rw [← ofReal_measureReal, ← ofReal_measureReal (μ := ν), ← ENNReal.ofReal_pow hq.le,
      ← ENNReal.ofReal_mul hq.le, ← ENNReal.ofReal_mul (by positivity), hν', ← mul_assoc,
      ← zpow_one_add₀ hq.ne', add_sub_cancel, zpow_natCast]
  have hPA : markovChainLaw (dirac 1) ν.gwKernel {x | ∃ n, x n = 0} = ENNReal.ofReal q := by
    rw [← ofReal_measureReal, measureReal_markovChainLaw_dirac_gwKernel_exists_eq_zero, pow_one]
  have hcoord (ρ : Measure (ℕ → ℕ)) (i : ℕ) : AEMeasurable (fun x : ℕ → ℕ => x i) ρ :=
    (measurable_pi_apply i).aemeasurable
  -- compare the cylinder probabilities
  have hlaw := (hasLaw_markovChainLaw_iff_prefixLaw_singleton (X := fun i (x : ℕ → ℕ) => x i)
    (μ := (markovChainLaw (dirac 1) ν.gwKernel)[|{x | ∃ n, x n = 0}]) (dirac 1) ν'.gwKernel
    fun i => hcoord _ i).2 fun n w => ?_
  · simpa using hlaw.map_eq
  rw [prefixLaw_singleton_eq_measure fun i => hcoord _ i, cond_apply
      measurableSet_setOf_exists_eq_zero, hPA, inter_comm,
    markovChainLaw_gwKernel_setOf_forall_eq_inter_exists_eq_zero,
    ← prefixLaw_singleton_eq_measure (X := fun i (x : ℕ → ℕ) => x i) fun i => hcoord _ i,
    markovChainLaw_prefixLaw_singleton]
  by_cases hw : w 0 = 1
  · rw [hw, dirac_apply_of_mem (mem_singleton 1), one_mul, one_mul,
      ← pow_mul_prod_gwKernel_singleton hmass, hw, pow_one, ← mul_assoc,
      ENNReal.inv_mul_cancel hQ0 ENNReal.ofReal_ne_top, one_mul]
  · simp [dirac_apply', Ne.symm hw]

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- **The duality principle.** Let `Z` be a Galton–Watson process with offspring law `ν` and
extinction probability `q = ν.extinctionProb > 0`, and let `ν'` be a probability measure with
masses `ν'{k} = q ^ (k - 1) ν{k}`. Then, under `μ` conditioned on extinction, `Z` is a
Galton–Watson process with offspring law `ν'`.

The hypothesis `q > 0` is needed: if `q = 0`, the conditioning event is null and the conditioned
measure is `0`. For `q > 0` such a `ν'` exists: the tilted law of the masses of `ν` at `q`
(`MeasureTheory.Measure.isProbabilityMeasure_tiltedLaw_extinctionProb`,
`MeasureTheory.Measure.tiltedLaw_extinctionProb_real_singleton`). If `q = 1`, then `ν' = ν`. -/
theorem IsGaltonWatson.cond_extinct (h : IsGaltonWatson ν Z μ) (hq : 0 < ν.extinctionProb)
    {ν' : Measure ℕ} [IsProbabilityMeasure ν']
    (hν' : ∀ k : ℕ, ν'.real {k} = ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k}) :
    IsGaltonWatson ν' Z μ[|{ω | ∃ n, Z n ω = 0}] := by
  have hcond := (isGaltonWatson_iff.1 h).cond measurableSet_setOf_exists_eq_zero
  rw [markovChainLaw_gwKernel_cond_extinct hq hν'] at hcond
  exact isGaltonWatson_iff.2 hcond

/-! ### The dual offspring law -/

/-- The total mass `∑ ν{k} q ^ k` of the tilted masses at the extinction probability `q` is
`f(q) = q`, where `f` is the generating function of `ν`. -/
private theorem tsum_mul_ofReal_extinctionProb_pow :
    ∑' k, ν {k} * ENNReal.ofReal ν.extinctionProb ^ k = ENNReal.ofReal ν.extinctionProb := by
  have hq0 : 0 ≤ ν.extinctionProb := extinctionProb_nonneg
  have hsum := hasSum_pgf ν (abs_le.2 ⟨by linarith, extinctionProb_le_one⟩)
  rw [pgf_extinctionProb] at hsum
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
theorem tiltedLaw_extinctionProb_real_singleton (hq : 0 < ν.extinctionProb) (k : ℕ) :
    (tiltedLaw (fun k => ν {k}) (ENNReal.ofReal ν.extinctionProb)).real {k} =
      ν.extinctionProb ^ ((k : ℤ) - 1) * ν.real {k} := by
  rw [measureReal_def, tiltedLaw_singleton, tsum_mul_ofReal_extinctionProb_pow,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal extinctionProb_nonneg, ← measureReal_def, zpow_sub₀ hq.ne', zpow_one,
    zpow_natCast]
  ring

end MeasureTheory.Measure
