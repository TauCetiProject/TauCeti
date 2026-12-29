/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Weighted
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.Probability.GaltonWatson.Immigration
public import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.MarkovChain.Reachability
import TauCeti.Probability.Moments.Variance.SecondMoment

/-!
# Size-biased offspring sums and the size-biased Galton–Watson process

For `n + 1` parents, the size-biased offspring count is the sum of the ordinary offspring
of `n` parents and one size-biased offspring variable. The transition-mass formula
`MeasureTheory.Measure.gwKernel_conv_weighted_apply_singleton` expresses this as a change of
measure by the next population size divided by its mean. It uses `Measure.weighted` and
remains valid when the offspring mean is zero or infinite, in which cases both sides are zero.

Write `m` for the offspring mean of `ν` and `ν̂` for the size-biased offspring law
`ν.weighted (fun k ↦ k)`, with mass `k ν {k} / m` at `k`. Since `ν̂` lives on `k ≥ 1`, its image
`ν̂ - 1` under `k ↦ k - 1` is again a law on `ℕ`. Multiplying the single-generation identity
along a path, the factors `z (i + 1) / (m z i)` telescope to `z n / m ^ n`: one plus the
Galton–Watson process with offspring law `ν` and immigration law `ν̂ - 1`, started with no
individuals, has on the first `n + 1` coordinates the law of the Galton–Watson process started
at `1` reweighted by `Z n / m ^ n`. This identifies the change of measure on path space given by
the nonnegative martingale `Z n / m ^ n` with a process with immigration, which is how the
`L log L` criterion of Kesten and Stigum is read off from the growth of processes with
immigration.

## Main results

* `MeasureTheory.Measure.offspringMean_weighted`: the size-biased offspring law has mean
  `σ² / m + m`, where `σ²` is the extended variance of `ν`.
* `MeasureTheory.Measure.isProbabilityMeasure_map_weighted_sub_one_iff`: `ν̂ - 1` is a probability
  measure exactly when `m` is neither `0` nor `∞`.
* `MeasureTheory.Measure.integrable_log_map_weighted_sub_one_iff`: if `m` is finite, `ν̂ - 1` has a
  finite logarithmic moment exactly when `ν` has a finite `L log L` moment.
* `MeasureTheory.Measure.gwKernel_conv_weighted_apply_singleton`: from `n + 1` parents, one of
  them size-biased, the next generation has `k` individuals with probability
  `k ν^{*(n + 1)} {k} / ((n + 1) m)`.
* `MeasureTheory.Measure.immigrationKernel_map_weighted_sub_one_apply_singleton`: the same
  identity for one step of the process with immigration `ν̂ - 1`, from `a + 1` to `b + 1`
  individuals of the shifted process.
* `MeasureTheory.Measure.markovChainLaw_immigrationKernel_map_add_one_apply`: on every set of
  paths depending only on the coordinates `0, …, n`, the law of one plus the process with
  immigration `ν̂ - 1` is `∫⁻ x in s, x n / m ^ n` against the Galton–Watson law started at `1`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, (12.1)–(12.2), §12.1 and Exercise 12.12(c).
* R. Lyons, R. Pemantle and Y. Peres, Conceptual proofs of `L log L` criteria for mean behavior
  of branching processes, *Annals of Probability* 23 (1995), 1125–1138.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- The size-biased offspring law `ν.weighted (fun k ↦ k)` has mean `σ² / m + m`, in `[0, ∞]`, where
`m` is the mean of `ν` and `σ²` its extended variance. For `m = 0` both sides are zero; for `m = ∞`
the size-biased law is zero while the right-hand side is infinite. -/
theorem offspringMean_weighted (ν : Measure ℕ) [IsZeroOrProbabilityMeasure ν]
    (hm : ν.offspringMean ≠ ∞) :
    (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).offspringMean =
      eVar[fun k : ℕ ↦ (k : ℝ); ν] / ν.offspringMean + ν.offspringMean := by
  have hmeas : AEMeasurable (fun k : ℕ ↦ (k : ℝ≥0)) ν := (measurable_of_countable _).aemeasurable
  have hsq := hmeas.lintegral_coe_sq_eq_evariance_add
  simp only [ENNReal.coe_natCast, NNReal.coe_natCast, ← offspringMean_def] at hsq
  rw [offspringMean_def, lintegral_weighted hmeas]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, ← sq]
  rw [hsq, mul_add, ← ENNReal.div_eq_inv_mul, sq]
  rcases eq_or_ne ν.offspringMean 0 with h0 | h0
  · simp [h0]
  · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 hm, one_mul]

/-- The size-biased offspring law shifted down by one is a probability measure exactly when the
offspring mean lies in `(0, ∞)`. -/
theorem isProbabilityMeasure_map_weighted_sub_one_iff {ν : Measure ℕ} :
    IsProbabilityMeasure ((ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) ↔
      ν.offspringMean ≠ 0 ∧ ν.offspringMean ≠ ∞ := by
  rw [isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable,
    isProbabilityMeasure_weighted_iff]
  simp only [ENNReal.coe_natCast, ← offspringMean_def, pos_iff_ne_zero]

/-- **The `L log L` condition as a logarithmic moment.** For an offspring law `ν` of finite mean,
the size-biased offspring law shifted down by one has a finite logarithmic moment exactly when
`k ↦ k log k` is integrable for `ν`. -/
theorem integrable_log_map_weighted_sub_one_iff {ν : Measure ℕ} (hm : ν.offspringMean ≠ ∞) :
    Integrable (fun k : ℕ ↦ Real.log k) ((ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) ↔
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k) ν := by
  have hmeas (f : ℕ → ℝ) : AEStronglyMeasurable f ν :=
    (measurable_of_countable f).aestronglyMeasurable
  rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable, integrable_weighted_iff
    (measurable_of_countable _).aemeasurable (by simpa [← offspringMean_def] using hm)]
  simp only [Function.comp_apply, NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul]
  -- The two integrands differ by at most `k`, which is integrable.
  have hdiff :
      Integrable (fun k : ℕ ↦ (k : ℝ) * Real.log k - k * Real.log ((k - 1 : ℕ) : ℝ)) ν := by
    refine (offspringMean_lt_top_iff.1 hm.lt_top).mono' (hmeas _) (.of_forall fun k ↦ ?_)
    rcases k with _ | _ | k
    · simp
    · simp
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hle : Real.log (k + 1 + 1) - Real.log (k + 1) ≤ 1 := by
      rw [← Real.log_div (by positivity) hk.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ hk]
      linarith [k.cast_nonneg (α := ℝ)]
    have hge : Real.log (k + 1) ≤ Real.log (k + 1 + 1) := Real.log_le_log hk (by linarith)
    push_cast [Nat.add_sub_cancel]
    rw [← mul_sub, Real.norm_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hge))]
    exact mul_le_of_le_one_right (by positivity) hle
  simpa using (integrable_add_iff_integrable_right' hdiff
    (g := fun k : ℕ ↦ (k : ℝ) * Real.log ((k - 1 : ℕ) : ℝ))).symm

/-- The offspring sum with one size-biased summand has the usual transition mass multiplied
by the new population size and divided by the mean total offspring count. This includes
zero and infinite offspring means, for which the size-biased measure is zero. -/
theorem gwKernel_conv_weighted_apply_singleton (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n k : ℕ) :
    (ν.gwKernel n ∗ ν.weighted (fun j : ℕ ↦ (j : ℝ≥0))) {k} =
      k * ν.gwKernel (n + 1) {k} / ((n + 1 : ℝ≥0∞) * ν.offspringMean) := by
  have h := weighted_convolutionPower_succ ν (Nat.castAddMonoidHom ℝ≥0)
    (measurable_of_countable _) n
  simp only [Nat.coe_castAddMonoidHom] at h
  rw [← gwKernel_apply, ← gwKernel_apply] at h
  have hk := congrArg (fun ρ : Measure ℕ ↦ ρ {k}) h
  rw [weighted_apply _ _ (measurableSet_singleton k), lintegral_singleton] at hk
  simp only [ENNReal.coe_natCast] at hk
  rw [lintegral_gwKernel_apply] at hk
  rw [Nat.cast_add, Nat.cast_one] at hk
  rw [div_eq_mul_inv, mul_comm ((k : ℝ≥0∞) * ν.gwKernel (n + 1) {k})]
  exact hk.symm

/-- One step of the Galton–Watson process whose immigration law is the size-biased offspring law
shifted down by one: from `a` individuals, its next generation has `b` individuals (equivalently,
one plus the process moves from `a + 1` to `b + 1`) with the probability that the ordinary process
moves from `a + 1` to `b + 1`, multiplied by `b + 1` and divided by the mean total offspring count
`(a + 1) m`. Zero and infinite offspring means are allowed; then the immigration law is zero and so
are both sides. -/
theorem immigrationKernel_map_weighted_sub_one_apply_singleton (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (a b : ℕ) :
    ν.immigrationKernel ((ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) a {b} =
      (b + 1) * ν.gwKernel (a + 1) {b + 1} / ((a + 1) * ν.offspringMean) := by
  have hshift : (ν.gwKernel a ∗ (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)).map (· + 1) =
      ν.gwKernel a ∗ ν.weighted fun k : ℕ ↦ (k : ℝ≥0) := by
    rw [← conv_dirac, conv_assoc, conv_dirac, map_add_one_map_weighted_sub_one]
  have h := gwKernel_conv_weighted_apply_singleton ν a (b + 1)
  rw [← hshift, map_apply (measurable_of_countable _) (measurableSet_singleton _)] at h
  have hpre : (· + 1) ⁻¹' ({b + 1} : Set ℕ) = {b} := by
    ext
    simp
  rw [immigrationKernel_apply, ← gwKernel_apply, ← hpre, h, Nat.cast_add, Nat.cast_one]

section PathLaw

variable {ν ρ : Measure ℕ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]

/-- Along a path `w` of positive population sizes started at `1`, the transition masses of the
process with immigration `ν̂ - 1`, read on `w - 1`, multiply to `w n / m ^ n` times the transition
masses of the Galton–Watson process along `w`: the weights `w (i + 1) / (m w i)` telescope. -/
private theorem prod_immigrationKernel_map_weighted_sub_one_apply_singleton
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≠ ∞) {n : ℕ} {w : Fin (n + 1) → ℕ}
    (hw : ∀ i, w i ≠ 0) (hw0 : w 0 = 1) :
    ∏ i : Fin n, ν.immigrationKernel ((ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1))
        (w i.castSucc - 1) {w i.succ - 1} =
      w (Fin.last n) / ν.offspringMean ^ n * ∏ i : Fin n, ν.gwKernel (w i.castSucc) {w i.succ} := by
  have hstep (i : Fin n) : ((w i.castSucc : ℝ≥0∞) * ν.offspringMean) *
      ν.immigrationKernel ((ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1))
        (w i.castSucc - 1) {w i.succ - 1} = w i.succ * ν.gwKernel (w i.castSucc) {w i.succ} := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (hw i.castSucc)
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hw i.succ)
    rw [ha, hb, Nat.succ_sub_one, Nat.succ_sub_one,
      immigrationKernel_map_weighted_sub_one_apply_singleton]
    push_cast
    exact ENNReal.mul_div_cancel (by simp [hm0]) (by simp [ENNReal.mul_eq_top, hm])
  have hprod := Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hstep i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  -- Since `w 0 = 1`, the sizes satisfy `w 1 ⋯ w n = (w 0 ⋯ w (n - 1)) * w n`.
  have htel : ∏ i : Fin n, (w i.succ : ℝ≥0∞) =
      (∏ i : Fin n, (w i.castSucc : ℝ≥0∞)) * w (Fin.last n) := by
    rw [← Fin.prod_univ_castSucc (fun i ↦ (w i : ℝ≥0∞)), Fin.prod_univ_succ, hw0, Nat.cast_one,
      one_mul]
  have hA0 : ∏ i : Fin n, (w i.castSucc : ℝ≥0∞) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ by exact_mod_cast hw _
  have hAtop : ∏ i : Fin n, (w i.castSucc : ℝ≥0∞) ≠ ∞ :=
    ENNReal.prod_ne_top fun i _ ↦ ENNReal.natCast_ne_top _
  rw [htel, mul_assoc, mul_assoc, ENNReal.mul_right_inj hA0 hAtop] at hprod
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.eq_div_iff (pow_ne_zero _ hm0)
    (ENNReal.pow_ne_top hm), hprod]

/-- A Galton–Watson path that has died out cannot come back to life: if a path `w` of length
`n + 1` passes through `0`, then either it ends at `0` or the Galton–Watson process started at
`1` gives it no mass. -/
private theorem natCast_last_mul_markovChainLaw_gwKernel_map_prefix_apply_singleton
    {n : ℕ} {w : Fin (n + 1) → ℕ} {i : Fin (n + 1)} (hi : w i = 0) :
    (w (Fin.last n) : ℝ≥0∞) *
      ((markovChainLaw (dirac 1) ν.gwKernel).map fun x (i : Fin (n + 1)) ↦ x i.val) {w} = 0 := by
  by_cases hn : w (Fin.last n) = 0
  · simp [hn]
  have hext := Kernel.ae_markovChainLaw_eq_of_le (gwKernel_zero (ν := ν)) (dirac 1)
  rw [ae_iff] at hext
  rw [map_apply (by fun_prop) (measurableSet_singleton w)]
  refine mul_eq_zero_of_right _ (measure_mono_null (fun x hx ↦ ?_) hext)
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff] at hx
  simp only [Set.mem_ofPred_eq, not_forall]
  have hxn := hx (Fin.last n)
  rw [Fin.val_last] at hxn
  exact ⟨i, n, Nat.lt_succ_iff.1 i.isLt, by rw [hx i, hi], by rw [hxn]; exact hn⟩

/-- The finite path masses behind `markovChainLaw_immigrationKernel_map_add_one_apply`: one plus
the process with immigration `ν̂ - 1` gives a path `w` of length `n + 1` the mass that the
Galton–Watson process started at `1` gives it, multiplied by `w n / m ^ n`. -/
private theorem map_prefix_map_add_one_apply_singleton
    (hρ : ρ = (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1))
    (hm0 : ν.offspringMean ≠ 0) (hm : ν.offspringMean ≠ ∞) (n : ℕ) (w : Fin (n + 1) → ℕ) :
    (((markovChainLaw (dirac 0) (ν.immigrationKernel ρ)).map fun x i ↦ x i + 1).map
        fun x (i : Fin (n + 1)) ↦ x i.val) {w} =
      w (Fin.last n) / ν.offspringMean ^ n *
        ((markovChainLaw (dirac 1) ν.gwKernel).map fun x (i : Fin (n + 1)) ↦ x i.val) {w} := by
  subst hρ
  -- The prefix of one plus the chain is one plus the prefix of the chain.
  have hcomm : ((fun x (i : Fin (n + 1)) ↦ x i.val) ∘ fun (x : ℕ → ℕ) i ↦ x i + 1) =
      (fun (v : Fin (n + 1) → ℕ) i ↦ v i + 1) ∘ fun x (i : Fin (n + 1)) ↦ x i.val := by
    ext
    simp
  rw [map_map (by fun_prop) (by fun_prop), hcomm, ← map_map (by fun_prop) (by fun_prop),
    map_apply (by fun_prop) (measurableSet_singleton w)]
  by_cases hw : ∀ i, w i ≠ 0
  · have hpre : (fun (v : Fin (n + 1) → ℕ) i ↦ v i + 1) ⁻¹' {w} = {fun i ↦ w i - 1} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
      refine forall_congr' fun i ↦ ?_
      have := hw i
      omega
    rw [hpre, markovChainLaw_map_prefix_apply_singleton,
      markovChainLaw_map_prefix_apply_singleton]
    by_cases hw0 : w 0 = 1
    · simp only [hw0, Nat.sub_self, Measure.dirac_apply_of_mem (Set.mem_singleton _), one_mul]
      exact prod_immigrationKernel_map_weighted_sub_one_apply_singleton hm0 hm hw hw0
    · have h0 : w 0 - 1 ≠ 0 := by have := hw 0; omega
      simp [h0.symm, Ne.symm hw0]
  · obtain ⟨i, hi⟩ : ∃ i, w i = 0 := by simpa using hw
    have hpre : (fun (v : Fin (n + 1) → ℕ) i ↦ v i + 1) ⁻¹' {w} = ∅ := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_empty_iff_false,
        iff_false, not_forall]
      exact ⟨i, by omega⟩
    rw [hpre, measure_empty, div_eq_mul_inv, mul_right_comm,
      natCast_last_mul_markovChainLaw_gwKernel_map_prefix_apply_singleton hi, zero_mul]

/-- **The size-biased Galton–Watson process.** Let the offspring law `ν` have mean `m`, and let
the immigration law `ρ` be the size-biased offspring law `ν̂`, with mass `k ν {k} / m` at `k`,
shifted down by one. Then one plus the Galton–Watson process with offspring law `ν` and
immigration law `ρ` has, on the first `n + 1` coordinates, the law of the Galton–Watson process
started at `1` reweighted by `x n / m ^ n`: for every set `s` of paths depending only on the
coordinates `0, …, n`, its probability is `∫⁻ x in s, x n / m ^ n`.

So `x n / m ^ n` is a density of this law with respect to the Galton–Watson law on the first
`n + 1` coordinates. Since `ρ` is a probability measure, `m` is positive and finite. -/
theorem markovChainLaw_immigrationKernel_map_add_one_apply
    (hρ : ρ = (ν.weighted fun k : ℕ ↦ (k : ℝ≥0)).map (· - 1)) (n : ℕ) {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE n] s) :
    ((markovChainLaw (dirac 0) (ν.immigrationKernel ρ)).map fun x i ↦ x i + 1) s =
      ∫⁻ x in s, (x n : ℝ≥0∞) / ν.offspringMean ^ n ∂markovChainLaw (dirac 1) ν.gwKernel := by
  -- The size-biased law is a probability measure, so the offspring mean is positive and finite.
  obtain ⟨hm0, hm⟩ :=
    isProbabilityMeasure_map_weighted_sub_one_iff.1 (hρ ▸ ‹IsProbabilityMeasure ρ›)
  rw [Filtration.piLE_eq_comap_prefix, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨A, hA, rfl⟩ := hs
  have hpre : Measurable fun (x : ℕ → ℕ) (i : Fin (n + 1)) ↦ x i.val := by fun_prop
  -- On the first `n + 1` coordinates, both sides are laws on a countable space.
  have heq : (((markovChainLaw (dirac 0) (ν.immigrationKernel ρ)).map fun x i ↦ x i + 1).map
        fun x (i : Fin (n + 1)) ↦ x i.val) =
      ((markovChainLaw (dirac 1) ν.gwKernel).map fun x (i : Fin (n + 1)) ↦ x i.val).withDensity
        fun w ↦ (w (Fin.last n) : ℝ≥0∞) / ν.offspringMean ^ n := by
    refine ext_of_singleton fun w ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton w), lintegral_singleton,
      map_prefix_map_add_one_apply_singleton hρ hm0 hm]
  rw [← map_apply hpre hA, heq, withDensity_apply _ hA,
    setLIntegral_map hA (measurable_of_countable _) hpre]
  simp

end PathLaw

end MeasureTheory.Measure
