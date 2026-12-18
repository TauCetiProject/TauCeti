/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic

import TauCeti.Probability.Distributions.BetaGas.Dilation
import TauCeti.Probability.Distributions.BetaGas.Normalizability

/-!
# The one-particle marginal of the beta gas

Splitting one particle off the `(n + 1)`-particle beta gas leaves an `n`-particle beta gas whose
potential is rescaled by `(n + 1) / n`, because the confinement `exp (-(β (n + 1) / 2) ∑ V(xᵢ))`
of the larger gas carries the factor `n + 1` instead of `n`. Integrating out the other particles
therefore gives the law of a single particle as an explicit density: the confinement of that
particle times the expectation, under the rescaled `n`-particle gas, of its interaction
`∏ⱼ |t - yⱼ|^β` with the others. Since the gas is exchangeable, every particle has this law, and
some particle lies in a set `A` with probability at most `n + 1` times the probability that a
fixed particle does (`TauCeti.Probability.betaGasMeasure_setOf_exists_mem_le`). For the quadratic
potential the rescaled gas is the image of the Gaussian gas under the dilation by `√(n / (n + 1))`
(`TauCeti.Probability.map_smul_betaGasMeasure_comp_mul`), so the bound can be written with the
`n`-particle Gaussian gas.

These are the finite-`n` identities from which Anderson, Guionnet and Zeitouni derive the
large deviations of the largest particle at speed `n`: the one-particle density is controlled by
the ratio of partition functions and by the logarithmic potential of the smaller gas.

## Main results

* `betaGasWeight_cons`: the weight of `n + 1` particles splits into the confinement of the first
  particle, its interaction with the others, and the weight of the rescaled `n`-particle gas.
* `map_eval_betaGasMeasure`: the law of each particle, with density written against the
  unnormalized weight of the rescaled `n`-particle gas.
* `map_eval_betaGasMeasure_eq_withDensity_lintegral_betaGasMeasure`: the same law written with
  the ratio of partition functions and an expectation under the rescaled `n`-particle gas.
* `betaGasMeasure_setOf_exists_mem_le_lintegral`: the resulting bound on the probability that
  some particle of the `(n + 1)`-particle gas lies in `A`.
* `betaGasMeasure_const_mul_sq_div_two`: the rescaled Gaussian gas is a dilated Gaussian gas.
* `betaGasPartitionFunction_const_mul_sq_div_two`: its partition function is an explicit multiple
  of the Gaussian one.
* `betaGasMeasure_sq_div_two_setOf_exists_mem_le_lintegral`: the bound for the Gaussian gas, with
  the expectation taken under the `n`-particle Gaussian gas.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), proof of Theorem 2.6.6.
-/

public section
noncomputable section

open MeasureTheory Real
open scoped ENNReal

namespace TauCeti.Probability

variable {n : ℕ} {β : ℝ} {V : ℝ → ℝ}

/-- **Splitting off one particle.** The weight of the `(n + 1)`-particle gas at `(t, y)` is the
confinement `exp (-(β (n + 1) / 2) V t)` of the first particle, times its interaction
`∏ⱼ |t - yⱼ|^β` with the others, times the weight of the `n`-particle gas with the potential
rescaled to `((n + 1) / n) V`. -/
theorem betaGasWeight_cons (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (t : ℝ) (y : Fin n → ℝ) :
    betaGasWeight (n + 1) β V (Fin.cons t y) =
      exp (-(β * (n + 1) / 2) * V t) * (∏ j, |t - y j| ^ β) *
        betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y := by
  rw [betaGasWeight_def, betaGasWeight_def, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Fin.prod_Ioi_zero]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.prod_Ioi_succ]
  have hsum : -(β * ((n + 1 : ℕ) : ℝ) / 2) * ∑ j, V (y j) =
      -(β * n / 2) * ∑ j, (n + 1) / n * V (y j) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [← Finset.mul_sum]
      field_simp
      push_cast
      ring
  rw [mul_add, exp_add, hsum]
  push_cast
  ring

/-- **Integrating against the beta gas one particle at a time.** For a measurable `f`, the
integral of `f` against the `(n + 1)`-particle gas is the iterated integral, over the first particle
`t` and the configuration `y` of the others, of `f (Fin.cons t y)` against the density
`Z⁻¹ exp (-(β (n + 1) / 2) V t) ∏ⱼ |t - yⱼ|^β w(y)`. Here `Z` is the partition function of the
`(n + 1)`-particle gas and `w` is the weight of the `n`-particle gas with potential
`((n + 1) / n) V`. No integrability is assumed: if the weight is not integrable, both sides
vanish. -/
theorem lintegral_betaGasMeasure_succ {f : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂betaGasMeasure (n + 1) β V = ∫⁻ t, ∫⁻ y,
      ENNReal.ofReal ((betaGasPartitionFunction (n + 1) β V)⁻¹ *
          exp (-(β * (n + 1) / 2) * V t) *
          ((∏ j, |t - y j| ^ β) * betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y)) *
        f (Fin.cons t y) := by
  -- The first coordinate splits off by Fubini along `Fin.cons`.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm e
  have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  have hpdf : AEMeasurable fun x : Fin (n + 1) → ℝ ↦
      ENNReal.ofReal (betaGasPDFReal (n + 1) β V x) :=
    (integrable_betaGasPDFReal (n + 1) β V).aemeasurable.ennreal_ofReal
  rw [betaGasMeasure_def, lintegral_withDensity_eq_lintegral_mul₀ hpdf hf.aemeasurable,
    ← he.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod (fun p ↦ ((fun x ↦ ENNReal.ofReal (betaGasPDFReal (n + 1) β V x)) * f)
      (e.symm p)) ((hpdf.mul hf.aemeasurable).comp_quasiMeasurePreserving
        he.quasiMeasurePreserving)]
  refine lintegral_congr fun t ↦ lintegral_congr fun y ↦ ?_
  rw [Pi.mul_apply, hsymm, betaGasPDFReal_def, betaGasWeight_cons]
  congr 2
  ring

/-- **The law of one particle of the beta gas.** Each particle of the `(n + 1)`-particle gas has
the density `Z⁻¹ exp (-(β (n + 1) / 2) V t) ∫ ∏ⱼ |t - yⱼ|^β w(y) dy`, where `Z` is the partition
function of the `(n + 1)`-particle gas and `w` is the weight of the `n`-particle gas with
potential `((n + 1) / n) V`. No integrability is assumed: if the weight is not integrable, both
sides vanish. -/
theorem map_eval_betaGasMeasure (i : Fin (n + 1)) :
    (betaGasMeasure (n + 1) β V).map (fun x ↦ x i) = volume.withDensity fun t ↦
      ENNReal.ofReal ((betaGasPartitionFunction (n + 1) β V)⁻¹ *
          exp (-(β * (n + 1) / 2) * V t)) *
        ∫⁻ y, ENNReal.ofReal ((∏ j, |t - y j| ^ β) *
          betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y) := by
  rw [map_eval_betaGasMeasure_eq (n + 1) β V i 0]
  ext s hs
  have hs0 : MeasurableSet ((fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s) := measurable_pi_apply 0 hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, withDensity_apply _ hs,
    ← lintegral_indicator_one hs0, lintegral_betaGasMeasure_succ (measurable_one.indicator hs0),
    ← lintegral_indicator hs]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    rw [Set.indicator_of_mem (by simpa using ht), Pi.one_apply, mul_one,
      ← ENNReal.ofReal_mul (mul_nonneg
        (inv_nonneg.2 (betaGasPartitionFunction_nonneg _ _ _)) (exp_pos _).le)]
  · rw [Set.indicator_of_notMem ht]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.zero_apply]
    rw [Set.indicator_of_notMem (by simpa using ht), mul_zero]

/-- **The law of one particle of the beta gas, in terms of the smaller gas** (Anderson, Guionnet
and Zeitouni, proof of Theorem 2.6.6). Each particle of the `(n + 1)`-particle gas has the
density `(Z' / Z) exp (-(β (n + 1) / 2) V t) E'[∏ⱼ |t - yⱼ|^β]`, where `Z` is the partition function
of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with potential `((n + 1) / n) V`,
and `E'` the expectation under that `n`-particle gas. The smaller gas is assumed to be
normalizable. -/
theorem map_eval_betaGasMeasure_eq_withDensity_lintegral_betaGasMeasure
    (hZ : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)) (i : Fin (n + 1)) :
    (betaGasMeasure (n + 1) β V).map (fun x ↦ x i) = volume.withDensity fun t ↦
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s) /
          betaGasPartitionFunction (n + 1) β V * exp (-(β * (n + 1) / 2) * V t)) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ (n + 1) / n * V s) := by
  rw [map_eval_betaGasMeasure i]
  congr 1
  funext t
  have hw := ((betaGasPartitionFunction_pos_iff n β _).1 hZ).aemeasurable.ennreal_ofReal
  have hint : Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (∏ j, |t - y j| ^ β) :=
    (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).ennreal_ofReal
  set Z' := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)
  set Z := betaGasPartitionFunction (n + 1) β V
  set E := exp (-(β * (n + 1) / 2) * V t)
  have hI : ∫⁻ y, ENNReal.ofReal (∏ j, |t - y j| ^ β)
      ∂betaGasMeasure n β (fun s ↦ (n + 1) / n * V s) = (ENNReal.ofReal Z')⁻¹ *
        ∫⁻ y, ENNReal.ofReal ((∏ j, |t - y j| ^ β) *
          betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y) := by
    rw [betaGasMeasure_eq_inv_smul_withDensity n β _ hZ, lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul₀ hw hint.aemeasurable, smul_eq_mul]
    congr 1
    refine lintegral_congr fun y ↦ ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (betaGasWeight_nonneg _ _ _ _), mul_comm]
  have hc : Z' / Z * E = Z' * (Z⁻¹ * E) := by ring
  rw [hI, hc, ENNReal.ofReal_mul hZ.le, mul_comm (ENNReal.ofReal Z'), mul_assoc,
    ← mul_assoc (ENNReal.ofReal Z'), ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hZ).ne'
      ENNReal.ofReal_ne_top, one_mul]

/-- **The joint law of one particle and the others** (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). The first particle of the `(n + 1)`-particle gas lies in `A` while the others form a
configuration in `B` with probability
`∫_A (Z' / Z) exp (-(β (n + 1) / 2) V t) E'[∏ⱼ |t - yⱼ|^β; B] dt`.
Here `Z` is the partition function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas
with potential `((n + 1) / n) V`, and `E'[·; B]` the integral over `B` against that `n`-particle
gas, which is assumed to be normalizable. -/
theorem betaGasMeasure_setOf_zero_mem_tail_mem
    (hZ : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)) {A : Set ℝ}
    {B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    betaGasMeasure (n + 1) β V {x | x 0 ∈ A ∧ Fin.tail x ∈ B} = ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s) /
          betaGasPartitionFunction (n + 1) β V * exp (-(β * (n + 1) / 2) * V t)) *
        ∫⁻ y in B, ENNReal.ofReal (∏ j, |t - y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ (n + 1) / n * V s) := by
  have htail : Measurable (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
    Measurable.of_eval fun j : Fin n ↦ measurable_pi_apply j.succ
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | x 0 ∈ A ∧ Fin.tail x ∈ B} :=
    (measurable_pi_apply 0 hA).inter (htail hB)
  have hw := ((betaGasPartitionFunction_pos_iff n β _).1 hZ).aemeasurable.ennreal_ofReal
  rw [← lintegral_indicator_one hS, lintegral_betaGasMeasure_succ (measurable_one.indicator hS),
    ← lintegral_indicator hA]
  set Z' := betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)
  set Z := betaGasPartitionFunction (n + 1) β V
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ A
  · set E := exp (-(β * (n + 1) / 2) * V t)
    have hint : Measurable fun y : Fin n → ℝ ↦ ENNReal.ofReal (∏ j, |t - y j| ^ β) :=
      (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).ennreal_ofReal
    have hind (y : Fin n → ℝ) : ENNReal.ofReal (Z⁻¹ * E * ((∏ j, |t - y j| ^ β) *
          betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y)) *
        {x : Fin (n + 1) → ℝ | x 0 ∈ A ∧ Fin.tail x ∈ B}.indicator 1 (Fin.cons t y) =
        B.indicator (fun y ↦ ENNReal.ofReal (Z⁻¹ * E) *
          (ENNReal.ofReal (betaGasWeight n β (fun s ↦ (n + 1) / n * V s) y) *
            ENNReal.ofReal (∏ j, |t - y j| ^ β))) y := by
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem (by simpa using ⟨ht, hy⟩), Set.indicator_of_mem hy, Pi.one_apply,
          mul_one, ← ENNReal.ofReal_mul (betaGasWeight_nonneg _ _ _ _), ← ENNReal.ofReal_mul
            (mul_nonneg (inv_nonneg.2 (betaGasPartitionFunction_nonneg _ _ _)) (exp_pos _).le)]
        congr 1
        ring
      · rw [Set.indicator_of_notMem (by simpa using fun _ ↦ hy), Set.indicator_of_notMem hy,
          mul_zero]
    simp_rw [hind]
    rw [lintegral_indicator hB, Set.indicator_of_mem ht, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, betaGasMeasure_eq_inv_smul_withDensity n β _ hZ,
      Measure.restrict_smul, lintegral_smul_measure, restrict_withDensity hB,
      lintegral_withDensity_eq_lintegral_mul₀ hw.restrict hint.aemeasurable, smul_eq_mul,
      ← mul_assoc]
    congr 1
    have hc : Z' / Z * E = Z' * (Z⁻¹ * E) := by ring
    rw [hc, ENNReal.ofReal_mul hZ.le, mul_comm (ENNReal.ofReal Z'), mul_assoc,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hZ).ne' ENNReal.ofReal_ne_top, mul_one]
  · rw [Set.indicator_of_notMem ht]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    simp only [Pi.zero_apply]
    rw [Set.indicator_of_notMem (by simp [ht]), mul_zero]

/-- **The one-particle bound for the beta gas** (Anderson, Guionnet and Zeitouni, proof of
Theorem 2.6.6). Some particle of the `(n + 1)`-particle gas lies in `A` with probability at most
`(n + 1) ∫_A (Z' / Z) exp (-(β (n + 1) / 2) V t) E'[∏ⱼ |t - yⱼ|^β] dt`, where `Z` is the partition
function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with potential
`((n + 1) / n) V`, and `E'` the expectation under that `n`-particle gas. For `A = [x, ∞)` this
bounds the probability that the largest particle is at least `x`. -/
theorem betaGasMeasure_setOf_exists_mem_le_lintegral
    (hZ : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)) (A : Set ℝ) :
    betaGasMeasure (n + 1) β V {x | ∃ i, x i ∈ A} ≤ (n + 1) * ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s) /
          betaGasPartitionFunction (n + 1) β V * exp (-(β * (n + 1) / 2) * V t)) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ (n + 1) / n * V s) := by
  calc betaGasMeasure (n + 1) β V {x | ∃ i, x i ∈ A}
      ≤ (n + 1 : ℕ) * betaGasMeasure (n + 1) β V ((fun x ↦ x 0) ⁻¹' A) :=
        betaGasMeasure_setOf_exists_mem_le (n + 1) β V A 0
    _ ≤ (n + 1 : ℕ) * (betaGasMeasure (n + 1) β V).map (fun x ↦ x 0) A := by
        gcongr
        exact Measure.le_map_apply
          (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) 0).aemeasurable A
    _ = _ := by
        rw [map_eval_betaGasMeasure_eq_withDensity_lintegral_betaGasMeasure hZ 0,
          withDensity_apply' _ A, Nat.cast_succ]

/-- The rescaled quadratic potential `((n + 1) / n) s² / 2` becomes the standard one `s² / 2`
after the dilation `s ↦ √(n / (n + 1)) s`. -/
private theorem const_mul_sq_div_two_comp_mul_sqrt (hn : n ≠ 0) :
    (fun s : ℝ ↦ (n + 1) / n * ((√(n / (n + 1)) * s) ^ 2 / 2)) = fun s ↦ s ^ 2 / 2 := by
  funext s
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp

/-- The dilation `√(n / (n + 1))` relating the rescaled and the standard quadratic potentials is
nonzero when there are particles. -/
private theorem sqrt_div_add_one_ne_zero (hn : n ≠ 0) : √(n / (n + 1) : ℝ) ≠ 0 :=
  (sqrt_pos.2 (by positivity)).ne'

/-- The rescaled quadratic potential of a gas without particles, `(1 / 0) s² / 2`, has the same
weight `1` as the quadratic potential. -/
private theorem betaGasWeight_zero_const_mul_sq_div_two (β : ℝ) :
    betaGasWeight 0 β (fun s ↦ (((0 : ℕ) : ℝ) + 1) / ((0 : ℕ) : ℝ) * (s ^ 2 / 2)) =
      betaGasWeight 0 β (fun s ↦ s ^ 2 / 2) :=
  funext fun x ↦ by simp

/-- **The rescaled Gaussian beta gas is a dilated Gaussian beta gas.** The `n`-particle gas with
potential `((n + 1) / n) s² / 2`, which appears when one particle is split off the
`(n + 1)`-particle Gaussian gas, is the image of the Gaussian gas under the dilation by
`√(n / (n + 1))`. -/
theorem betaGasMeasure_const_mul_sq_div_two (n : ℕ) (β : ℝ) :
    betaGasMeasure n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) =
      (betaGasMeasure n β (fun s ↦ s ^ 2 / 2)).map (√(n / (n + 1)) • ·) := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- Without particles both gases have weight `1`, and the dilation is the identity.
    have hmap : ∀ c : ℝ, (fun x : Fin 0 → ℝ ↦ c • x) = id :=
      fun c ↦ funext fun x ↦ Subsingleton.elim _ _
    simp only [betaGasMeasure_def, betaGasPDFReal_def, betaGasPartitionFunction_def,
      betaGasWeight_zero_const_mul_sq_div_two, hmap, Measure.map_id]
  rw [← const_mul_sq_div_two_comp_mul_sqrt hn, map_smul_betaGasMeasure_comp_mul n β
    (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) (sqrt_div_add_one_ne_zero hn)]

/-- **The partition function of the rescaled Gaussian beta gas.** The partition function of the
`n`-particle gas with potential `((n + 1) / n) s² / 2` is
`(n / (n + 1)) ^ ((n + β n (n - 1) / 2) / 2)` times that of the Gaussian gas: dilating the
rescaled potential by `√(n / (n + 1))` gives the quadratic one
(`betaGasPartitionFunction_comp_mul`). -/
theorem betaGasPartitionFunction_const_mul_sq_div_two (n : ℕ) (β : ℝ) :
    betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) =
      (n / (n + 1) : ℝ) ^ ((n + β * n.choose 2) / 2) *
        betaGasPartitionFunction n β (fun s ↦ s ^ 2 / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [betaGasPartitionFunction_def, betaGasPartitionFunction_def,
      betaGasWeight_zero_const_mul_sq_div_two]
    simp
  have hx : 0 < (n / (n + 1) : ℝ) := by positivity
  have ha := sqrt_div_add_one_ne_zero hn
  have hc : |√(n / (n + 1) : ℝ)| ^ n * |√(n / (n + 1) : ℝ)| ^ (β * n.choose 2) =
      (n / (n + 1) : ℝ) ^ ((n + β * n.choose 2) / 2) := by
    rw [abs_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hx.le,
      ← rpow_mul hx.le, ← rpow_add hx]
    congr 1
    ring
  rw [← const_mul_sq_div_two_comp_mul_sqrt hn, betaGasPartitionFunction_comp_mul n β
    (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) ha, ← hc, mul_inv_cancel_left₀ (by positivity)]

/-- For `β > 0` the rescaled Gaussian beta gas, with potential `((n + 1) / n) s² / 2`, is
normalizable. -/
theorem betaGasPartitionFunction_const_mul_sq_div_two_pos (n : ℕ) (hβ : 0 < β) :
    0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact betaGasPartitionFunction_pos_of_integrable 0 β _
      (betaGasWeight_zero_const_mul_sq_div_two β ▸ integrable_betaGasWeight_quadratic 0 hβ)
  rw [betaGasPartitionFunction_const_mul_sq_div_two]
  exact mul_pos (by positivity)
    (betaGasPartitionFunction_pos_of_integrable n β _ (integrable_betaGasWeight_quadratic n hβ))

/-- **The joint law of one particle and the others for the Gaussian beta gas.** For the quadratic
potential `s² / 2` and `β > 0`, the first particle of the `(n + 1)`-particle gas lies in `A` while
the others form a configuration in `B` with probability
`∫_A (Z' / Z) exp (-(β (n + 1) / 4) t²) E[∏ⱼ |t - √(n / (n + 1)) yⱼ|^β; √(n / (n + 1)) y ∈ B] dt`,
where `Z` and `Z'` are as in `TauCeti.Probability.betaGasMeasure_setOf_zero_mem_tail_mem` and `E`
is the expectation under the `n`-particle Gaussian gas. -/
theorem betaGasMeasure_sq_div_two_setOf_zero_mem_tail_mem (hβ : 0 < β) {A : Set ℝ}
    {B : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) {x | x 0 ∈ A ∧ Fin.tail x ∈ B} = ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            exp (-(β * (n + 1) / 2) * (t ^ 2 / 2))) *
        ∫⁻ y in (√(n / (n + 1)) • ·) ⁻¹' B, ENNReal.ofReal (∏ j, |t - √(n / (n + 1)) * y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
  rw [betaGasMeasure_setOf_zero_mem_tail_mem
    (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ) hA hB]
  refine lintegral_congr fun t ↦ ?_
  rw [betaGasMeasure_const_mul_sq_div_two n β, setLIntegral_map hB
    (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).ennreal_ofReal (measurable_const_smul _)]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- **The one-particle bound for the Gaussian beta gas** (Anderson, Guionnet and Zeitouni, proof
of Theorem 2.6.6). For the quadratic potential `s² / 2`, some particle of the `(n + 1)`-particle
gas lies in `A` with probability at most
`(n + 1) ∫_A (Z' / Z) exp (-(β (n + 1) / 4) t²) E[∏ⱼ |t - √(n / (n + 1)) yⱼ|^β] dt`, where `Z` is
the partition function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with
potential `((n + 1) / n) s² / 2` (an explicit multiple of the Gaussian partition function, by
`betaGasPartitionFunction_const_mul_sq_div_two`), and `E` the expectation under the `n`-particle
Gaussian gas. For `A = [x, ∞)` this bounds the probability that the largest particle is at least
`x`. -/
theorem betaGasMeasure_sq_div_two_setOf_exists_mem_le_lintegral (hβ : 0 < β) (A : Set ℝ) :
    betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) {x | ∃ i, x i ∈ A} ≤ (n + 1) * ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            exp (-(β * (n + 1) / 2) * (t ^ 2 / 2))) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - √(n / (n + 1)) * y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
  refine (betaGasMeasure_setOf_exists_mem_le_lintegral
    (betaGasPartitionFunction_const_mul_sq_div_two_pos n hβ) A).trans_eq ?_
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [betaGasMeasure_const_mul_sq_div_two n β,
    lintegral_map (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).ennreal_ofReal
      (measurable_const_smul _)]
  simp only [Pi.smul_apply, smul_eq_mul]

end TauCeti.Probability
