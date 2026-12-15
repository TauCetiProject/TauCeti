/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.Basic

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.BetaGas.Normalizability

/-!
# The one-particle marginal of the beta gas

Splitting one particle off the `(n + 1)`-particle beta gas leaves an `n`-particle beta gas whose
potential is rescaled by `(n + 1) / n`, because the confinement `exp (-(β (n + 1) / 2) ∑ V(xᵢ))`
of the larger gas carries the factor `n + 1` instead of `n`. Integrating out the other particles
therefore gives the law of a single particle as an explicit density: the confinement of that
particle times the expectation, under the rescaled `n`-particle gas, of its interaction
`∏ⱼ |t - yⱼ|^β` with the others. Since the gas is exchangeable, every particle has this law, and
the largest particle lies in a set `A` with probability at most `n + 1` times the probability
that a fixed particle does. For the quadratic potential the rescaled gas is the image of the
Gaussian gas under the dilation by `√(n / (n + 1))`, so the bound can be written with the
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
* `betaGasMeasure_setOf_exists_mem_le`: the union bound `P(∃ i, xᵢ ∈ A) ≤ n P(x_k ∈ A)`.
* `betaGasMeasure_setOf_exists_mem_le_lintegral`: the resulting bound on the probability that
  some particle of the `(n + 1)`-particle gas lies in `A`.
* `map_smul_betaGasMeasure_comp_mul`: dilating the gas with potential `s ↦ V (a s)` by `a` gives
  the gas with potential `V`.
* `betaGasMeasure_const_mul_sq_div_two`: the rescaled Gaussian gas is a dilated Gaussian gas.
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

/-- **The particles of the beta gas are identically distributed**, since relabeling the particles
preserves the gas. -/
theorem map_eval_betaGasMeasure_eq (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (i j : Fin n) :
    (betaGasMeasure n β V).map (fun x ↦ x i) = (betaGasMeasure n β V).map (fun x ↦ x j) := by
  have hperm := measurePreserving_comp_perm_betaGasMeasure n β V (Equiv.swap j i)
  have hcomp : (fun x : Fin n → ℝ ↦ x i) =
      (fun x ↦ x j) ∘ fun x : Fin n → ℝ ↦ x ∘ Equiv.swap j i := by
    funext x
    simp
  rw [hcomp, ← Measure.map_map (measurable_pi_apply j) hperm.measurable, hperm.map_eq]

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
  -- The first coordinate splits off by Fubini along `Fin.cons`.
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have he : MeasurePreserving e.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm e
  have hsymm : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero']
  ext s hs
  have hs0 : MeasurableSet ((fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s) := measurable_pi_apply 0 hs
  have hpdf : AEMeasurable (((fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s).indicator
      fun x ↦ ENNReal.ofReal (betaGasPDFReal (n + 1) β V x)) :=
    (integrable_betaGasPDFReal (n + 1) β V).aemeasurable.ennreal_ofReal.indicator hs0
  rw [Measure.map_apply (measurable_pi_apply 0) hs, withDensity_apply _ hs, betaGasMeasure_def,
    withDensity_apply _ hs0, ← lintegral_indicator hs0, ← lintegral_indicator hs,
    ← he.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod (fun p ↦ ((fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s).indicator
      (fun x ↦ ENNReal.ofReal (betaGasPDFReal (n + 1) β V x)) (e.symm p))
      (hpdf.comp_quasiMeasurePreserving he.quasiMeasurePreserving)]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun y ↦ ?_
    have hmem : e.symm (t, y) ∈ (fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s := by
      simpa [hsymm] using ht
    rw [Set.indicator_of_mem hmem, hsymm, betaGasPDFReal_def,
      betaGasWeight_cons, ← ENNReal.ofReal_mul (mul_nonneg
        (inv_nonneg.2 (betaGasPartitionFunction_nonneg _ _ _)) (exp_pos _).le)]
    congr 1
    ring
  · rw [Set.indicator_of_notMem ht]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
    have hmem : e.symm (t, y) ∉ (fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' s := by
      simpa [hsymm] using ht
    simp only [Set.indicator_of_notMem hmem, Pi.zero_apply]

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

/-- **The union bound for the particles of the beta gas.** Some particle lies in `A` with
probability at most `n` times the probability that the particle `i` does, since the particles are
identically distributed. -/
theorem betaGasMeasure_setOf_exists_mem_le (A : Set ℝ) (i : Fin n) :
    betaGasMeasure n β V {x | ∃ j, x j ∈ A} ≤ n * betaGasMeasure n β V {x | x i ∈ A} := by
  have hset : {x : Fin n → ℝ | ∃ j, x j ∈ A} = ⋃ j, (fun x ↦ x j) ⁻¹' A := by
    ext x
    simp
  have hj : ∀ j : Fin n, betaGasMeasure n β V ((fun x ↦ x j) ⁻¹' A) =
      betaGasMeasure n β V {x | x i ∈ A} := fun j ↦ by
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.arrowCongr' (Equiv.swap i j).symm (.refl ℝ)
    have he : ⇑e = fun x ↦ x ∘ Equiv.swap i j := MeasurableEquiv.coe_arrowCongr'_symm_refl _
    have hpre : (fun x : Fin n → ℝ ↦ x j) ⁻¹' A = e ⁻¹' {x | x i ∈ A} := by
      ext x
      simp [he]
    have hmp : MeasurePreserving e (betaGasMeasure n β V) (betaGasMeasure n β V) :=
      he ▸ measurePreserving_comp_perm_betaGasMeasure n β V (Equiv.swap i j)
    rw [hpre, hmp.measure_preimage_equiv]
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  simp [hj]

/-- **The largest particle of the beta gas lies in `A` with small probability** (Anderson,
Guionnet and Zeitouni, proof of Theorem 2.6.6). Some particle of the `(n + 1)`-particle gas lies in
`A` with probability at most `(n + 1) ∫_A (Z' / Z) exp (-(β (n + 1) / 2) V t) E'[∏ⱼ |t - yⱼ|^β] dt`,
where `Z` is the partition function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle
gas with potential `((n + 1) / n) V`, and `E'` the expectation under that `n`-particle gas. For
`A = [x, ∞)` this bounds the probability that the largest particle is at least `x`. -/
theorem betaGasMeasure_setOf_exists_mem_le_lintegral
    (hZ : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s)) (A : Set ℝ) :
    betaGasMeasure (n + 1) β V {x | ∃ i, x i ∈ A} ≤ (n + 1) * ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * V s) /
          betaGasPartitionFunction (n + 1) β V * exp (-(β * (n + 1) / 2) * V t)) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ (n + 1) / n * V s) := by
  calc betaGasMeasure (n + 1) β V {x | ∃ i, x i ∈ A}
      ≤ (n + 1 : ℕ) * betaGasMeasure (n + 1) β V ((fun x ↦ x 0) ⁻¹' A) :=
        betaGasMeasure_setOf_exists_mem_le A 0
    _ ≤ (n + 1 : ℕ) * (betaGasMeasure (n + 1) β V).map (fun x ↦ x 0) A := by
        gcongr
        exact Measure.le_map_apply
          (measurable_pi_apply (X := fun _ : Fin (n + 1) ↦ ℝ) 0).aemeasurable A
    _ = _ := by
        rw [map_eval_betaGasMeasure_eq_withDensity_lintegral_betaGasMeasure hZ 0,
          withDensity_apply' _ A, Nat.cast_succ]

/-- Dilating the particles by `a` scales each pairwise interaction by `|a| ^ β` and turns the
potential `V` into `s ↦ V (a s)`. -/
private theorem betaGasWeight_smul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) (a : ℝ) (u : Fin n → ℝ) :
    betaGasWeight n β V (a • u) =
      (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, |a| ^ β) * betaGasWeight n β (fun s ↦ V (a * s)) u := by
  simp only [betaGasWeight_def, Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
    mul_rpow (abs_nonneg _) (abs_nonneg _), Finset.prod_mul_distrib]
  ring

/-- The pairwise dilation factor `∏_{i<j} |a| ^ β` is positive for `a ≠ 0`. -/
private theorem prod_prod_abs_rpow_pos (n : ℕ) (β : ℝ) {a : ℝ} (ha : a ≠ 0) :
    0 < ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, |a| ^ β :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ rpow_pos_of_pos (abs_pos.2 ha) _

/-- The partition function of the dilated potential `s ↦ V (a s)`: the partition function of `V`
is `|aⁿ| ∏_{i<j} |a| ^ β` times it, by the change of variables `x = a u`. -/
private theorem betaGasPartitionFunction_eq_mul_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ}
    (ha : a ≠ 0) :
    betaGasPartitionFunction n β V = |a ^ n| * (∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, |a| ^ β) *
      betaGasPartitionFunction n β (fun s ↦ V (a * s)) := by
  have h := Measure.integral_comp_smul (volume : Measure (Fin n → ℝ)) (betaGasWeight n β V) a
  simp only [betaGasWeight_smul, integral_const_mul, Module.finrank_fin_fun, smul_eq_mul] at h
  rw [betaGasPartitionFunction_def, betaGasPartitionFunction_def, mul_assoc, h, abs_inv,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.2 (pow_ne_zero n ha)), one_mul]

/-- The beta-gas density of the dilated potential `s ↦ V (a s)` is the density of the gas with
potential `V`, evaluated at the dilated configuration, times the Jacobian `|aⁿ|`. -/
private theorem betaGasPDFReal_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0)
    (u : Fin n → ℝ) :
    betaGasPDFReal n β (fun s ↦ V (a * s)) u = |a ^ n| * betaGasPDFReal n β V (a • u) := by
  have hC := (prod_prod_abs_rpow_pos n β ha).ne'
  rw [betaGasPDFReal_def, betaGasPDFReal_def, betaGasPartitionFunction_eq_mul_comp_mul n β V ha,
    betaGasWeight_smul]
  field_simp [pow_ne_zero n ha]

/-- **Dilation of the beta gas.** If `y` is distributed as the beta gas with potential
`s ↦ V (a s)` for `a ≠ 0`, then `a y` is distributed as the beta gas with potential `V`. For the
quadratic potential this identifies gases whose confinement differs by a constant factor. -/
theorem map_smul_betaGasMeasure_comp_mul (n : ℕ) (β : ℝ) (V : ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) :
    (betaGasMeasure n β (fun s ↦ V (a * s))).map (a • ·) = betaGasMeasure n β V := by
  let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.smul₀ a ha
  have he : ⇑e = (a • ·) := MeasurableEquiv.coe_smul₀ ha
  have hpdf : (fun u ↦ ENNReal.ofReal (betaGasPDFReal n β (fun s ↦ V (a * s)) u)) =
      ENNReal.ofReal |a ^ n| • (fun x ↦ ENNReal.ofReal (betaGasPDFReal n β V x)) ∘ e := by
    funext u
    rw [betaGasPDFReal_comp_mul n β V ha, ENNReal.ofReal_mul (abs_nonneg _), he]
    rfl
  rw [← he, betaGasMeasure_def, hpdf, withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    Measure.map_smul, e.measurableEmbedding.map_withDensity_comp, he,
    Measure.map_addHaar_smul _ ha, Module.finrank_fin_fun, withDensity_smul_measure, smul_smul,
    ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ (pow_ne_zero n ha), abs_one,
    ENNReal.ofReal_one, one_smul, betaGasMeasure_def]
  exact e.measurable.aemeasurable

/-- The rescaled quadratic potential `((n + 1) / n) s² / 2` becomes the standard one `s² / 2`
after the dilation `s ↦ √(n / (n + 1)) s`. -/
private theorem const_mul_sq_div_two_comp_mul_sqrt (hn : n ≠ 0) :
    (fun s : ℝ ↦ (n + 1) / n * ((√(n / (n + 1)) * s) ^ 2 / 2)) = fun s ↦ s ^ 2 / 2 := by
  funext s
  rw [mul_pow, sq_sqrt (by positivity)]
  field_simp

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
  have ha : √(n / (n + 1) : ℝ) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have h := map_smul_betaGasMeasure_comp_mul n β (fun s : ℝ ↦ (n + 1) / n * (s ^ 2 / 2)) ha
  rw [const_mul_sq_div_two_comp_mul_sqrt hn] at h
  exact h.symm

/-- **The largest particle of the Gaussian beta gas lies in `A` with small probability**
(Anderson, Guionnet and Zeitouni, proof of Theorem 2.6.6). For the quadratic potential `s² / 2`,
some particle of the `(n + 1)`-particle gas lies in `A` with probability at most
`(n + 1) ∫_A (Z' / Z) exp (-(β (n + 1) / 4) t²) E[∏ⱼ |t - √(n / (n + 1)) yⱼ|^β] dt`, where `Z` is
the partition function of the `(n + 1)`-particle gas, `Z'` that of the `n`-particle gas with
potential `((n + 1) / n) s² / 2`, and `E` the expectation under the `n`-particle Gaussian gas. -/
theorem betaGasMeasure_sq_div_two_setOf_exists_mem_le_lintegral (hβ : 0 < β) (A : Set ℝ) :
    betaGasMeasure (n + 1) β (fun s ↦ s ^ 2 / 2) {x | ∃ i, x i ∈ A} ≤ (n + 1) * ∫⁻ t in A,
      ENNReal.ofReal (betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) /
          betaGasPartitionFunction (n + 1) β (fun s ↦ s ^ 2 / 2) *
            exp (-(β * (n + 1) / 2) * (t ^ 2 / 2))) *
        ∫⁻ y, ENNReal.ofReal (∏ j, |t - √(n / (n + 1)) * y j| ^ β)
          ∂betaGasMeasure n β (fun s ↦ s ^ 2 / 2) := by
  have hZ : 0 < betaGasPartitionFunction n β (fun s ↦ (n + 1) / n * (s ^ 2 / 2)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · exact betaGasPartitionFunction_pos_of_integrable 0 β _
        (betaGasWeight_zero_const_mul_sq_div_two β ▸ integrable_betaGasWeight_quadratic 0 hβ)
    have ha : √(n / (n + 1) : ℝ) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have h := betaGasPartitionFunction_eq_mul_comp_mul n β
      (fun s : ℝ ↦ (n + 1) / n * (s ^ 2 / 2)) ha
    rw [const_mul_sq_div_two_comp_mul_sqrt hn] at h
    rw [h]
    exact mul_pos (mul_pos (abs_pos.2 (pow_ne_zero n ha)) (prod_prod_abs_rpow_pos n β ha))
      (betaGasPartitionFunction_pos_of_integrable n β _ (integrable_betaGasWeight_quadratic n hβ))
  refine (betaGasMeasure_setOf_exists_mem_le_lintegral hZ A).trans_eq ?_
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [betaGasMeasure_const_mul_sq_div_two n β,
    lintegral_map (Finset.measurable_prod _ fun _ _ ↦ by fun_prop).ennreal_ofReal
      (measurable_const_smul _)]
  simp only [Pi.smul_apply, smul_eq_mul]

end TauCeti.Probability
