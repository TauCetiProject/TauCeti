/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Binomial.Chernoff
public import TauCeti.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.Moments.ConvolutionPower

/-!
# Exponential tails of subcritical exploration walks

Let `x₀, x₁, …` be independent with a common law `ν` on `ℕ`. The exploration walk of a branching
process with offspring law `ν`, or of a cluster of a random graph explored one vertex at a time,
is `1 + x₀ + ⋯ + x_{s-1} - s`; the process survives past time `t` only if this walk stays positive
up to time `t`, which forces `x₀ + ⋯ + x_{t-1} ≥ t`. This file bounds the probability of that
event when `ν` is a binomial law `Bin(n, p)` with `n p ≤ l` or a Poisson law `Po(r)` with `r ≤ l`,
for some `l ≤ 1`: it is at most

  `e^(-t I_l)`, where `I_l = l - 1 - log l`

is the Cramér rate of the Poisson law of mean `l` at `1` (for `l = 0` the bound is the trivial
`e^t`, as `log 0 = 0`). The proof is Chernoff's bound at the parameter `θ = -log l`
(`Measure.convolutionPower_real_ge_le_exp_mul_mgf_pow`): both laws have moment generating
function at most `exp (l (e^θ - 1)) = e^(1 - l)` there.

## Main results

* `MeasureTheory.Measure.infinitePi_forall_lt_one_add_sum_le_convolutionPower`: the walk stays
  positive up to time `t` with probability at most `ν^{*t}[t, ∞)`;
* `TauCeti.Probability.binomial_convolutionPower_real_Ici_le_exp_neg`,
  `TauCeti.Probability.poissonMeasure_convolutionPower_real_Ici_le_exp_neg`: the bound
  `ν^{*t}[t, ∞) ≤ e^(-t I_l)`;
* `TauCeti.Probability.infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg`,
  `TauCeti.Probability.infinitePi_poissonMeasure_real_forall_lt_one_add_sum_le_exp_neg`: the
  bound `e^(-t I_l)` for the walk itself.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press,
  2017, (4.3.10)–(4.3.12).
* R. Durrett, *Random Graph Dynamics*, Cambridge University Press, 2007, proof of Theorem 2.3.1.
-/

public section

open MeasureTheory ProbabilityTheory Real Finset

namespace MeasureTheory.Measure

/-- Under an infinite product of copies of a probability measure `ν` on `ℕ`, the exploration walk
`1 + x₀ + ⋯ + x_{s-1} - s` stays positive up to time `t` with probability at most the mass
`ν^{*t}[t, ∞)` that `t` independent samples of `ν` add up to at least `t`. -/
theorem infinitePi_forall_lt_one_add_sum_le_convolutionPower (ν : Measure ℕ)
    [IsProbabilityMeasure ν] (t : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      ν.convolutionPower t (Set.Ici t) := by
  have h := ν.infinitePi_setOf_sum_mem (range t) (T := Set.Ici t)
    MeasurableSet.of_discrete.nullMeasurableSet
  rw [card_range] at h
  rw [← h]
  -- At time `s = t` the walk is positive exactly when the first `t` samples add up to `≥ t`.
  exact measure_mono fun x hx ↦ Nat.lt_add_one_iff.1 (by simpa [add_comm] using hx t t.lt_add_one)

end MeasureTheory.Measure

namespace TauCeti.Probability

/-- Chernoff's bound at `θ = -log l`: if the moment generating function of a law `ν` on `ℕ` is at
most `e^(1 - l)` there, then `ν^{*t}[t, ∞) ≤ e^(-t I_l)`. For `l = 0` the bound is `e^t ≥ 1`, and
the assumptions on `ν` are not needed. -/
private lemma convolutionPower_real_Ici_le_exp_neg_of_mgf_le (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {l : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1)
    (hint : 0 < l → Integrable (fun x : ℝ ↦ exp (-log l * x)) (ν.map (Nat.cast : ℕ → ℝ)))
    (hmgf : 0 < l → mgf id (ν.map (Nat.cast : ℕ → ℝ)) (-log l) ≤ exp (1 - l)) (t : ℕ) :
    (ν.convolutionPower t).real (Set.Ici t) ≤ exp (-(t * (l - 1 - log l))) := by
  rcases hl.eq_or_lt with rfl | hl
  · exact measureReal_le_one.trans (one_le_exp (by simp))
  have hcast : AEMeasurable (Nat.cast : ℕ → ℝ) ν := measurable_from_nat.aemeasurable
  have hmgf' := hmgf hl
  rw [mgf_id_map hcast] at hmgf'
  have h := ν.convolutionPower_real_ge_le_exp_mul_mgf_pow (Nat.castAddMonoidHom ℝ)
    measurable_from_nat (neg_nonneg.2 (log_nonpos hl.le hl1))
    ((integrable_map_measure (by fun_prop) hcast).1 (hint hl)) t t
  have hset : {x : ℕ | (t : ℝ) ≤ Nat.castAddMonoidHom ℝ x} = Set.Ici t := by ext; simp
  rw [hset] at h
  refine h.trans ?_
  calc
    _ ≤ exp (-(-log l) * t) * exp (1 - l) ^ t := by
      gcongr
      · exact mgf_nonneg
      · simpa only [Nat.coe_castAddMonoidHom] using hmgf'
    _ = _ := by
      rw [← exp_natCast_mul, ← exp_add]
      congr 1
      ring

/-- For `0 < l ≤ 1` and `m ≤ l`, the Poisson exponent `m (e^(-log l) - 1)` is at most `1 - l`. -/
private lemma mul_exp_neg_log_sub_one_le {l m : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hm : m ≤ l) :
    m * (exp (-log l) - 1) ≤ 1 - l := by
  rw [exp_neg, exp_log hl]
  have h : 0 ≤ l⁻¹ - 1 := sub_nonneg.2 (one_le_inv_iff₀.2 ⟨hl, hl1⟩)
  calc m * (l⁻¹ - 1) ≤ l * (l⁻¹ - 1) := by gcongr
    _ = 1 - l := by field_simp

/-- **Exponential tail of a sum of binomial samples.** If `n p ≤ l ≤ 1`, then `t` independent
samples of `Bin(n, p)` add up to at least `t` with probability at most `e^(-t I_l)`, where
`I_l = l - 1 - log l`. -/
theorem binomial_convolutionPower_real_Ici_le_exp_neg {n : ℕ} {p : unitInterval} {l : ℝ}
    (hl1 : l ≤ 1) (hnp : n * (p : ℝ) ≤ l) (t : ℕ) :
    ((binomial n p).convolutionPower t).real (Set.Ici t) ≤ exp (-(t * (l - 1 - log l))) :=
  convolutionPower_real_Ici_le_exp_neg_of_mgf_le _
    ((mul_nonneg n.cast_nonneg p.property.1).trans hnp) hl1 (fun _ ↦ integrable_map_cast_binomial _)
    (fun hl ↦ (mgf_id_map_cast_binomial_le n p _).trans
      (exp_le_exp.2 (mul_exp_neg_log_sub_one_le hl hl1 hnp))) t

/-- **Exponential tail of a sum of Poisson samples.** If `r ≤ l ≤ 1`, then `t` independent samples
of `Po(r)` add up to at least `t` with probability at most `e^(-t I_l)`, where
`I_l = l - 1 - log l`. -/
theorem poissonMeasure_convolutionPower_real_Ici_le_exp_neg {r : NNReal} {l : ℝ}
    (hl1 : l ≤ 1) (hr : (r : ℝ) ≤ l) (t : ℕ) :
    ((poissonMeasure r).convolutionPower t).real (Set.Ici t) ≤ exp (-(t * (l - 1 - log l))) := by
  refine convolutionPower_real_Ici_le_exp_neg_of_mgf_le _ (r.coe_nonneg.trans hr) hl1
    (fun _ ↦ integrable_exp_mul_id_map_cast_poissonMeasure r _) (fun hl ↦ ?_) t
  rw [Function.id_def, mgf_id_map_cast_poissonMeasure, exp_le_exp]
  exact mul_exp_neg_log_sub_one_le hl hl1 hr

/-- **Exponential tail of a subcritical binomial exploration walk.** If `n p ≤ l ≤ 1`, then under
independent samples `x₀, x₁, …` of `Bin(n, p)` the walk `1 + x₀ + ⋯ + x_{s-1} - s` stays positive
up to time `t` with probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem infinitePi_binomial_real_forall_lt_one_add_sum_le_exp_neg {n : ℕ} {p : unitInterval}
    {l : ℝ} (hl1 : l ≤ 1) (hnp : n * (p : ℝ) ≤ l) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ binomial n p).real
        {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    ((binomial n p).infinitePi_forall_lt_one_add_sum_le_convolutionPower t)).trans
    (binomial_convolutionPower_real_Ici_le_exp_neg hl1 hnp t)

/-- **Exponential tail of a subcritical Poisson exploration walk.** If `r ≤ l ≤ 1`, then under
independent samples `x₀, x₁, …` of `Po(r)` the walk `1 + x₀ + ⋯ + x_{s-1} - s` stays positive up
to time `t` with probability at most `e^(-t I_l)`, where `I_l = l - 1 - log l`. -/
theorem infinitePi_poissonMeasure_real_forall_lt_one_add_sum_le_exp_neg {r : NNReal} {l : ℝ}
    (hl1 : l ≤ 1) (hr : (r : ℝ) ≤ l) (t : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r).real
        {x | ∀ s < t + 1, s < 1 + ∑ i ∈ range s, x i} ≤
      exp (-(t * (l - 1 - log l))) :=
  (ENNReal.toReal_mono (measure_ne_top _ _)
    ((poissonMeasure r).infinitePi_forall_lt_one_add_sum_le_convolutionPower t)).trans
    (poissonMeasure_convolutionPower_real_Ici_le_exp_neg hl1 hr t)

end TauCeti.Probability
