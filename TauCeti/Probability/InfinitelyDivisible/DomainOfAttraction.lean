/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Stable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Independence.CharacteristicFunction

/-!
# Stable laws as limits of normalized sums

A probability law `μ` on `ℝ` lies in the *domain of attraction* of a law `ν`
(`TauCeti.IsInDomainOfAttraction μ ν`) when, for some norming constants `a n > 0` and centering
constants `b n`, the normalized sums `(S n - b n) / a n` converge in distribution to `ν`, where
`S n` is the sum of `n` independent draws from `μ`. The draws are the coordinates of the product
space `Fin n → ℝ` under `Measure.pi`.

The stable laws are exactly the nondegenerate laws with a nonempty domain of attraction. A stable
law attracts itself: the stability relation `S n = a n X + b n` in law makes `(S n - b n) / a n`
have the law of `X`. Conversely, if `(S n - b n) / a n → ν` and `k ≥ 1`, then `S (k n)` is the sum
of `k` independent copies of `S n`, so an affine image of the law of `k` independent copies of
`(S n - b n) / a n` converges to `ν`, while that law converges to the law of `k` independent draws
from `ν`. The convergence of types theorem identifies the two limits up to an affine map, which is
the stability relation for `k`.

## Main definitions

* `TauCeti.IsInDomainOfAttraction μ ν`: `μ` lies in the domain of attraction of `ν`.

## Main results

* `TauCeti.isInDomainOfAttraction_iff_tendsto_charFun`: the domain of attraction in terms of
  characteristic functions.
* `ProbabilityTheory.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution`: if normalized
  sums of independent variables with law `μ` converge in distribution to `ν`, then `μ` lies in the
  domain of attraction of `ν`.
* `ProbabilityTheory.iIndepFun.tendsto_abs_norming_atTop`: if normalized sums of independent copies
  of a random variable that is not almost surely constant, with norming constants `a n ≠ 0` for
  large `n`, converge in distribution, then `|a n| → ∞`.
* `TauCeti.IsStableLaw.isInDomainOfAttraction_self`: a stable law lies in its own domain of
  attraction.
* `TauCeti.IsInDomainOfAttraction.isStableLaw`: a nondegenerate law that attracts some law is
  stable.
* `TauCeti.isStableLaw_iff_exists_isInDomainOfAttraction`: a nondegenerate law is stable exactly
  when its domain of attraction is nonempty.

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Definition 16.26 and Theorem 16.27, p. 387.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.8.8.
* V. V. Petrov, *Sums of Independent Random Variables*, Ergebnisse der Mathematik 82, Springer,
  1975, Theorem IV.10, p. 88.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Complex
open scoped Topology

namespace TauCeti

variable {μ ν : Measure ℝ}

/-- A law `μ` on `ℝ` lies in the **domain of attraction** of a law `ν` when there are norming
constants `a n > 0` and centering constants `b n` such that `(S n - b n) / a n` converges in
distribution to `ν`, where `S n` is the sum of `n` independent draws from `μ`. -/
def IsInDomainOfAttraction (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Prop :=
  ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
    TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - b n) / a n) atTop id
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) ν

/-- Unfolding of `TauCeti.IsInDomainOfAttraction`: `μ` lies in the domain of attraction of `ν`
exactly when `(S n - b n) / a n` converges in distribution to `ν` for some `a n > 0` and
`b n`. -/
theorem isInDomainOfAttraction_iff [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsInDomainOfAttraction μ ν ↔ ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
      TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - b n) / a n) atTop id
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) ν :=
  Iff.rfl

/-- The characteristic function of the normalized sum `(S n - b) / a` of `n` independent draws
from `μ` is `exp (-i (b / a) t) φ(t / a) ^ n`, where `φ` is the characteristic function of `μ`.
The identity holds for every σ-finite `μ`, with the image of the product measure in place of a
law. -/
theorem charFun_map_pi_sum_sub_div (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ)
    (a b t : ℝ) :
    charFun ((Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ (∑ i, x i - b) / a) t =
      cexp (-(b / a * t) * I) * charFun μ (t / a) ^ n := by
  have hf : (fun x : Fin n → ℝ ↦ (∑ i, x i - b) / a) =
      (fun s ↦ (s - b) / a) ∘ fun x ↦ ∑ i, x i := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), ← iidSumLaw_def,
    Measure.charFun_map_sub_div, charFun_iidSumLaw]

/-- **The domain of attraction through characteristic functions.** `μ` lies in the domain of
attraction of `ν` exactly when, for some `a n > 0` and `b n`,
`exp (-i (b n / a n) t) φ(t / a n) ^ n → ψ(t)` for every `t`, where `φ` and `ψ` are the
characteristic functions of `μ` and `ν`. -/
theorem isInDomainOfAttraction_iff_tendsto_charFun [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IsInDomainOfAttraction μ ν ↔ ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧ ∀ t : ℝ,
      Tendsto (fun n ↦ cexp (-(b n / a n * t) * I) * charFun μ (t / a n) ^ n) atTop
        (𝓝 (charFun ν t)) := by
  refine exists₂_congr fun a b ↦ and_congr_right fun _ ↦ ?_
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id,
    Measure.map_id]
  simp_rw [charFun_map_pi_sum_sub_div]

/-- **The domain of attraction through random variables.** Let `X 0, X 1, …` be independent random
variables with law `μ`, and let `a n > 0` for large `n`. If `(X 0 + ⋯ + X (n - 1) - b n) / a n`
converges in distribution to `ν`, then `μ` lies in the domain of attraction of `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    IsInDomainOfAttraction μ ν := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hlaw i).aemeasurable
  -- The norming constants may be changed for finitely many `n`.
  refine isInDomainOfAttraction_iff_tendsto_charFun.2 ⟨fun n ↦ if 0 < a n then a n else 1, b,
    fun n ↦ by dsimp only; split_ifs <;> simp [*], fun t ↦ ?_⟩
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id,
    Measure.map_id] at hconv
  refine (hconv t).congr' (ha.mono fun n hn ↦ ?_)
  have hpi : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ ↦ μ) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hlaw i
  simp only [ite_eq_left hn]
  rw [← charFun_map_pi_sum_sub_div, ← hpi.map_eq,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hpi.aemeasurable]
  simp only [Function.comp_def, Finset.sum_range]

/-- **Norming constants tend to infinity.** Let `X 0, X 1, …` be independent identically distributed
real random variables whose law is not a point mass, and let `a n ≠ 0` for large `n`. If
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution, then `|a n| → ∞`. The limit law may
be a point mass, and the signs of the `a n` and the centering constants `b n` are arbitrary. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_abs_norming_atTop
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : ¬ IsDegenerate (P.map (X 0)))
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ |a n|) atTop atTop := by
  refine tendsto_abs_atTop_of_tendsto_norm_charFun_pow_prod_nhds hX ha ?_
  simpa [hindep.norm_charFun_map_sum_range_sub_div hident] using
    (tendsto_charFun_apply_of_tendsto (hconv.tendsto.comp tendsto_fst)
      (tendsto_snd (f := atTop) (g := 𝓝 (0 : ℝ)))).norm

/-- **Self-attraction.** A stable law lies in its own domain of attraction: if the sum `S n` of
`n` independent draws has the law of `a n X + b n`, then `(S n - b n) / a n` has the law of
`X`. -/
theorem IsStableLaw.isInDomainOfAttraction_self [IsProbabilityMeasure ν] (h : IsStableLaw ν) :
    IsInDomainOfAttraction ν ν := by
  have hab : ∀ n : ℕ, ∃ a > 0, ∃ b : ℝ, 0 < n →
      ∀ t : ℝ, charFun ν t ^ n = cexp (b * t * I) * charFun ν (a * t) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, one_pos, 0, fun h ↦ absurd h (lt_irrefl 0)⟩
    · obtain ⟨a, ha, b, hb⟩ := (isStableLaw_iff_charFun.1 h).2.2 n hn
      exact ⟨a, ha, b, fun _ ↦ hb⟩
  choose a ha b hb using hab
  refine isInDomainOfAttraction_iff_tendsto_charFun.2 ⟨a, b, ha, fun t ↦ ?_⟩
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
  have hat : a n * (t / a n) = t := by field_simp [(ha n).ne']
  have hexp : -((b n : ℂ) / a n * t) * I + b n * ((t / a n : ℝ) : ℂ) * I = 0 := by
    push_cast
    ring
  simp only
  rw [hb n hn, hat, ← mul_assoc, ← Complex.exp_add, hexp, Complex.exp_zero, one_mul]

/-- The characteristic-function identity behind `TauCeti.IsInDomainOfAttraction.isStableLaw`:
with `ψ n t = exp (-i (b n / a n) t) φ(t / a n) ^ n`, `c = a n / a (k n)` and
`d = (k b n - b (k n)) / a (k n)`, one has `ψ n (c t) ^ k exp (i d t) = ψ (k n) t`. -/
private theorem charFun_pow_mul_exp_eq (φ : ℝ → ℂ) {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (b : ℕ → ℝ) (k n : ℕ) (t : ℝ) :
    (cexp (-((b n : ℂ) / a n * ((a n / a (k * n) * t : ℝ) : ℂ)) * I) *
        φ (a n / a (k * n) * t / a n) ^ n) ^ k *
        cexp (((k * b n - b (k * n)) / a (k * n) * t : ℝ) * I) =
      cexp (-((b (k * n) : ℂ) / a (k * n) * t) * I) * φ (t / a (k * n)) ^ (k * n) := by
  have han : (a n : ℂ) ≠ 0 := ofReal_ne_zero.2 (ha n)
  have hakn : (a (k * n) : ℂ) ≠ 0 := ofReal_ne_zero.2 (ha (k * n))
  have harg : a n / a (k * n) * t / a n = t / a (k * n) := by
    field_simp [ha n, ha (k * n)]
  have hexp : cexp (-((b (k * n) : ℂ) / a (k * n) * t) * I) =
      cexp (k * (-((b n : ℂ) / a n * ((a n / a (k * n) * t : ℝ) : ℂ)) * I)) *
        cexp (((k * b n - b (k * n)) / a (k * n) * t : ℝ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [mul_pow, ← Complex.exp_natCast_mul, ← pow_mul, harg, mul_comm n k, hexp]
  ring

/-- **Limits of normalized sums are stable.** If `μ` lies in the domain of attraction of a
nondegenerate law `ν`, then `ν` is stable. -/
theorem IsInDomainOfAttraction.isStableLaw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : IsInDomainOfAttraction μ ν) (hν : ¬ IsDegenerate ν) : IsStableLaw ν := by
  -- For `k ≥ 1`, an affine image of the law of `k` independent copies of `(S n - b n) / a n` is
  -- the law of `(S (k n) - b (k n)) / a (k n)`, and the convergence of types theorem turns the
  -- two limits into the stability relation for `k`.
  obtain ⟨a, b, ha, hφ⟩ := isInDomainOfAttraction_iff_tendsto_charFun.1 h
  refine isStableLaw_iff_charFun.2 ⟨inferInstance, hν, fun k hk ↦ ?_⟩
  -- The law of the normalized sum `(S n - b n) / a n`.
  let ρ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ((Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ (∑ i, x i - b n) / a n).toProbabilityMeasure
  have hρ : ∀ n t, charFun (ρ n : Measure ℝ) t =
      cexp (-(b n / a n * t) * I) * charFun μ (t / a n) ^ n := fun n t ↦ by
    simp only [ρ, Measure.coe_toProbabilityMeasure, charFun_map_pi_sum_sub_div]
  -- The law of `k` independent copies of the normalized sum, and its limit.
  let P : ℕ → ProbabilityMeasure ℝ := fun n ↦ (iidSumLaw (ρ n : Measure ℝ) k).toProbabilityMeasure
  let P₀ : ProbabilityMeasure ℝ := (iidSumLaw ν k).toProbabilityMeasure
  let ν₀ : ProbabilityMeasure ℝ := ν.toProbabilityMeasure
  have hP : Tendsto P atTop (𝓝 P₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    simp only [P, P₀, Measure.coe_toProbabilityMeasure, charFun_iidSumLaw, hρ]
    exact (hφ t).pow k
  -- An affine image of `P n` is the law of `(S (k n) - b (k n)) / a (k n)`.
  have hk' : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_id.const_mul_atTop' hk
  have hQ : Tendsto (fun n ↦ affineMap (P n) (a n / a (k * n))
      ((k * b n - b (k * n)) / a (k * n))) atTop (𝓝 ν₀) := by
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t ↦ ?_
    refine ((hφ t).comp hk').congr fun n ↦ ?_
    simp only [Function.comp_apply, charFun_affineMap, P, Measure.coe_toProbabilityMeasure,
      charFun_iidSumLaw, hρ]
    exact (charFun_pow_mul_exp_eq (charFun μ) (fun n ↦ (ha n).ne') b k n t).symm
  obtain ⟨a₀, b₀, ha₀, -, -, hν₀⟩ := convergence_of_types
    (fun n ↦ div_nonneg (ha n).le (ha (k * n)).le) hP hQ
    (by simpa [P₀] using not_isDegenerate_iidSumLaw hν hk) (by simpa [ν₀] using hν)
  -- `ψ(t) = ψ(a₀ t) ^ k exp (i b₀ t)`, which at `t / a₀` is the stability relation.
  refine ⟨a₀⁻¹, inv_pos.2 ha₀, -(b₀ / a₀), fun t ↦ ?_⟩
  have := congrArg (fun ρ : ProbabilityMeasure ℝ ↦ charFun (ρ : Measure ℝ) (a₀⁻¹ * t)) hν₀
  simp only [ν₀, P₀, Measure.coe_toProbabilityMeasure, charFun_affineMap, charFun_iidSumLaw,
    mul_inv_cancel_left₀ ha₀.ne'] at this
  rw [this, mul_left_comm, ← Complex.exp_add]
  have : ((-(b₀ / a₀) : ℝ) : ℂ) * t * I + ((b₀ * (a₀⁻¹ * t) : ℝ) : ℂ) * I = 0 := by
    push_cast
    ring
  rw [this, Complex.exp_zero, mul_one]

/-- **Stable laws are exactly the limits of normalized sums.** A nondegenerate law is stable
exactly when it attracts some law. -/
theorem isStableLaw_iff_exists_isInDomainOfAttraction [IsProbabilityMeasure ν]
    (hν : ¬ IsDegenerate ν) :
    IsStableLaw ν ↔ ∃ μ : Measure ℝ, ∃ _ : IsProbabilityMeasure μ, IsInDomainOfAttraction μ ν :=
  ⟨fun h ↦ ⟨ν, inferInstance, h.isInDomainOfAttraction_self⟩,
    fun ⟨_, _, h⟩ ↦ h.isStableLaw hν⟩

end TauCeti
