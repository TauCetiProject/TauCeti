/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.InfinitelyDivisible.Stable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.InfinitelyDivisible.IidArray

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
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_div_iff`: the same criterion for
  the normalized sums of an independent identically distributed sequence on any probability space.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_div_iff_iid`: these normalized
  sums converge in distribution to `ν` exactly when the sums of `n` independent draws from the law
  of `(X 0 - b n / n) / a n` do.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff`: the normalized sums of an
  independent sequence with law `μ` have the same limits in distribution as the normalized sums of
  draws from `μ` on the product spaces `Fin n → ℝ`.
* `ProbabilityTheory.iIndepFun.tendsto_cexp_mul_charFun_pow_prod_nhds`: if these normalized sums
  converge in distribution to `ν`, their characteristic functions converge jointly in `n` and in the
  argument.
* `ProbabilityTheory.iIndepFun.tendsto_norm_charFun_pow_prod_nhds`,
  `ProbabilityTheory.iIndepFun.tendsto_norm_charFun_pow_of_tendstoInDistribution`: if these
  normalized sums converge in distribution to `ν`, then `‖φ(s / a n)‖ ^ n → ‖ψ(t)‖` as `n → ∞` and
  `s → t`, in particular for `s = t`, where `φ` and `ψ` are the characteristic functions of `X 0`
  and `ν`.
* `MeasureTheory.TendstoInDistribution.not_isDegenerate_map`: if normalized sums of identically
  distributed variables converge in distribution to a law that is not a point mass, then the law of
  `X 0` is not a point mass.
* `ProbabilityTheory.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution`: if normalized
  sums of independent variables with law `μ` converge in distribution to `ν`, then `μ` lies in the
  domain of attraction of `ν`.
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

/-! ### Sums of an independent sequence -/

section Sequence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **Convergence of normalized sums through characteristic functions.** For independent
identically distributed `X 0, X 1, …` with sums `S n = X 0 + ⋯ + X (n - 1)`, the normalized sums
`(S n - b n) / a n` converge in distribution to `ν` exactly when
`exp (-i (b n / a n) t) φ(t / a n) ^ n → ψ(t)` for every `t`, where `φ` and `ψ` are the
characteristic functions of `X 0` and `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_div_iff
    [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure ν] {a b : ℕ → ℝ} :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
        (fun _ ↦ P) ν ↔
      ∀ t : ℝ, Tendsto (fun n ↦ cexp (-(b n / a n * t) * I) * charFun (P.map (X 0)) (t / a n) ^ n)
        atTop (𝓝 (charFun ν t)) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id,
    Measure.map_id]
  simp_rw [hindep.charFun_map_sum_range_sub_div hident]

/-- **Normalized sums as the sums of the rows of an array.** Let `X 0, X 1, …` be independent
identically distributed real random variables. The normalized sums
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converge in distribution to `ν` exactly when the sums of `n`
independent draws from the law of `(X 0 - b n / n) / a n` do. For `n ≥ 1` the two sums have the same
law. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_div_iff_iid
    [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure ν] {a b : ℕ → ℝ} :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
        (fun _ ↦ P) ν ↔
      TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ ∑ i, x i) atTop id
        (fun n ↦ Measure.pi fun _ ↦ (P.map (X 0)).map fun x ↦ (x - b n / n) / a n) ν := by
  rw [hindep.tendstoInDistribution_sum_range_sub_div_iff hident,
    tendstoInDistribution_iid_iff_tendsto_charFun_pow]
  refine forall_congr' fun t ↦ tendsto_congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Measure.charFun_map_sub_div, mul_pow, ← exp_natCast_mul]
  congr 2
  push_cast
  field_simp

/-- **Sums of a sequence and sums on product spaces.** Let `X 0, X 1, …` be independent random
variables with law `μ`. The normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` converge in
distribution to `ν` exactly when the normalized sums of the `n` coordinates of `Fin n → ℝ`, under
the product of `n` copies of `μ`, do. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) :
    TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - b n) / a n) atTop id
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) ν ↔
      TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
        (fun _ ↦ P) ν := by
  rw [hindep.tendstoInDistribution_sum_range_sub_div_iff fun i ↦ (hlaw i).identDistrib (hlaw 0),
    tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id,
    Measure.map_id, (hlaw 0).map_eq]
  simp_rw [charFun_map_pi_sum_sub_div]

/-- If the normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically
distributed random variables converge in distribution to `ν`, then their characteristic functions
`exp (-i (b n / a n) s) φ(s / a n) ^ n` converge to `ψ(t)` as `n → ∞` and `s → t` jointly, for every
`t`, where `φ` and `ψ` are the characteristic functions of `X 0` and `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_cexp_mul_charFun_pow_prod_nhds
    [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (t : ℝ) :
    Tendsto (fun x : ℕ × ℝ ↦ cexp (-(b x.1 / a x.1 * x.2) * I) *
      charFun (P.map (X 0)) (x.2 / a x.1) ^ x.1) (atTop ×ˢ 𝓝 t) (𝓝 (charFun ν t)) := by
  have h := tendsto_charFun_apply_of_tendsto (hconv.tendsto.comp tendsto_fst)
    (tendsto_snd (f := atTop) (g := 𝓝 t))
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure, Measure.map_id] at h
  exact h.congr fun x ↦ hindep.charFun_map_sum_range_sub_div hident _ _ _ _

/-- If the normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically
distributed random variables converge in distribution to `ν`, then `‖φ(s / a n)‖ ^ n → ‖ψ(t)‖` as
`n → ∞` and `s → t` jointly, for every `t`, where `φ` and `ψ` are the characteristic functions of
`X 0` and `ν`. The centering `b` does not enter. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norm_charFun_pow_prod_nhds
    [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (t : ℝ) :
    Tendsto (fun x : ℕ × ℝ ↦ ‖charFun (P.map (X 0)) (x.2 / a x.1)‖ ^ x.1) (atTop ×ˢ 𝓝 t)
      (𝓝 ‖charFun ν t‖) := by
  refine (hindep.tendsto_cexp_mul_charFun_pow_prod_nhds hident hconv t).norm.congr fun x ↦ ?_
  rw [← hindep.charFun_map_sum_range_sub_div hident,
    hindep.norm_charFun_map_sum_range_sub_div hident]

/-- If the normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically
distributed random variables converge in distribution to `ν`, then
`‖φ(t / a n)‖ ^ n → ‖ψ(t)‖` for every `t`, where `φ` and `ψ` are the characteristic functions of
`X 0` and `ν`. The centering `b` does not enter. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norm_charFun_pow_of_tendstoInDistribution
    [IsProbabilityMeasure P] (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (t : ℝ) :
    Tendsto (fun n ↦ ‖charFun (P.map (X 0)) (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖) :=
  (hindep.tendsto_norm_charFun_pow_prod_nhds hident hconv t).comp
    (tendsto_id.prodMk tendsto_const_nhds)

/-- **Summands attracted to a law that is not a point mass are not constant.** Let `X 0, X 1, …` be
identically distributed real random variables, and suppose that
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to a law that is not a point mass, for
some real constants `a n` and `b n`. Then the law of `X 0` is not a point mass. Independence is not
needed. -/
theorem _root_.MeasureTheory.TendstoInDistribution.not_isDegenerate_map
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : ¬ IsDegenerate ν) :
    ¬ IsDegenerate (P.map (X 0)) := by
  refine fun hdeg ↦ hν (isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦ ?_)
  -- If `X 0` is almost surely equal to a constant `c`, then so is every `X i`.
  obtain ⟨c, hc⟩ := isDegenerate_iff.1 hdeg
  have hXc (i : ℕ) : X i =ᵐ[P] fun _ ↦ c :=
    HasLaw.ae_eq_of_dirac ⟨(hident i).aemeasurable_fst, (hident i).map_eq.trans hc⟩
  -- The normalized sums are then almost surely constant, so their characteristic functions have
  -- modulus one.
  have hmap (n : ℕ) : P.map (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) =
      Measure.dirac ((n * c - b n) / a n) := by
    refine (hasLaw_dirac_of_ae_eq ?_).map_eq
    filter_upwards [ae_all_iff.2 hXc] with ω hω
    simp [hω]
  have hlim := (hconv.tendsto_charFun t).norm
  simp only [hmap, (isDegenerate_dirac _).norm_charFun_eq_one, Measure.map_id] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- **The domain of attraction through random variables.** Let `X 0, X 1, …` be independent random
variables with law `μ`, and let `a n > 0` for large `n`. If `(X 0 + ⋯ + X (n - 1) - b n) / a n`
converges in distribution to `ν`, then `μ` lies in the domain of attraction of `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℕ → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) μ P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    IsInDomainOfAttraction μ ν := by
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P := (hlaw i).identDistrib (hlaw 0)
  -- The norming constants may be changed for finitely many `n`.
  refine isInDomainOfAttraction_iff_tendsto_charFun.2 ⟨fun n ↦ if 0 < a n then a n else 1, b,
    fun n ↦ by dsimp only; split_ifs <;> simp [*], fun t ↦ ?_⟩
  refine ((hindep.tendstoInDistribution_sum_range_sub_div_iff hident).1 hconv t).congr'
    (ha.mono fun n hn ↦ ?_)
  simp only [ite_eq_left hn, (hlaw 0).map_eq]

end Sequence

/-! ### Stable laws are the limits -/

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
