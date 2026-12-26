/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming

/-!
# The norming constants of a domain of attraction and the second moment

Let `X 0, X 1, …` be independent identically distributed real random variables with sums
`S n = X 0 + ⋯ + X (n - 1)`, and suppose that `(S n - b n) / a n`, with `a n > 0` for large `n`,
converges in distribution to a law `ν`. This file compares the norming constants `a n` with the
scale `√n` of the central limit theorem.

* If the `X i` have an infinite second moment, then `a n / √n → ∞`, whatever the limit `ν`, a point
  mass included. In particular `√n` is not a sequence of norming constants: no centering makes
  `(S n - b n) / √n` converge in distribution.
* If the `X i` have a finite second moment and `ν` is not a point mass, then `ν` is a normal law and
  `a n / √n → σ / τ`, where `σ²` and `τ²` are the variances of `X 0` and of `ν`.

So, when `ν` is not a point mass, the second moment is finite exactly when `a n = O(√n)`. If `ν` is
a normal law and `a n = √n L(n)`, then the slowly varying factor `L` has a finite positive limit
when the second moment is finite, and tends to infinity along the integers when it is infinite. The
second case occurs: if `x² P(|X 0| > x) → 1`, then `S n`, centered at its mean and divided by
`√(n log n)`, is asymptotically standard normal.

## Proof

Let `φ` and `ψ` be the characteristic functions of `X 0` and `ν`, so that
`‖φ(t / a n)‖ ^ n → ‖ψ(t)‖`. If the second moment is infinite, `(1 - ‖φ(u)‖ ^ 2) / u ^ 2 → ∞` as
`u → 0`. Fix `t ≠ 0` with `ψ(t) ≠ 0`. As `|a n| → ∞`, taking `u = t / a n` shows that `n / a n ^ 2`
tends to `0`, since otherwise `‖φ(t / a n)‖ ^ n` would come close to `0`. If the second moment is
finite, the central limit theorem gives a second normalization of `S n` that converges in
distribution, and the convergence of types theorem compares the two.

## Main results

* `TauCeti.tendsto_abs_div_sqrt_atTop_of_tendsto_norm_charFun_pow`: `|a n| / √n → ∞` for a law with
  an infinite second moment and a real sequence `a`, nonzero for large `n`, along which the moduli
  converge.
* `ProbabilityTheory.iIndepFun.tendsto_norming_div_sqrt_atTop`: `a n / √n → ∞` when the second
  moment is infinite.
* `ProbabilityTheory.iIndepFun.tendsto_norming_div_sqrt`: the limit of `a n / √n` when the second
  moment is finite and `ν` is not a point mass.
* `ProbabilityTheory.iIndepFun.exists_eq_gaussianReal_of_memLp_two`,
  `TauCeti.IsInDomainOfAttraction.exists_eq_gaussianReal_of_memLp_two`: when the second moment is
  finite, the limit is a normal law or a point mass.
* `ProbabilityTheory.iIndepFun.index_eq_two_of_memLp_two`,
  `TauCeti.IsInDomainOfAttraction.index_eq_two_of_memLp_two`: when the second moment is finite, a
  stable limit has index `2`.
* `ProbabilityTheory.iIndepFun.memLp_two_iff_isBigO_norming`: for `ν` not a point mass, the second
  moment is finite exactly when `a n = O(√n)`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters-Noordhoff, 1971, Chapter II, §6, for the domains of attraction of the stable laws.
-/

public section

noncomputable section

open Asymptotics MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TauCeti

/-- Let `μ` be a probability law on `ℝ` with an infinite second moment. If
`‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` for every `t`, with `a n ≠ 0` for large `n`, then
`|a n| / √n → ∞`. The limit `ν` may be a point mass. -/
theorem tendsto_abs_div_sqrt_atTop_of_tendsto_norm_charFun_pow {μ ν : Measure ℝ} {a : ℕ → ℝ}
    [IsProbabilityMeasure μ] (hμ : ¬ MemLp id 2 μ) (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (h : ∀ t, Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖)) :
    Tendsto (fun n : ℕ ↦ |a n| / √n) atTop atTop := by
  have hdeg : ¬ IsDegenerate μ := by
    rw [isDegenerate_iff]
    rintro ⟨c, rfl⟩
    exact hμ (memLp_dirac (by simp))
  have htop := tendsto_abs_atTop_of_tendsto_norm_charFun_pow_of_ne_zero hdeg ha h
  have : IsProbabilityMeasure ν :=
    ν.norm_charFun_zero_eq_one_iff.1 (tendsto_nhds_unique (h 0) (by simp))
  -- Fix a frequency `t ≠ 0` with `ψ(t) ≠ 0`; then `q ≤ ‖φ(t / a n)‖ ^ n` for large `n`.
  obtain ⟨t, hψ, ht⟩ : ∃ t, charFun ν t ≠ 0 ∧ t ≠ 0 := by
    have hcont : Tendsto (charFun ν) (𝓝 0) (𝓝 1) := by
      simpa using (continuous_charFun_of_opensMeasurableSpace (μ := ν)).tendsto 0
    exact (((hcont.eventually_ne one_ne_zero).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  obtain ⟨q, hq, hqψ⟩ := exists_between (norm_pos_iff.2 hψ)
  have hqlt : q < 1 := hqψ.trans_le (norm_charFun_le_one t)
  have hlog : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq hqlt)
  refine tendsto_atTop.2 fun K ↦ ?_
  -- Near `0`, `M u ^ 2 ≤ 1 - ‖φ(u)‖ ^ 2`, for a constant `M` that is large compared to `K`.
  obtain ⟨δ, hδ, hM⟩ := exists_mul_sq_le_one_sub_norm_charFun_sq hμ
    (K ^ 2 * (2 * -Real.log q) / t ^ 2)
  filter_upwards [(h t).eventually_const_lt hqψ, htop.eventually_gt_atTop (|t| / δ),
    ha, eventually_gt_atTop 0] with n hn hnδ hn0 hnpos
  have hφ := hM (t / a n) (by rwa [abs_div, div_lt_comm₀ (abs_pos.2 hn0) hδ])
  have hφ0 : 0 < ‖charFun μ (t / a n)‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h0 ↦ hq.not_gt ?_
    rwa [h0, zero_pow hnpos.ne'] at hn
  -- Taking logarithms, `K ^ 2 n ≤ a n ^ 2`.
  have hlogφ : Real.log q < n * Real.log ‖charFun μ (t / a n)‖ := by
    simpa using Real.log_lt_log hq hn
  have hle := Real.log_le_sub_one_of_pos (pow_pos hφ0 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hnpos
  have hsq : K ^ 2 * n ≤ a n ^ 2 := by
    have hM' : K ^ 2 * (2 * -Real.log q) / t ^ 2 * (t / a n) ^ 2 =
        2 * -Real.log q * (K ^ 2 / a n ^ 2) := by field_simp
    have h1 : n * (K ^ 2 / a n ^ 2) ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ hlog
      nlinarith [mul_le_mul_of_nonneg_left (hM' ▸ hφ) hn'.le]
    rwa [← mul_div_assoc, div_le_one (by positivity), mul_comm] at h1
  rw [le_div_iff₀ (Real.sqrt_pos.2 hn')]
  refine (le_abs_self _).trans (sq_le_sq.1 ?_)
  rwa [mul_pow, Real.sq_sqrt hn'.le]

/-! ### Independent sequences -/

section Sequence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ℕ → Ω → ℝ} {a b : ℕ → ℝ}

/-- If the `X i` have an infinite second moment and `(S n - b n) / a n` converges in distribution,
with `a n ≠ 0` for large `n`, then `|a n| / √n → ∞`. -/
private theorem tendsto_abs_div_sqrt_atTop (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : ¬ MemLp (X 0) 2 P)
    (ha : ∀ᶠ n in atTop, a n ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n : ℕ ↦ |a n| / √n) atTop atTop := by
  have hX0 := (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX0).2 ‹_›
  refine tendsto_abs_div_sqrt_atTop_of_tendsto_norm_charFun_pow ?_ ha
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)
  rwa [memLp_map_measure_iff aestronglyMeasurable_id hX0]

/-- **Norming constants for an infinite second moment.** Let `X 0, X 1, …` be independent
identically distributed real random variables with an infinite second moment and sums `S n`. If
`(S n - b n) / a n` converges in distribution, with `a n > 0` for large `n`, then `a n / √n → ∞`.
The limit in distribution may be any law, in particular a point mass. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norming_div_sqrt_atTop (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : ¬ MemLp (X 0) 2 P)
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n : ℕ ↦ a n / √n) atTop atTop :=
  (tendsto_abs_div_sqrt_atTop hindep hident hX (ha.mono fun _ ↦ ne_of_gt) hconv).congr'
    (ha.mono fun n hn ↦ by rw [abs_of_pos hn])

/-- The central limit theorem with arbitrary signs: `± (S n - n E X 0) / √n` converges in
distribution to `N(0, σ²)`, whatever the choice of the sign for each `n`. -/
private theorem tendstoInDistribution_ite_sum_sub_div_sqrt (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) (p : ℕ → Prop)
    [DecidablePred p] :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (if p n then ∑ i ∈ Finset.range n, X i ω - n * P[X 0]
      else -(∑ i ∈ Finset.range n, X i ω - n * P[X 0])) / √n) atTop id (fun _ ↦ P)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
  have hpos := tendstoInDistribution_inv_sqrt_mul_sum_sub .id hX hindep hident
  have hlaw : HasLaw (fun x ↦ -x) (gaussianReal 0 Var[X 0; P].toNNReal)
      (gaussianReal 0 Var[X 0; P].toNNReal) :=
    ⟨by fun_prop, by rw [gaussianReal_map_neg, neg_zero]⟩
  have hneg := ((tendstoInDistribution_inv_sqrt_mul_sum_sub hlaw hX hindep
    hident).continuous_comp continuous_neg).congr (T := id) (fun _ ↦ .rfl)
      (.of_forall fun x ↦ neg_neg x)
  refine (hpos.if' (p := p) hneg).congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
  split_ifs
  · exact inv_mul_eq_div _ _
  · simp only [Function.comp_apply, neg_div, inv_mul_eq_div]

/-- The conclusions for a finite second moment, for constants `a n` of any sign: the limit is a
normal law `N(m, v)` with `v ≠ 0`, and `|a n| / √n → √(Var (X 0) / v)`. -/
private theorem exists_eq_gaussianReal_and_tendsto_abs_div_sqrt (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ ν = gaussianReal m v ∧
      Tendsto (fun n : ℕ ↦ |a n| / √n) atTop (𝓝 √(Var[X 0; P] / v)) := by
  have hψ := hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv
  have hσ : Var[X 0; P].toNNReal ≠ 0 := by
    refine (Real.toNNReal_pos.2 ((variance_nonneg _ _).lt_of_ne' fun h0 ↦ ?_)).ne'
    refine not_isDegenerate_of_tendsto_norm_charFun_pow hν hψ (isDegenerate_iff.2 ⟨P[X 0], ?_⟩)
    rw [Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX h0), Measure.map_const]
    simp
  have ha0 : ∀ᶠ n in atTop, 0 < |a n| :=
    (tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν hψ).eventually_gt_atTop 0
  -- The sums `± (S n - n E X 0)`, with the sign of `a n`, have a limit in distribution when divided
  -- by `√n`, by the central limit theorem, and when suitably centered and divided by `|a n|`.
  let Y (n : ℕ) (ω : Ω) : ℝ := if 0 ≤ a n then ∑ i ∈ Finset.range n, X i ω - n * P[X 0]
    else -(∑ i ∈ Finset.range n, X i ω - n * P[X 0])
  have h1 : TendstoInDistribution (fun (n : ℕ) ω ↦ (Y n ω - 0) / √n) atTop id (fun _ ↦ P)
      (gaussianReal 0 Var[X 0; P].toNNReal) := by
    simpa only [sub_zero] using
      tendstoInDistribution_ite_sum_sub_div_sqrt hindep hident hX fun n ↦ 0 ≤ a n
  have h2 : TendstoInDistribution (fun n ω ↦ (Y n ω - (if 0 ≤ a n then b n - n * P[X 0]
      else -(b n - n * P[X 0]))) / |a n|) atTop id (fun _ ↦ P) ν := by
    refine hconv.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
    simp only [Y]
    split_ifs with h
    · rw [abs_of_nonneg h, sub_sub_sub_cancel_right]
    · rw [abs_of_neg (not_le.1 h), div_neg]
      ring
  obtain ⟨c, d, hc, hca, -, hmap⟩ := h1.exists_tendsto_div_and_map_eq h2
    ((eventually_gt_atTop 0).mono fun n hn ↦ by positivity) ha0
    (by simpa using (isStableLawWithIndex_two_gaussianReal 0 hσ).not_isDegenerate)
    (by simpa using hν)
  refine ⟨d, .mk (c ^ 2) (sq_nonneg c) * Var[X 0; P].toNNReal, ?_, ?_, ?_⟩
  · exact mul_ne_zero (fun h ↦ hc.ne' (by simpa using congrArg NNReal.toReal h)) hσ
  · simpa [add_comm] using hmap
  · have hv : Var[X 0; P] ≠ 0 := fun h0 ↦ hσ (by simp [h0])
    have hlim : √(Var[X 0; P] / (NNReal.mk (c ^ 2) (sq_nonneg c) * Var[X 0; P].toNNReal : ℝ≥0)) =
        c⁻¹ := by
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (variance_nonneg _ _),
        div_mul_cancel_right₀ hv, ← inv_pow, Real.sqrt_sq (inv_nonneg.2 hc.le)]
    rw [hlim]
    exact (hca.inv₀ hc.ne').congr fun n ↦ inv_div _ _

/-- **The limit laws for a finite second moment are normal.** Let `X 0, X 1, …` be independent
identically distributed real random variables with a finite second moment and sums `S n`. If
`(S n - b n) / a n` converges in distribution to a law `ν` that is not a point mass, then `ν` is a
normal law. No sign of the `a n` is assumed. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_eq_gaussianReal_of_memLp_two
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ ν = gaussianReal m v := by
  obtain ⟨m, v, hv, hνv, -⟩ :=
    exists_eq_gaussianReal_and_tendsto_abs_div_sqrt hindep hident hX hν hconv
  exact ⟨m, v, hv, hνv⟩

/-- If the normalized sums `(X 0 + ⋯ + X (n - 1) - b n) / a n` of independent identically
distributed random variables with a finite second moment converge in distribution to a stable law
with index `α`, then `α = 2`. So the second moment is infinite in the domain of attraction of a
stable law with index `α < 2`. -/
theorem _root_.ProbabilityTheory.iIndepFun.index_eq_two_of_memLp_two {α : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    α = 2 := by
  obtain ⟨m, v, hv, rfl⟩ :=
    hindep.exists_eq_gaussianReal_of_memLp_two hident hX hν.not_isDegenerate hconv
  exact hν.index_unique (isStableLawWithIndex_two_gaussianReal m hv)

/-- **Norming constants for a finite second moment.** Let `X 0, X 1, …` be independent identically
distributed real random variables with a finite second moment and sums `S n`. If
`(S n - b n) / a n`, with `a n > 0` for large `n`, converges in distribution to a law `ν` that is
not a point mass, then `a n / √n → √(Var (X 0) / Var ν)`. Here `ν` is a normal law, by
`ProbabilityTheory.iIndepFun.exists_eq_gaussianReal_of_memLp_two`, and the limit is positive. -/
theorem _root_.ProbabilityTheory.iIndepFun.tendsto_norming_div_sqrt (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hX : MemLp (X 0) 2 P)
    (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n : ℕ ↦ a n / √n) atTop (𝓝 √(Var[X 0; P] / Var[id; ν])) := by
  obtain ⟨m, v, -, rfl, hlim⟩ :=
    exists_eq_gaussianReal_and_tendsto_abs_div_sqrt hindep hident hX hν hconv
  rw [variance_id_gaussianReal]
  exact hlim.congr' (ha.mono fun n hn ↦ by rw [abs_of_pos hn])

/-- **The second moment and the size of the norming constants.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`, and suppose that `(S n - b n) / a n`
converges in distribution to a law that is not a point mass. Then the `X i` have a finite second
moment exactly when `a n = O(√n)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.memLp_two_iff_isBigO_norming (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    MemLp (X 0) 2 P ↔ a =O[atTop] fun n : ℕ ↦ √n := by
  refine ⟨fun hX ↦ ?_, fun hO ↦ ?_⟩
  · obtain ⟨m, v, -, -, hlim⟩ :=
      exists_eq_gaussianReal_and_tendsto_abs_div_sqrt hindep hident hX hν hconv
    refine isBigO_abs_left.1 (isBigO_of_div_tendsto_nhds ?_ _ hlim)
    filter_upwards [eventually_gt_atTop 0] with n hn h0
    exact absurd h0 (by positivity)
  · by_contra hX
    have ha := (tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν
      (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)).eventually_gt_atTop 0
    refine not_isBoundedUnder_of_tendsto_atTop (tendsto_abs_div_sqrt_atTop hindep hident hX
      (ha.mono fun _ ↦ abs_pos.1) hconv) ?_
    simpa [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)] using div_isBoundedUnder_of_isBigO hO

end Sequence

/-! ### The domain of attraction -/

section DomainOfAttraction

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- A law with a finite second moment lies in the domain of attraction of no other laws than normal
laws and point masses. -/
theorem IsInDomainOfAttraction.exists_eq_gaussianReal_of_memLp_two (h : IsInDomainOfAttraction μ ν)
    (hμ : MemLp id 2 μ) (hν : ¬ IsDegenerate ν) :
    ∃ (m : ℝ) (v : ℝ≥0), v ≠ 0 ∧ ν = gaussianReal m v := by
  obtain ⟨a, b, -, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  refine hiid.iIndepFun.exists_eq_gaussianReal_of_memLp_two (fun i ↦ hiid.identDistrib i 0) ?_ hν
    ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv)
  rwa [← hiid.map_eq 0, memLp_map_measure_iff aestronglyMeasurable_id
    (hiid.measurable 0).aemeasurable] at hμ

/-- If a law with a finite second moment lies in the domain of attraction of a stable law with index
`α`, then `α = 2`. -/
theorem IsInDomainOfAttraction.index_eq_two_of_memLp_two {α : ℝ} (h : IsInDomainOfAttraction μ ν)
    (hμ : MemLp id 2 μ) (hν : IsStableLawWithIndex α ν) : α = 2 := by
  obtain ⟨m, v, hv, rfl⟩ := h.exists_eq_gaussianReal_of_memLp_two hμ hν.not_isDegenerate
  exact hν.index_unique (isStableLawWithIndex_two_gaussianReal m hv)

end DomainOfAttraction

end TauCeti
