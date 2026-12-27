/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import TauCeti.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Distributions.Stable.Sum
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming

/-!
# No centering is needed below index one

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
suppose that `(S n - b n) / a n`, with `a n > 0` for large `n`, converges in distribution to a
stable law `ν = S₀(α, β, s, m)` of index `α < 1` and scale `s > 0`. This file shows that the
centering constants play no role: `b n / a n` converges, to minus the `S₁` location of `ν`, and
`S n / a n` converges in distribution, with the same norming constants, to `ν` translated to have
`S₁` location `0`, which is `S₀(α, β, s, β s tan(π α / 2))`. The summands need not be nonnegative,
and nothing is assumed on their tails.

For an index `α > 1` the sums can instead be centered at their means; see
`TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Moments`. At `α = 1` neither holds:
for independent summands with law `S₀(1, 1, 1, 0)`, `a n = n` and `b n = (2 / π) n log n`.

## Proof

Replacing `b n` by `b n + ℓ a n`, where `ℓ` is the `S₁` location of `ν`, we may assume that `ν` has
`S₁` location `0`. Then `ν` is strictly stable: if `Z` and `Z'` are independent with law `ν`, then
`2 ^ (-1 / α) (Z + Z')` has law `ν`. Let `j = ⌊n / 2⌋` and `k = n - j`. The sum `S n` is the sum of
a copy of `S j` and an independent copy of `S k`, and `a j / a n` and `a k / a n` tend to
`2 ^ (-1 / α)`. So `(S n - (b j + b k)) / a n` also converges in distribution to `ν`, and by
convergence of types `(b n - (b j + b k)) / a n → 0`. Put `u n = b n / a n`. Then
`|u n| ≤ (a j / a n) |u j| + (a k / a n) |u k| + o(1) ≤ q max(|u j|, |u k|) + o(1)` for any fixed
`q` larger than `2 ^ (1 - 1 / α)`. For `α < 1` we can take `q < 1`, and
`TauCeti.tendsto_zero_of_le_mul_comp_add` gives `u n → 0`. The proof uses neither the tails nor the
truncated means of the summands.

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_centering_div_norming_of_lt_one`: for `α < 1`, `b n / a n`
  converges to minus the `S₁` location of the limit law.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_div_of_lt_one`: for `α < 1`,
  `S n / a n` converges in distribution.
* `TauCeti.IsInDomainOfAttraction.exists_tendstoInDistribution_div_of_lt_one`: a law in the domain
  of attraction of a stable law of index `α < 1` has norming constants for which its sums converge
  in distribution without centering.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1987, Section 8.3, for the statement. The
  proof given here is different.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {α : ℝ}

section Halves

/-! ### The two halves of a sum

The hypothesis `hstrict` says that `2 ^ (-1 / α) (Z + Z')` has law `ν` for independent `Z` and `Z'`
with law `ν`. -/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem tendsto_sub_half_div :
    Tendsto (fun n : ℕ ↦ ((n - n / 2 : ℕ) : ℝ) / n) atTop (𝓝 2⁻¹) := by
  convert (tendsto_natCast_natDiv_div_atTop 2).natCast_sub_div (by norm_num) using 2
  norm_num

/-- The centering constants of the two halves of a sum add up to the centering constant of the sum,
up to `o(a n)`. -/
private theorem tendsto_centering_sub_halves_div (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν)
    (hstrict : ∀ t, charFun ν ((2⁻¹ : ℝ) ^ α⁻¹ * t) ^ 2 = charFun ν t)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ (b n - (b (n / 2) + b (n - n / 2))) / a n) atTop (𝓝 0) := by
  have hhalf := Nat.tendsto_div_const_atTop (two_ne_zero (α := ℕ))
  have hhalf' := (tendsto_natCast_natDiv_div_atTop 2).sub_atTop_of_natCast_div (by norm_num)
  -- It suffices that the centering constants `b (n / 2) + b (n - n / 2)` give the same limit.
  suffices h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω -
      (b (n / 2) + b (n - n / 2))) / a n) atTop id (fun _ ↦ P) ν from
    (hconv.tendsto_div_and_tendsto_sub_div h ha ha (by simpa using hν.not_isDegenerate)).2
  refine (hindep.tendstoInDistribution_sum_range_sub_div_iff hident).2 fun t ↦ ?_
  have hpart {p : ℕ → ℕ} (hp : Tendsto p atTop atTop)
      (hpn : Tendsto (fun n : ℕ ↦ (p n : ℝ) / n) atTop (𝓝 2⁻¹)) :=
    (hindep.tendsto_charFun_pow_prod_nhds hident hconv _).comp
      (hp.prodMk ((hindep.tendsto_norming_div hident ha hν hconv tendsto_id hpn).mul_const t))
  have h := (hpart hhalf (tendsto_natCast_natDiv_div_atTop 2)).mul
    (hpart hhalf' tendsto_sub_half_div)
  rw [← sq, hstrict] at h
  refine h.congr' ?_
  filter_upwards [ha, hhalf.eventually ha, hhalf'.eventually ha] with n h0 h1 h2
  have e1 : a (n / 2) / a n * t / a (n / 2) = t / a n := by field_simp
  have e2 : a (n - n / 2) / a n * t / a (n - n / 2) = t / a n := by field_simp
  have hexp : b (n / 2) / a (n / 2) * (a (n / 2) / a n * t) +
      b (n - n / 2) / a (n - n / 2) * (a (n - n / 2) / a n * t) =
      (b (n / 2) + b (n - n / 2)) / a n * t := by field_simp
  have hexp' := congrArg ((↑) : ℝ → ℂ) hexp
  push_cast at hexp'
  simp only [Function.comp_apply, id_eq]
  rw [e1, e2, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.div_le_self _ _),
    ← Complex.exp_add, ← add_mul, ← neg_add]
  push_cast
  rw [hexp']

/-- If the limit law is strictly stable of index `α < 1`, then `b n / a n → 0`. -/
private theorem tendsto_centering_div_norming_nhds_zero (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : IsStableLawWithIndex α ν) (hα : α < 1)
    (hstrict : ∀ t, charFun ν ((2⁻¹ : ℝ) ^ α⁻¹ * t) ^ 2 = charFun ν t)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ b n / a n) atTop (𝓝 0) := by
  have hhalf := Nat.tendsto_div_const_atTop (two_ne_zero (α := ℕ))
  have hhalf' := (tendsto_natCast_natDiv_div_atTop 2).sub_atTop_of_natCast_div (by norm_num)
  have hlim := tendsto_centering_sub_halves_div hindep hident ha hν hstrict hconv
  have hratio := (hindep.tendsto_norming_div hident ha hν hconv tendsto_id
    (tendsto_natCast_natDiv_div_atTop 2)).add (hindep.tendsto_norming_div hident ha hν hconv
      tendsto_id tendsto_sub_half_div)
  -- The sum of the two ratios tends to `2 ^ (1 - 1 / α) < 1`.
  have hlt : (2⁻¹ : ℝ) ^ α⁻¹ + (2⁻¹ : ℝ) ^ α⁻¹ < 1 := by
    have := rpow_lt_rpow_of_exponent_gt (x := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
      ((one_lt_inv₀ hν.index_pos).2 hα)
    rw [rpow_one] at this
    linarith
  obtain ⟨q, hq, hq1⟩ := exists_between hlt
  -- `p n` is the half with the larger normalized centering constant.
  let p : ℕ → ℕ := fun n ↦
    if |b (n / 2) / a (n / 2)| ≤ |b (n - n / 2) / a (n - n / 2)| then n - n / 2 else n / 2
  have hp (n : ℕ) : |b (n / 2) / a (n / 2)| ≤ |b (p n) / a (p n)| ∧
      |b (n - n / 2) / a (n - n / 2)| ≤ |b (p n) / a (p n)| := by
    by_cases h : |b (n / 2) / a (n / 2)| ≤ |b (n - n / 2) / a (n - n / 2)|
    · simp [p, h]
    · simp [p, h, (not_le.1 h).le]
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 <| tendsto_zero_of_le_mul_comp_add (p := p)
    hq1 (.of_forall fun n ↦ abs_nonneg _)
    (tendsto_atTop_mono (fun n ↦ by dsimp only [p]; split_ifs <;> omega) hhalf)
    ((eventually_gt_atTop 1).mono fun n hn ↦ by dsimp only [p]; split_ifs <;> omega) fun ε hε ↦ ?_
  filter_upwards [ha, hhalf.eventually ha, hhalf'.eventually ha,
    hratio.eventually_lt_const hq, hlim.abs.eventually_le_const (by simpa using hε)]
    with n h0 h1 h2 hqn hε
  simp only [id_eq] at hqn
  have hsplit : b n / a n = a (n / 2) / a n * (b (n / 2) / a (n / 2)) +
      a (n - n / 2) / a n * (b (n - n / 2) / a (n - n / 2)) +
      (b n - (b (n / 2) + b (n - n / 2))) / a n := by
    field_simp
    ring
  simp only [Function.comp_apply]
  calc
    |b n / a n| ≤ a (n / 2) / a n * |b (n / 2) / a (n / 2)| +
        a (n - n / 2) / a n * |b (n - n / 2) / a (n - n / 2)| + ε := by
      rw [hsplit]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul (a (n / 2) / a n), abs_mul (a (n - n / 2) / a n), abs_of_pos (div_pos h1 h0),
        abs_of_pos (div_pos h2 h0)]
      gcongr
    _ ≤ a (n / 2) / a n * |b (p n) / a (p n)| + a (n - n / 2) / a n * |b (p n) / a (p n)| + ε := by
      gcongr _ * ?_ + _ * ?_ + _
      exacts [(hp n).1, (hp n).2]
    _ ≤ q * |b (p n) / a (p n)| + ε := by
      rw [← add_mul]
      gcongr

end Halves

variable {β m : ℝ} {s : ℝ≥0} [IsProbabilityMeasure (stableMeasure α β s m)]

/-- **The centering constants below index one.** Let `X 0, X 1, …` be independent identically
distributed real random variables with sums `S n`, and let `a n > 0` for large `n`. If
`(S n - b n) / a n` converges in distribution to the stable law `S₀(α, β, s, m)` with `α < 1` and
`s ≠ 0`, then `b n / a n` converges to `-(m - β s tan(π α / 2))`, minus the `S₁` location of the
limit. For `α = 1` the sequence `b n / a n` can be unbounded. For `s = 0` the limit is a point mass
and the statement can fail, as for the constant summands `X i = 1` with `a n = 1` and `b n = n`. -/
theorem tendsto_centering_div_norming_of_lt_one (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n) (hα : α < 1)
    (hs : s ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (stableMeasure α β s m)) :
    Tendsto (fun n ↦ b n / a n) atTop (𝓝 (-stableS1Location α β s m)) := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  set ℓ := stableS1Location α β s m
  have := isProbabilityMeasure_stableMeasure hα' hβ s (m - ℓ)
  have hℓ0 : stableS1Location α β s (m - ℓ) = 0 := by
    linarith [stableS1Location_eq_add α β s m, stableS1Location_eq_add α β s (m - ℓ)]
  -- With the centering constants `b n + ℓ a n` the limit law has `S₁` location `0`.
  have hconv' : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - (b n + ℓ * a n)) / a n) atTop id (fun _ ↦ P)
      (stableMeasure α β s (m - ℓ)) := by
    have h := hconv.sub_div_of_tendsto_sub_div (b' := fun n ↦ b n + ℓ * a n) (c := -ℓ)
      (tendsto_const_nhds.congr' (ha.mono fun n hn ↦ by field_simp; ring))
    exact h.congr_map h.forall_aemeasurable aemeasurable_id (.of_forall fun _ ↦ rfl)
      (by simp [sub_eq_add_neg])
  -- A stable law with `S₁` location `0` is strictly stable.
  have hstrict (t : ℝ) : charFun (stableMeasure α β s (m - ℓ)) ((2⁻¹ : ℝ) ^ α⁻¹ * t) ^ 2 =
      charFun (stableMeasure α β s (m - ℓ)) t := by
    have hscale : (2 : ℝ) ^ α⁻¹ * ((2⁻¹ : ℝ) ^ α⁻¹ * t) = t := by
      rw [← mul_assoc, ← mul_rpow (by simp) (by simp)]
      simp
    simpa only [stableCentering_of_ne_one hα.ne, hℓ0, mul_zero, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, one_mul, mul_one, Nat.cast_ofNat, hscale] using
      (iidSumLaw_eq_map_mul_add_iff_charFun _ 2 _ _).1
        (iidSumLaw_stableMeasure_eq_map α β s (m - ℓ) two_pos) ((2⁻¹ : ℝ) ^ α⁻¹ * t)
  have h0 := tendsto_centering_div_norming_nhds_zero hindep hident ha
    (isStableLawWithIndex_stableMeasure hα' hβ (pos_iff_ne_zero.2 hs) _) hα hstrict hconv'
  refine (by simpa using h0.sub_const ℓ : Tendsto _ _ (𝓝 (-ℓ))).congr' ?_
  filter_upwards [ha] with n hn
  field_simp
  ring

/-- **No centering is needed below index one.** Let `X 0, X 1, …` be independent identically
distributed real random variables with sums `S n`, and let `a n > 0` for large `n`. If
`(S n - b n) / a n` converges in distribution to the stable law `S₀(α, β, s, m)` with `α < 1` and
`s ≠ 0`, for some centering constants `b n`, then `S n / a n` converges in distribution, with the
same norming constants, to `S₀(α, β, s, β s tan(π α / 2))`, the translate of the limit that has `S₁`
location `0`. For `s = 0` the limit is a point mass and the statement can fail, as for the constant
summands `X i = 1` with `a n = 1` and `b n = n`. -/
theorem tendstoInDistribution_sum_range_div_of_lt_one (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (ha : ∀ᶠ n in atTop, 0 < a n) (hα : α < 1)
    (hs : s ≠ 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) (stableMeasure α β s m)) :
    haveI : IsProbabilityMeasure (stableMeasure α β s (β * s * tan (π * α / 2))) :=
      isProbabilityMeasure_stableMeasure_iff.2 <| isProbabilityMeasure_stableMeasure_iff.1
        ‹IsProbabilityMeasure (stableMeasure α β s m)›
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id (fun _ ↦ P)
      (stableMeasure α β s (β * s * tan (π * α / 2))) := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * tan (π * α / 2))
  have h := hconv.sub_div_of_tendsto_sub_div (b' := 0) <| by
    simpa using hindep.tendsto_centering_div_norming_of_lt_one hident ha hα hs hconv
  simp only [Pi.zero_apply, sub_zero] at h
  exact h.congr_map h.forall_aemeasurable aemeasurable_id (.of_forall fun _ ↦ rfl)
    (by simp [stableS1Location_of_ne_one hα.ne])

end ProbabilityTheory.iIndepFun

namespace TauCeti

/-- **No centering is needed below index one, for laws.** If `μ` lies in the domain of attraction of
the stable law `S₀(α, β, s, m)` with `α < 1`, then there are norming constants `a n > 0` such that
`S n / a n` converges in distribution to `S₀(α, β, s, β s tan(π α / 2))`, where `S n` is the sum of
`n` independent draws from `μ`. The scale `s = 0` is allowed, and then the limit is the point mass
at `0`. -/
theorem IsInDomainOfAttraction.exists_tendstoInDistribution_div_of_lt_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α β m : ℝ} {s : ℝ≥0} [IsProbabilityMeasure (stableMeasure α β s m)]
    (h : IsInDomainOfAttraction μ (stableMeasure α β s m)) (hα : α < 1) :
    haveI : IsProbabilityMeasure (stableMeasure α β s (β * s * tan (π * α / 2))) :=
      isProbabilityMeasure_stableMeasure_iff.2 <| isProbabilityMeasure_stableMeasure_iff.1
        ‹IsProbabilityMeasure (stableMeasure α β s m)›
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i) / a n) atTop id
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (stableMeasure α β s (β * s * tan (π * α / 2))) := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * tan (π * α / 2))
  obtain ⟨a, b, ha, hconv⟩ := isInDomainOfAttraction_iff.1 h
  rcases eq_or_ne s 0 with rfl | hs
  · -- Any norming constants that dominate both `a n` and `b n` will do.
    let c : ℕ → ℝ := fun n ↦ (n + 1) * (a n + |b n|)
    have hc (n : ℕ) : 0 < c n := by have := ha n; positivity
    have hle {u : ℕ → ℝ} (hu : ∀ n, |u n| ≤ a n + |b n|) :
        Tendsto (fun n ↦ u n / c n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hc n), div_le_div_iff₀ (hc n) (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (hu n) (by positivity : (0 : ℝ) ≤ n + 1)]
    have hlim := hconv.const_mul_add_const
      (hle fun n ↦ by rw [abs_of_pos (ha n)]; exact le_add_of_nonneg_right (abs_nonneg _))
      (hle fun n ↦ le_add_of_nonneg_left (ha n).le)
    refine ⟨c, hc, hlim.congr_map (fun n ↦ by fun_prop) aemeasurable_id (.of_forall fun n ↦ ?_) ?_⟩
    · congr 1 with x
      have := (ha n).ne'
      have := (hc n).ne'
      field_simp
      ring
    · simp [stableMeasure_zero_scale hα' hβ]
  · have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
    have hiff {b : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ] :=
      hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff (ν := ρ) (a := a) (b := b) hiid.hasLaw
    refine ⟨a, ha, ?_⟩
    simpa using (hiff (b := 0)).2 (by
      simpa using hiid.iIndepFun.tendstoInDistribution_sum_range_div_of_lt_one
        (fun i ↦ hiid.identDistrib i 0) (.of_forall ha) hα hs (hiff.1 hconv))

end TauCeti
