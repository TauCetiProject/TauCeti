/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Gaussian.PDF
import TauCeti.Probability.LocalLimit.Lattice

/-!
# The local de Moivre–Laplace theorem

For `0 < p < 1` the binomial probabilities `P(Bin(n, p) = k)` are uniformly close to the normal
density with the same mean `n p` and variance `n p (1 - p)`: the error is `o(n^(-1/2))` uniformly
in `k`, and, on every window `|k - n p| ≤ A √n`, the ratio of the two tends to `1` uniformly.
For a fair coin this gives the asymptotics of the probability that the simple random walk sits at a
point at distance of order `√n` from the origin at time `2n`.

## Proof

On the infinite product of Bernoulli laws `Ber(p)` on `ℕ`, the coordinates are independent and
identically distributed, and their partial sums have the law `Bin(n, p)`. Their casts to `ℤ` have
a common law of maximal span one, with mean `p` and variance `σ² = p (1 - p)`, so Gnedenko's lattice
local limit theorem gives, uniformly in `k`,

`√n · P(Bin(n, p) = k) - n_σ²((k - n p) / √n) → 0`,

where `n_σ²` is the normal density with mean `0` and variance `σ²`. By the scaling of the normal
density, `n_σ²((k - n p) / √n) / √n` is the normal density with mean `n p` and variance `n σ²`
at `k`. On the window `|k - n p| ≤ A √n` the value `n_σ²((k - n p) / √n)` is at least
`n_σ²(A) > 0`, so an additive error `o(1)` becomes a relative error `o(1)`.

## Main results

* `TauCeti.Probability.binomial_localLimit`: uniformly in `k`,
  `√n · P(Bin(n, p) = k) - n_σ²((k - n p) / √n) → 0`.
* `TauCeti.Probability.binomial_localLimit_ratio`: **the local de Moivre–Laplace theorem**,
  uniformly over the integers `k` with `|k - n p| ≤ A √n`, the ratio of `P(Bin(n, p) = k)` to the
  normal density with mean `n p` and variance `n p (1 - p)` at `k` tends to `1`.
* `TauCeti.Probability.tendsto_sqrt_mul_map_cast_binomial_two_mul`: fair coin tossing, if
  `2 kₙ / √(2n) → x` then `√(π n) · P(Bin(2n, 1/2) = n + kₙ) → exp (-x² / 2)`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Theorem 3.1.2 (p. 114) for
  `p = 1/2`, and Theorem 3.5.3 (p. 162).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, third edition,
  Chapter VII, Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real unitInterval
open scoped NNReal Topology

namespace TauCeti.Probability

/-- On the product of Bernoulli laws `Ber(p)` on `ℕ`, the sum of the first `n` coordinates, cast to
`ℤ`, takes the value `k` with the binomial probability `P(Bin(n, p) = k)`. -/
private theorem measureReal_sum_range_eq_binomial (p : I) (n k : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)).real
        {ω | ∑ i ∈ Finset.range n, ((ω i : ℕ) : ℤ) = k} = Bin(n, p).real {k} := by
  set P := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)
  have hindep : iIndepFun (fun (i : Fin n) (ω : ℕ → ℕ) ↦ ω i) P :=
    (iIndepFun_infinitePi (X := fun _ b ↦ b) fun _ ↦ measurable_id).precomp Fin.val_injective
  have hlaw := iIndepFun.hasLaw_sum_bernoulli hindep fun i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) i).hasLaw
  rw [Fintype.card_fin] at hlaw
  have hset : {ω : ℕ → ℕ | ∑ i ∈ Finset.range n, ((ω i : ℕ) : ℤ) = k} =
      {ω | ∑ i : Fin n, ω i = k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun i ↦ ω i)]
    exact_mod_cast Iff.rfl
  rw [hset, hlaw.measureReal_eq (p := (· = k)) (MeasurableSet.of_discrete),
    Set.ofPred_eq_eq_singleton]

/-- **The binomial local limit theorem.** For `0 < p < 1`, uniformly in the natural number `k`,
`√n · P(Bin(n, p) = k) - n_σ²((k - n p) / √n) → 0`, where `n_σ²` is the normal density with
mean `0` and variance `σ² = p (1 - p)`. -/
theorem binomial_localLimit {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |√(n : ℝ) * Bin(n, p).real {k} -
          gaussianPDFReal 0 ((p : ℝ) * (1 - p)).toNNReal ((k - n * p) / √(n : ℝ))| ≤ ε := by
  set P := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)
  set X : ℕ → (ℕ → ℕ) → ℤ := fun i ω ↦ (ω i : ℤ)
  have hX : ∀ i, Measurable (X i) := fun i ↦
    measurable_of_countable (Nat.cast : ℕ → ℤ) |>.comp (measurable_pi_apply i)
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun _ (b : ℕ) ↦ (b : ℤ)) fun _ ↦ measurable_of_countable _
  have hlaw (i : ℕ) : P.map (X i) = Ber((1 : ℤ), 0, p) := by
    rw [show X i = (Nat.cast : ℕ → ℤ) ∘ fun ω ↦ ω i from rfl,
      ← Measure.map_map (g := (Nat.cast : ℕ → ℤ)) (f := fun ω : ℕ → ℕ ↦ ω i)
        (measurable_of_countable _) (measurable_pi_apply i), Measure.infinitePi_map_eval,
      map_bernoulliMeasure]
    simp
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, by rw [hlaw, hlaw]⟩
  have hspan : (P.map (X 0)).HasMaximalSpanOne := by
    rw [hlaw]
    exact Measure.hasMaximalSpanOne_bernoulliMeasure_iff.2 ⟨rfl, hp₀, hp₁⟩
  have hreal : HasLaw (fun ω ↦ (X 0 ω : ℝ)) Ber((1 : ℝ), 0, p) P := by
    simpa [X, Function.comp_def] using (hasLaw_natCast_bernoulliMeasure p).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) 0).hasLaw
  have hmem : MemLp (fun ω ↦ (X 0 ω : ℝ)) 2 P :=
    hreal.memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_bernoulliMeasure _ _ _ _))
  intro ε hε
  filter_upwards [localLimit_lattice_of_memLp X hindep hident hspan hmem ε hε] with n hn k
  have h := hn k
  rwa [integral_of_hasLaw_bernoulliMeasure hreal, variance_of_hasLaw_bernoulliMeasure hreal,
    measureReal_sum_range_eq_binomial, Int.cast_natCast] at h

/-- **The local de Moivre–Laplace theorem.** For `0 < p < 1`, every real `A` and every `ε > 0`,
eventually in `n`, every natural number `k` with `|k - n p| ≤ A √n` satisfies
`|P(Bin(n, p) = k) / g(k) - 1| ≤ ε`, where `g` is the normal density with mean `n p` and variance
`n p (1 - p)`. -/
theorem binomial_localLimit_ratio {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (A : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, |(k : ℝ) - n * p| ≤ A * √(n : ℝ) →
      |Bin(n, p).real {k} / gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k - 1| ≤
        ε := by
  intro ε hε
  set v := ((p : ℝ) * (1 - p)).toNNReal
  have hv : v ≠ 0 := by
    simpa [v] using mul_pos hp₀ (sub_pos.2 hp₁)
  have hL : 0 < gaussianPDFReal 0 v A := gaussianPDFReal_pos _ _ _ hv
  filter_upwards [binomial_localLimit hp₀ hp₁ _ (mul_pos hε hL), eventually_ne_atTop 0]
    with n hn hn₀ k hk
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by positivity)
  set x := ((k : ℝ) - n * p) / √(n : ℝ) with hx_def
  have hx : |x| ≤ A := by
    rw [abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    exact hk
  have hg : 0 < gaussianPDFReal 0 v x := gaussianPDFReal_pos _ _ _ hv
  have hscale : gaussianPDFReal (n * p) (n * p * (1 - p) : ℝ).toNNReal k =
      (√(n : ℝ))⁻¹ * gaussianPDFReal 0 v x := by
    rw [hx_def, div_eq_inv_mul, gaussianPDFReal_inv_mul hsn.ne', gaussianPDFReal_sub, mul_zero,
      zero_add, abs_of_pos hsn, inv_mul_cancel_left₀ hsn.ne']
    congr 1
    ext
    have hpq : 0 ≤ (p : ℝ) * (1 - p) := mul_nonneg hp₀.le (sub_pos.2 hp₁).le
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.sq_sqrt (Nat.cast_nonneg n),
      Real.coe_toNNReal _ hpq, Real.coe_toNNReal _ (by rw [mul_assoc]; positivity)]
    ring
  have hratio : Bin(n, p).real {k} / ((√(n : ℝ))⁻¹ * gaussianPDFReal 0 v x) - 1 =
      (√(n : ℝ) * Bin(n, p).real {k} - gaussianPDFReal 0 v x) / gaussianPDFReal 0 v x := by
    field_simp
  rw [hscale, hratio, abs_div, abs_of_pos hg, div_le_iff₀ hg]
  have hgA : gaussianPDFReal 0 v A ≤ gaussianPDFReal 0 v x :=
    gaussianPDFReal_le_gaussianPDFReal_of_abs_sub_le (by simpa using hx.trans (le_abs_self A))
  exact (hn k).trans (by gcongr)

/-- If `2 kₙ / √(2n) → x`, then eventually `kₙ` lies in the window `|kₙ| ≤ A √(2n)` with
`A = |x| / 2 + 1`, and `|kₙ| ≤ n`, so that `n + kₙ ≥ 0`. -/
private theorem eventually_abs_le_of_tendsto {k : ℕ → ℤ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ 2 * k n / √(2 * n : ℝ)) atTop (𝓝 x)) :
    ∀ᶠ n : ℕ in atTop, |(k n : ℝ)| ≤ (|x| / 2 + 1) * √(2 * n : ℝ) ∧ |(k n : ℝ)| ≤ n := by
  set A := |x| / 2 + 1
  have hA : 0 < A := by positivity
  filter_upwards [(hk.abs.div_const 2).eventually (gt_mem_nhds (show |x| / 2 < A by simp [A])),
    eventually_ne_atTop 0, eventually_ge_atTop ⌈2 * A ^ 2⌉₊] with n hn hn₀ hnA
  have hs : 0 < √(2 * n : ℝ) := Real.sqrt_pos.2 (by positivity)
  rw [abs_div, abs_mul, abs_two, abs_of_pos hs, mul_div_assoc,
    mul_div_cancel_left₀ _ two_ne_zero, div_lt_iff₀ hs] at hn
  refine ⟨hn.le, hn.le.trans ?_⟩
  -- `A √(2n) = √(2 A² n) ≤ √(n²) = n` once `n ≥ 2 A²`.
  have hn' : 2 * A ^ 2 ≤ n := Nat.ceil_le.1 hnA
  rw [← Real.sqrt_sq hA.le, ← Real.sqrt_mul (sq_nonneg A)]
  exact (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq
    (Real.sqrt_sq (Nat.cast_nonneg n))

/-- The normal density with mean `2n · 1/2 = n` and variance `2n · 1/2 · 1/2 = n / 2` at `n + j`
is `(π n)^(-1/2) exp (-j² / n)`. -/
private theorem sqrt_mul_gaussianPDFReal_half {n : ℕ} (hn : n ≠ 0) (j : ℝ) :
    √(π * n) * gaussianPDFReal (((2 * n : ℕ) : ℝ) * (1 / 2))
      (((2 * n : ℕ) : ℝ) * (1 / 2) * (1 - 1 / 2)).toNNReal (n + j) = exp (-j ^ 2 / n) := by
  have hv : ((((2 * n : ℕ) : ℝ) * (1 / 2) * (1 - 1 / 2)).toNNReal : ℝ) = n / 2 := by
    rw [Real.coe_toNNReal _ (by positivity)]
    push_cast
    ring
  have hπn : 0 < π * n := by positivity
  rw [gaussianPDFReal_def, hv, show 2 * π * (n / 2 : ℝ) = π * n by ring, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hπn).ne', one_mul]
  congr 1
  push_cast
  field_simp
  ring

/-- If `2 kₙ / √(2n) → x`, then `exp (-kₙ² / n) → exp (-x² / 2)`, since
`kₙ² / n = (2 kₙ / √(2n))² / 2`. -/
private theorem tendsto_exp_neg_sq_div {k : ℕ → ℤ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ 2 * k n / √(2 * n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ exp (-(k n : ℝ) ^ 2 / n)) atTop (𝓝 (exp (-x ^ 2 / 2))) := by
  have heq : (fun n : ℕ ↦ exp (-(k n : ℝ) ^ 2 / n)) =
      fun n : ℕ ↦ exp (-(2 * k n / √(2 * n : ℝ)) ^ 2 / 2) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [div_pow, Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [heq]
  exact (Real.continuous_exp.tendsto _).comp ((hk.pow 2).neg.div_const 2)

/-- **Fair coin tossing.** If the integers `kₙ` satisfy `2 kₙ / √(2n) → x`, then
`√(π n) · P(Bin(2n, 1/2) = n + kₙ) → exp (-x² / 2)`. In terms of the simple random walk `S`,
whose position `S_{2n}` is `2 Bin(2n, 1/2) - 2n`, this says
`P(S_{2n} = 2 kₙ) ∼ (π n)^(-1/2) exp (-x² / 2)`. -/
theorem tendsto_sqrt_mul_map_cast_binomial_two_mul {k : ℕ → ℤ} {x : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ 2 * k n / √(2 * n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ √(π * n) *
        Bin(ℤ, 2 * n, ⟨1 / 2, by norm_num, by norm_num⟩).real {(n : ℤ) + k n})
      atTop (𝓝 (exp (-x ^ 2 / 2))) := by
  set q : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hq : (q : ℝ) = 1 / 2 := rfl
  have hwin := eventually_abs_le_of_tendsto hk
  -- Eventually `n + kₙ ≥ 0`, so it is the cast of the natural number `m n`.
  set m : ℕ → ℕ := fun n ↦ ((n : ℤ) + k n).toNat
  have hm : ∀ᶠ n : ℕ in atTop, (m n : ℤ) = n + k n := by
    filter_upwards [hwin] with n hn
    have : -(n : ℝ) ≤ k n := (neg_le_neg hn.2).trans (neg_abs_le _)
    exact Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ n + k n))
  -- By the local de Moivre–Laplace theorem with `2n` trials, the ratio of `P(Bin(2n, 1/2) = m n)`
  -- to the normal density `G n` at `m n` tends to `1`.
  set G : ℕ → ℝ := fun n ↦ gaussianPDFReal (((2 * n : ℕ) : ℝ) * q)
    (((2 * n : ℕ) : ℝ) * q * (1 - q)).toNNReal (m n)
  have hratio : Tendsto (fun n ↦ Bin(2 * n, q).real {m n} / G n) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    have h := binomial_localLimit_ratio (p := q) (by norm_num [hq]) (by norm_num [hq])
      (|x| / 2 + 1) (ε / 2) (half_pos hε)
    filter_upwards [(tendsto_atTop_mono (fun n ↦ by simp only [id]; omega) tendsto_id :
      Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop).eventually h, hm, hwin] with n h₁ h₂ h₃
    rw [Real.dist_eq]
    refine (h₁ (m n) ?_).trans_lt (half_lt_self hε)
    have h₂' : (m n : ℝ) = n + k n := by exact_mod_cast h₂
    rw [h₂', hq]
    push_cast
    convert h₃.1 using 2
    ring
  -- `√(π n) G n = exp (-kₙ² / n)`, which tends to `exp (-x² / 2)`.
  refine ((hratio.mul (tendsto_exp_neg_sq_div hk)).congr' ?_).trans (by rw [one_mul])
  filter_upwards [hm, eventually_ne_atTop 0] with n hmn hn
  have hGn : √(π * n) * G n = exp (-(k n : ℝ) ^ 2 / n) := by
    have hmn' : (m n : ℝ) = n + k n := by exact_mod_cast hmn
    simp only [G, hmn', hq]
    exact sqrt_mul_gaussianPDFReal_half hn _
  have hG₀ : G n ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hGn
    exact (Real.exp_pos _).ne hGn
  rw [← hGn, ← hmn, map_cast_binomial_real_singleton, ← binomial_real_singleton]
  field_simp

end TauCeti.Probability
