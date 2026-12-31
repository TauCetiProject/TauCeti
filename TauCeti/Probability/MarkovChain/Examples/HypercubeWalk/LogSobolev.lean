/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk
public import TauCeti.Probability.MarkovChain.LogSobolev.Gross
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.HypercubeWalk.Spectrum
import TauCeti.Probability.MarkovChain.LogSobolev.Mixing
import TauCeti.Probability.MarkovChain.LogSobolev.Redraw
import TauCeti.Probability.MarkovChain.Product.LogSobolev

/-!
# The logarithmic Sobolev constant of the lazy walk on the hypercube

One step of the lazy walk `TauCeti.Probability.hypercubeWalk n` on `Fin n → Bool` replaces a
uniform coordinate by a fair bit. It is the coordinate kernel with weights `1/n` whose factors all
redraw from the uniform law on `Bool`, a chain with logarithmic Sobolev constant `1/2`. By
tensorization its logarithmic Sobolev constant for the uniform law is `α = 1/(2n)`, half its
spectral gap `γ = 1/n`, so the comparison `2 α ≤ γ` is an equality here.

Gross's theorem turns the value of `α` into the sharp hypercontractive bound for the continuous-time
walk `H_t = exp (t (P - 1))`: `‖H_t f‖_q ≤ ‖f‖_p` whenever `t ≥ 0`, `p ≥ 1` and
`q - 1 ≤ (p - 1) e ^ (2 t / n)`, and from `L²` the rate `2 / n = 4 α` in the exponent cannot be
improved.

The mixing bound from the logarithmic Sobolev constant then says that for `n ≥ 2` and `c ≥ 0`, at
every time `t ≥ (n / 2) log (n log 2) + c n`, the walk started at any vertex is within total
variation `e ^ (1 - c) / 2` of the uniform law. The leading term `(n / 2) log n` is the location of
the cutoff of the discrete-time walk (`TauCeti.Probability.isEquivalent_mixingTime_hypercubeWalk`).
The bound from the spectral gap alone, whose first term is
`log (1 / π {x}) / (2 γ) = (log 2 / 2) n²`, is of a larger order.

## Main statements

* `TauCeti.Probability.logSobolevConstant_hypercubeWalk`: `α = 1/(2n)`.
* `TauCeti.Probability.lpNorm_heatSemigroup_hypercubeWalk_mulVec_le`: hypercontractivity of the
  continuous-time walk.
* `TauCeti.Probability.forall_lpNorm_heatSemigroup_hypercubeWalk_mulVec_le_iff`: the rate of
  hypercontractivity from `L²` is sharp.
* `TauCeti.Probability.sum_sq_two_pow_mul_heatSemigroup_hypercubeWalk_sub_one_div_le`,
  `TauCeti.Probability.sum_abs_heatSemigroup_hypercubeWalk_sub_div_two_le`: the distance to the
  uniform law at time `(n / 2) log (n log 2) + c n`, in chi-squared distance and in total variation.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 8,
  Section 4, Example 37 (for the walk that flips a uniform coordinate, which moves twice as fast)
  and Theorem 26(a).
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Annals of Applied Probability 6 (1996), 695–750.
-/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace TauCeti.Probability

/-- **The logarithmic Sobolev constant of the hypercube walk** is `1/(2n)`, for the uniform law.
For `n = 0` there is only one state, and both sides are `0`. -/
theorem logSobolevConstant_hypercubeWalk (n : ℕ) :
    (hypercubeWalk n).logSobolevConstant (uniformOn Set.univ) = 1 / (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  · rw [Kernel.logSobolevConstant_eq_zero_of_subsingleton]
    simp
  have : NeZero n := ⟨hn⟩
  have hbool (b : Bool) : (uniformOn (Set.univ : Set Bool)).real {b} < 1 := by
    rw [uniformOn_univ_real_singleton, Fintype.card_bool]
    norm_num
  rw [uniformOn_univ_pi, hypercubeWalk_eq_coordinateKernel,
    Kernel.logSobolevConstant_coordinateKernel _ _ _ fun _ ↦ hbool,
    Kernel.logSobolevConstant_const _ uniformOn_univ_real_singleton_pos]
  simp only [uniformOn_univ_real_singleton, Fintype.card_bool, ciInf_const, NNReal.coe_inv,
    NNReal.coe_natCast]
  rw [show ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num, Real.twoPointConstant_half]
  field_simp

/-- The uniform law on the hypercube gives each vertex mass `2⁻ⁿ`. -/
private theorem uniformOn_univ_real_singleton_hypercube {n : ℕ} (x : Fin n → Bool) :
    (uniformOn (Set.univ : Set (Fin n → Bool))).real {x} = (2 ^ n)⁻¹ := by
  simp

/-- **Hypercontractivity of the hypercube walk in continuous time.** For `n ≥ 1`, `t ≥ 0`, `p ≥ 1`
and `q - 1 ≤ (p - 1) e ^ (2 t / n)`, the heat semigroup `H_t` of the hypercube walk satisfies
`‖H_t f‖_q ≤ ‖f‖_p` in the norms of the uniform law. -/
theorem lpNorm_heatSemigroup_hypercubeWalk_mulVec_le (n : ℕ) [NeZero n] {t p q : ℝ} (ht : 0 ≤ t)
    (hp : 1 ≤ p) (hq : q - 1 ≤ (p - 1) * Real.exp (2 * t / n)) (f : (Fin n → Bool) → ℝ) :
    lpNorm ((hypercubeWalk n).heatSemigroup t *ᵥ f) (ENNReal.ofReal q) (uniformOn Set.univ) ≤
      lpNorm f (ENNReal.ofReal p) (uniformOn Set.univ) := by
  refine (isReversible_hypercubeWalk n).lpNorm_heatSemigroup_mulVec_le
    (logSobolevConstant_hypercubeWalk n).ge ht hp (hq.trans_eq ?_) f
  congr 2
  field_simp
  ring

/-- **The rate of hypercontractivity of the hypercube walk is sharp.** For `n ≥ 1` and every real
`c`, the bound `‖H_t f‖_q ≤ ‖f‖₂` in the norms of the uniform law holds for all `t ≥ 0`, all `q ≥ 2`
with `q - 1 ≤ e ^ (4 c t)` and all `f` if and only if `c ≤ 1/(2n)`. -/
theorem forall_lpNorm_heatSemigroup_hypercubeWalk_mulVec_le_iff (n : ℕ) [NeZero n] (c : ℝ) :
    (∀ t, 0 ≤ t → ∀ q, 2 ≤ q → q - 1 ≤ Real.exp (4 * c * t) → ∀ f : (Fin n → Bool) → ℝ,
      lpNorm ((hypercubeWalk n).heatSemigroup t *ᵥ f) (ENNReal.ofReal q) (uniformOn Set.univ) ≤
        lpNorm f 2 (uniformOn Set.univ)) ↔ c ≤ 1 / (2 * n) := by
  rw [← logSobolevConstant_hypercubeWalk n]
  refine (isReversible_hypercubeWalk n).forall_lpNorm_heatSemigroup_mulVec_le_iff (fun x ↦ ?_) c
  rw [uniformOn_univ_real_singleton_hypercube]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two (NeZero.ne n))

/-- For `n ≥ 2`, the mass `2⁻ⁿ` of a vertex is at most `e⁻¹`, and the time of the mixing bound from
the logarithmic Sobolev constant is `(n / 2) log (n log 2) + c n`. -/
private theorem hypercubeWalk_mixing_hyps {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool) (c : ℝ) :
    0 < (hypercubeWalk n).logSobolevConstant (uniformOn Set.univ) ∧
      0 < (uniformOn (Set.univ : Set (Fin n → Bool))).real {x} ∧
      (uniformOn (Set.univ : Set (Fin n → Bool))).real {x} ≤ Real.exp (-1) ∧
      Real.log (Real.log (1 / (uniformOn (Set.univ : Set (Fin n → Bool))).real {x})) /
          (4 * (hypercubeWalk n).logSobolevConstant (uniformOn Set.univ)) +
        c / (hypercubeWalk n).spectralGap (uniformOn Set.univ) =
        n / 2 * Real.log (n * Real.log 2) + c * n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [logSobolevConstant_hypercubeWalk, spectralGap_hypercubeWalk,
    uniformOn_univ_real_singleton_hypercube]
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans ?_)
    calc (3 : ℝ) ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
  · rw [one_div, inv_inv, Real.log_pow]
    field_simp
    ring

/-- **Mixing of the hypercube walk from its logarithmic Sobolev constant, in chi-squared
distance.** For `n ≥ 2`, `c ≥ 0` and `t ≥ (n / 2) log (n log 2) + c n`, the law `H_t(x, ·)` of the
continuous-time walk started at any vertex `x` satisfies
`2⁻ⁿ Σ_y (2ⁿ H_t(x, y) - 1)² ≤ e ^ (2 (1 - c))`. -/
theorem sum_sq_two_pow_mul_heatSemigroup_hypercubeWalk_sub_one_div_le {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Bool) {c t : ℝ} (hc : 0 ≤ c) (ht : n / 2 * Real.log (n * Real.log 2) + c * n ≤ t) :
    (∑ y, (2 ^ n * (hypercubeWalk n).heatSemigroup t x y - 1) ^ 2) / 2 ^ n ≤
      Real.exp (2 * (1 - c)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hα, hx, hx1, hT⟩ := hypercubeWalk_mixing_hyps hn x c
  have h := (isReversible_hypercubeWalk n).sum_measureReal_mul_heatSemigroup_div_sub_one_sq_le hα
    hx hx1 hc (hT.trans_le ht)
  simp only [uniformOn_univ_real_singleton_hypercube, div_inv_eq_mul] at h
  rw [Finset.sum_div]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y _ ↦ ?_) h
  ring

/-- **Mixing of the hypercube walk from its logarithmic Sobolev constant, in total variation.** For
`n ≥ 2`, `c ≥ 0` and `t ≥ (n / 2) log (n log 2) + c n`, the law `H_t(x, ·)` of the continuous-time
walk started at any vertex `x` is within total variation `½ Σ_y |H_t(x, y) - 2⁻ⁿ| ≤ e ^ (1 - c) / 2`
of the uniform law. -/
theorem sum_abs_heatSemigroup_hypercubeWalk_sub_div_two_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → Bool)
    {c t : ℝ} (hc : 0 ≤ c) (ht : n / 2 * Real.log (n * Real.log 2) + c * n ≤ t) :
    (∑ y, |(hypercubeWalk n).heatSemigroup t x y - (2 ^ n)⁻¹|) / 2 ≤ Real.exp (1 - c) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hα, hx, hx1, hT⟩ := hypercubeWalk_mixing_hyps hn x c
  simpa only [uniformOn_univ_real_singleton_hypercube] using
    (isReversible_hypercubeWalk n).sum_abs_heatSemigroup_sub_div_two_le hα hx hx1 hc
      (hT.trans_le ht)

/-! ### Examples -/

/-- On the cube of dimension `3`, with `α = 1/6` and `γ = 1/3`, the bound for `c = 1` says that the
walk is within total variation `1/2` of the uniform law at time `(3 / 2) log (3 log 2) + 3`. -/
example (x : Fin 3 → Bool) :
    (∑ y, |(hypercubeWalk 3).heatSemigroup (3 / 2 * Real.log (3 * Real.log 2) + 3) x y - 1 / 8|) /
      2 ≤ 1 / 2 := by
  have h := sum_abs_heatSemigroup_hypercubeWalk_sub_div_two_le (c := 1)
    (t := 3 / 2 * Real.log (3 * Real.log 2) + 3) (by norm_num) x zero_le_one
    (le_of_eq (by norm_num))
  norm_num at h
  exact h

/-- On the square the logarithmic Sobolev constant is `1/4` and the spectral gap is `1/2`. -/
example :
    (hypercubeWalk 2).logSobolevConstant (uniformOn Set.univ) = 1 / 4 ∧
      (hypercubeWalk 2).spectralGap (uniformOn Set.univ) = 1 / 2 := by
  rw [logSobolevConstant_hypercubeWalk, spectralGap_hypercubeWalk]
  norm_num

end TauCeti.Probability
