/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Taylor.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Taylor remainders, uniformly on compact sets

Let `f : E → F` be a map of class `C^n` between real normed spaces. Its Taylor remainder of order
`n` at `x`, evaluated at `y`, is `f y - taylorPolynomial n f x y`. This file proves that it is
`o(‖y - x‖ ^ n)` uniformly for `x` in a compact set `K`. This only needs `f` to be `C^n` at each
point of `K`, and `y` is not required to belong to `K`: the `n`-th derivative is uniformly close to
its value at `x` on a ball around `x` whose radius does not depend on `x ∈ K`, and the remainder is
bounded by the oscillation of the `n`-th derivative on the segment from `x` to `y`. No dimension or
completeness assumption is made.

The second-order remainder is also given in terms of `fderiv`, as

  `f b - f a - Df(a) (b - a) - ½ D²f(a) (b - a) (b - a)`,

and is a continuous function of `(a, b)`. These are the estimates used in the proof of Itô's formula
for semimartingales with values in a normed space: summed over the cells of finer and finer grids,
the second-order remainders along a càdlàg path with bounded quadratic sums converge to the sum of
the remainders at its jumps.

## Main statements

* `TauCeti.exists_pos_forall_norm_sub_taylorPolynomial_le_of_isCompact`: the remainder of order
  `n` is `o(‖y - x‖ ^ n)`, uniformly for `x` in a compact set.
* `TauCeti.exists_pos_forall_norm_sub_taylorWithinEval_le_of_isCompact`: the same for a function
  of a real variable and Mathlib's Taylor polynomials `taylorWithinEval`.
* `ContDiff.norm_taylorRemainder_fderiv_le`: the second-order remainder is at most
  `C / 2 * ‖b - a‖ ^ 2` if `D²f` stays within `C` of `D²f(a)` on the segment from `a` to `b`.
* `ContDiff.exists_norm_taylor_remainder_le`: the second-order remainder is `o(‖b - a‖ ^ 2)`,
  uniformly for `a` in a compact set.
* `ContDiff.continuous_taylorRemainder_fderiv`: the second-order remainder is jointly continuous.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §27.1.
-/

public section

open Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

namespace TauCeti

/-- **Taylor's theorem, uniformly on compact sets.** If `f` is `C^n` at each point of a compact set
`K`, then its Taylor remainder of order `n` at `x`, evaluated at `y`, is `o(‖y - x‖ ^ n)` uniformly
for `x ∈ K`. The point `y` need not belong to `K`. -/
theorem exists_pos_forall_norm_sub_taylorPolynomial_le_of_isCompact {n : ℕ} {K : Set E}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, ‖y - x‖ ≤ δ →
      ‖f y - taylorPolynomial n f x y‖ ≤ ε * ‖y - x‖ ^ n := by
  -- Within `δ` of `x ∈ K`, `f` is `C^n` and its `n`-th derivative is within `ε` of that at `x`.
  have hU : {x | ContDiffAt ℝ n f x} ∈ nhdsSet K :=
    mem_nhdsSet_iff_forall.2 fun x hx ↦ (hf x hx).eventually (by simp)
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_mem_and_dist_lt hU
    (fun x hx ↦ (hf x hx).continuousAt_iteratedFDeriv le_rfl) hε
  refine ⟨δ / 2, half_pos hδ, fun x hx y hxy ↦ ?_⟩
  have hseg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (x + t • (y - x)) x < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (by linarith)
  have hbound := norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le
    (fun t ht ↦ (h x hx _ (hseg ht)).1) (B := ε * ‖y - x‖ ^ n) fun t ht ↦ by
      rw [← sub_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← dist_eq_norm]
      gcongr
      exact (h x hx _ (hseg ht)).2.le
  rw [add_sub_cancel, ← taylorPolynomial_apply] at hbound
  exact hbound.trans (div_le_self (by positivity) (mod_cast n.factorial_pos))

/-- Taylor's theorem, uniformly on compact sets, for a function of a real variable: if `f` is `C^n`
at each point of a compact set `K`, then `f y - taylorWithinEval f n univ x y` is `o(|y - x| ^ n)`
uniformly for `x ∈ K`. The point `y` need not belong to `K`. -/
theorem exists_pos_forall_norm_sub_taylorWithinEval_le_of_isCompact {f : ℝ → F} {n : ℕ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y, |y - x| ≤ δ →
      ‖f y - taylorWithinEval f n univ x y‖ ≤ ε * |y - x| ^ n := by
  simpa only [taylorPolynomial_eq_taylorWithinEval, Real.norm_eq_abs] using
    exists_pos_forall_norm_sub_taylorPolynomial_le_of_isCompact hK hf hε

end TauCeti

namespace ContDiff

/-- **Oscillation bound for the second-order Taylor remainder.** If `D²f` stays within `C` of
`D²f(a)` on the segment from `a` to `b`, then the second-order Taylor remainder of `f` at `a`,
evaluated at `b`, is at most `C / 2 * ‖b - a‖ ^ 2`. -/
theorem norm_taylorRemainder_fderiv_le (hf : ContDiff ℝ 2 f) {a b : E} {C : ℝ}
    (hC : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) a‖ ≤ C) :
    ‖f b - f a - fderiv ℝ f a (b - a) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) a (b - a) (b - a)‖ ≤
      C / 2 * ‖b - a‖ ^ 2 := by
  have h := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le_of_norm_sub_le (n := 2) (x := a)
    (y := b - a) (fun _ _ ↦ hf.contDiffAt) (B := C * ‖b - a‖ ^ 2) fun t ht ↦ by
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, ← sub_apply, ← sub_apply, pow_two,
        ← mul_assoc]
      refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
      gcongr
      exact hC _ (segment_eq_image' ℝ a b ▸ mem_image_of_mem _ ht)
  rw [add_sub_cancel, ← TauCeti.taylorPolynomial_apply, TauCeti.taylorPolynomial_two, ← sub_sub,
    ← sub_sub] at h
  exact h.trans_eq (by rw [Nat.factorial_two, Nat.cast_ofNat]; ring)

/-- **The second-order Taylor remainder is `o(‖b - a‖ ^ 2)`, uniformly on compact sets.** For `f` of
class `C²`, `K` compact and `ε > 0`, the second-order Taylor remainder of `f` at `a ∈ K`, evaluated
at a point `b` close enough to `a`, is at most `ε * ‖b - a‖ ^ 2`. -/
theorem exists_norm_taylor_remainder_le (hf : ContDiff ℝ 2 f) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a ∈ K, ∀ b, ‖b - a‖ ≤ δ →
      ‖f b - f a - fderiv ℝ f a (b - a) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) a (b - a) (b - a)‖ ≤
        ε * ‖b - a‖ ^ 2 := by
  simpa only [TauCeti.taylorPolynomial_two, ← sub_sub] using
    TauCeti.exists_pos_forall_norm_sub_taylorPolynomial_le_of_isCompact (n := 2) hK
      (fun _ _ ↦ hf.contDiffAt) hε

/-- The second-order Taylor remainder of a map of class `C²` is a continuous function of the base
point and of the evaluation point. -/
theorem continuous_taylorRemainder_fderiv (hf : ContDiff ℝ 2 f) :
    Continuous fun p : E × E ↦ f p.2 - f p.1 - fderiv ℝ f p.1 (p.2 - p.1) -
      (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) p.1 (p.2 - p.1) (p.2 - p.1) := by
  refine ((hf.continuous.comp continuous_snd).sub
    (hf.continuous_taylorPolynomial (m := 2))).congr fun p ↦ ?_
  simp only [Pi.sub_apply, Function.comp_apply, TauCeti.taylorPolynomial_two, ← sub_sub]

end ContDiff
