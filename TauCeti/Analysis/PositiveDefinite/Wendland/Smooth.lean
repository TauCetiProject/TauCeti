/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PositiveDefinite.Wendland.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Analysis.Calculus.Deriv.PositivePart
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Smoothness of Wendland's functions

Wendland's function `φ_{d,k}` (`TauCeti.wendland`) is `C^{2k}` as an even function on `ℝ`,
`r ↦ φ_{d,k}(|r|)`, and as a radial function `x ↦ φ_{d,k}(‖x‖)` on every real inner product space.

Two facts combine. First, Wendland's operator `(I φ)(r) = ∫_r^∞ t φ(t) dt` raises the smoothness
of a profile by one (`ContDiff.radialIntegral`), and the truncated power `(1 - r)₊^{n+1}` is
`Cⁿ`, so `φ_{d,k} = I^k (1 - r)₊^{⌊d/2⌋ + k + 1}` is `C^{⌊d/2⌋ + 2k}` on all of `ℝ`; away from the
origin the norm is smooth, so this settles the radial function off the origin. Second, on
`[0, 1]` the function `φ_{d,k}` is a polynomial whose coefficients of odd degree below `2k`
vanish, since `I` turns a polynomial `p` into `Q(1) - Q(r)` with `Q' = X p`
(`TauCeti.exists_eqOn_wendland_coeff_odd`); a polynomial in `‖x‖` with this property is `C^{2k}`
(`Polynomial.contDiff_eval_norm`), which settles the radial function near the origin. The even
function on `ℝ` is the radial function on the one-dimensional space `ℝ`.

## Main results

* `TauCeti.hasDerivAt_wendlandTruncatedPower`, `TauCeti.contDiff_wendlandTruncatedPower`: the
  derivative of `(1 - r)₊^ℓ` for `ℓ ≠ 1` is `-ℓ (1 - r)₊^{ℓ-1}`, and `(1 - r)₊^{n+1}` is `Cⁿ`.
* `TauCeti.hasDerivAt_radialIntegral`: for continuous `φ` with `t φ(t)` integrable on `(0, ∞)`,
  `I φ` has derivative `-r φ(r)` at every `r`.
* `ContDiff.radialIntegral`: if `φ` is `Cⁿ`, then `I φ` is `C^{n+1}`.
* `TauCeti.contDiff_iterate_radialIntegral_wendlandTruncatedPower`: `I^k (1 - r)₊^{n+1}` is
  `C^{n+k}`.
* `TauCeti.exists_eqOn_wendland_coeff_odd`: on `[0, 1]` the function `φ_{d,k}` is a polynomial
  whose coefficients of odd degree below `2k` vanish (Wendland, Theorem 9.12).
* `TauCeti.contDiff_wendland_norm`: `x ↦ φ_{d,k}(‖x‖)` is `C^{2k}` on every real inner product
  space.
* `TauCeti.contDiff_wendland`: `r ↦ φ_{d,k}(|r|)` is `C^{2k}` on `ℝ`, and `x ↦ φ_{d,k}(‖x‖)` is
  `C^{2k}` on every `ℝᵐ` (Wendland, Theorem 9.13 and Lemma 9.8).

The order `2k` cannot be raised in general: `φ_{1,0}(|r|) = (1 - |r|)₊` is not differentiable at
`0`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge University Press, 2005, Lemma 9.8, p. 124,
  and Theorems 9.12-9.13, p. 128.
-/

public section

open MeasureTheory Set Polynomial

namespace TauCeti

/-! ### The truncated power -/

/-- The derivative of the truncated power: for `ℓ ≠ 1`, `(1 - r)₊^ℓ` has derivative
`-ℓ (1 - r)₊^{ℓ-1}` at every real `r`. For `ℓ = 1` it is not differentiable at `1`. -/
theorem hasDerivAt_wendlandTruncatedPower {ℓ : ℕ} (hℓ : ℓ ≠ 1) (r : ℝ) :
    HasDerivAt (wendlandTruncatedPower ℓ) (-(ℓ * wendlandTruncatedPower (ℓ - 1) r)) r := by
  rw [funext (wendlandTruncatedPower_def ℓ), wendlandTruncatedPower_def]
  simpa only [id_eq, mul_neg_one] using ((hasDerivAt_id r).const_sub 1).max_zero_pow hℓ

/-- The truncated power `(1 - r)₊^{n+1}` is `Cⁿ` on `ℝ`. -/
theorem contDiff_wendlandTruncatedPower (n : ℕ) :
    ContDiff ℝ n (wendlandTruncatedPower (n + 1)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_wendlandTruncatedPower 1
  | succ n ih =>
    have hd (r : ℝ) := hasDerivAt_wendlandTruncatedPower (ℓ := n + 1 + 1) (by omega) r
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hd r).differentiableAt, by simp, ?_⟩
    rw [funext fun r ↦ (hd r).deriv, Nat.add_sub_cancel]
    exact (contDiff_const.mul ih).neg

/-! ### Wendland's operator on smooth profiles -/

/-- **The derivative of Wendland's operator.** For continuous `φ` with `t ↦ t φ(t)` integrable on
`(0, ∞)`, `TauCeti.radialIntegral φ`, `r ↦ ∫_r^∞ t φ(t) dt`, has derivative `-r φ(r)` at every
real `r`. -/
theorem hasDerivAt_radialIntegral {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hint : IntegrableOn (fun t ↦ t * φ t) (Ioi 0)) (r : ℝ) :
    HasDerivAt (radialIntegral φ) (-(r * φ r)) r := by
  have hg : Continuous fun t ↦ t * φ t := continuous_id.mul hφ
  -- `∫_s^∞ = ∫_0^∞ - ∫_0^s`, a constant minus a primitive of `t φ(t)`
  have heq : radialIntegral φ = fun s ↦ (∫ t in Ioi 0, t * φ t) - ∫ t in 0..s, t * φ t := by
    funext s
    rw [radialIntegral_def, ← intervalIntegral.integral_interval_add_Ioi'
      (hg.intervalIntegrable s 0) hint, intervalIntegral.integral_symm]
    ring
  rw [heq, ← zero_sub]
  exact (hasDerivAt_const r _).sub (hg.integral_hasStrictDerivAt 0 r).hasDerivAt

end TauCeti

/-- **Wendland's operator raises smoothness by one.** If `φ` is `Cⁿ` on `ℝ`, then
`TauCeti.radialIntegral φ`, `r ↦ ∫_r^∞ t φ(t) dt`, is `C^{n+1}`: its derivative is `-r φ(r)`
when `t ↦ t φ(t)` is integrable on `(0, ∞)`, and otherwise it is the junk value `0` everywhere. -/
theorem ContDiff.radialIntegral {φ : ℝ → ℝ} {n : ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ (n + 1) (TauCeti.radialIntegral φ) := by
  have hg : Continuous fun t ↦ t * φ t := continuous_id.mul hφ.continuous
  by_cases hint : IntegrableOn (fun t ↦ t * φ t) (Ioi 0)
  · have hd := TauCeti.hasDerivAt_radialIntegral hφ.continuous hint
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hd r).differentiableAt, by simp, ?_⟩
    rw [funext fun r ↦ (hd r).deriv]
    exact (contDiff_id.mul hφ).neg
  · have h0 : TauCeti.radialIntegral φ = 0 := by
      funext r
      rw [Pi.zero_apply, TauCeti.radialIntegral_def]
      refine integral_undef fun h ↦ hint (((hg.integrableOn_Icc (a := 0) (b := r)).union h).mono_set
        fun t ht ↦ ?_)
      rcases le_or_gt t r with htr | htr
      exacts [Or.inl ⟨le_of_lt ht, htr⟩, Or.inr htr]
    rw [h0]
    exact contDiff_zero_fun

namespace TauCeti

/-! ### Wendland's functions -/

/-- The iterates of Wendland's operator on a truncated power: `I^k (1 - r)₊^{n+1}` is `C^{n+k}`
on `ℝ`. -/
theorem contDiff_iterate_radialIntegral_wendlandTruncatedPower (n k : ℕ) :
    ContDiff ℝ (n + k : ℕ) (radialIntegral^[k] (wendlandTruncatedPower (n + 1))) := by
  induction k with
  | zero => exact contDiff_wendlandTruncatedPower n
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    exact_mod_cast ih.radialIntegral

/-- **The odd coefficients of `φ_{d,k}` vanish below `2k`** (Wendland, Theorem 9.12). On `[0, 1]`
the function `φ_{d,k}` agrees with a polynomial whose coefficients of odd degree below `2k`
vanish. -/
theorem exists_eqOn_wendland_coeff_odd (d k : ℕ) :
    ∃ q : ℝ[X], EqOn (wendland d k) q.eval (Icc 0 1) ∧ ∀ j, Odd j → j < 2 * k → q.coeff j = 0 := by
  suffices ∀ i, ∃ q : ℝ[X], EqOn (radialIntegral^[i] (wendlandTruncatedPower (d / 2 + k + 1)))
      q.eval (Icc 0 1) ∧ ∀ j, Odd j → j < 2 * i → q.coeff j = 0 by
    rw [wendland_def]
    exact this k
  intro i
  induction i with
  | zero =>
    refine ⟨(1 - X) ^ (d / 2 + k + 1), fun r hr ↦ ?_, fun j _ hj ↦ (Nat.not_lt_zero j hj).elim⟩
    simp [wendlandTruncatedPower_of_le_one _ hr.2]
  | succ i ih =>
    obtain ⟨p, hp, hodd⟩ := ih
    obtain ⟨Q, hQ⟩ := derivative_surjective (X * p)
    refine ⟨C (Q.eval 1) - Q, fun r hr ↦ ?_, fun j hj hji ↦ ?_⟩
    · have h1 := (exists_eqOn_iterate_radialIntegral_wendlandTruncatedPower
        (ℓ := d / 2 + k + 1) (by omega) 0 i).2
      rw [Function.iterate_succ_apply', radialIntegral_eq_eval_sub hQ hr.2
        (fun t ht ↦ h1 t ht.le) (hp.mono (Icc_subset_Icc_left hr.1))]
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by have := hj.pos; omega⟩
      have h := congrArg (·.coeff m) hQ
      simp only [coeff_derivative] at h
      rw [coeff_sub, coeff_C_of_ne_zero (by omega), zero_sub, neg_eq_zero]
      rcases m with _ | m
      · simpa using h
      · have hm : Odd m := by
          obtain ⟨c, hc⟩ := hj
          exact ⟨c - 1, by omega⟩
        rw [coeff_X_mul, hodd m hm (by omega)] at h
        exact (mul_eq_zero.1 h).resolve_right (by positivity)

/-- **Wendland's functions are `C^{2k}` as radial functions.** On every real inner product space
`E`, the radial function `x ↦ φ_{d,k}(‖x‖)` is `C^{2k}`. -/
theorem contDiff_wendland_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d k : ℕ) : ContDiff ℝ (2 * k) fun x : E ↦ wendland d k ‖x‖ := by
  obtain ⟨q, hq, hodd⟩ := exists_eqOn_wendland_coeff_odd d k
  have hφ : ContDiff ℝ (2 * k) (wendland d k) := by
    have h := contDiff_iterate_radialIntegral_wendlandTruncatedPower (d / 2 + k) k
    rw [← wendland_def] at h
    exact h.of_le (by norm_cast; omega)
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h := q.contDiff_eval_norm (E := E) (n := 2 * k) fun j hj hjo ↦
      hodd j hjo (by obtain ⟨c, hc⟩ := hjo; omega)
    push_cast at h
    refine h.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with y hy
    exact hq ⟨norm_nonneg y, (mem_ball_zero_iff.1 hy).le⟩
  · exact hφ.contDiffAt.comp x (contDiffAt_norm ℝ hx)

/-- **Smoothness of Wendland's functions** (Wendland, Theorem 9.13 and Lemma 9.8). The even
extension `r ↦ φ_{d,k}(|r|)` is `C^{2k}` on `ℝ`, and the radial function `x ↦ φ_{d,k}(‖x‖)` is
`C^{2k}` on every `ℝᵐ`. -/
theorem contDiff_wendland (d k : ℕ) :
    ContDiff ℝ (2 * k) (fun r : ℝ ↦ wendland d k |r|) ∧
      ∀ m : ℕ, ContDiff ℝ (2 * k) (fun x : EuclideanSpace ℝ (Fin m) ↦ wendland d k ‖x‖) := by
  refine ⟨?_, fun m ↦ contDiff_wendland_norm d k⟩
  simpa only [Real.norm_eq_abs] using contDiff_wendland_norm (E := ℝ) d k

end TauCeti
