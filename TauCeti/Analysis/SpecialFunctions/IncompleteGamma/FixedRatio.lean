/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RatioPoly
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.Analysis.Complex.Polynomial.Conjugation
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral
import TauCeti.Analysis.SpecialFunctions.Pow.Sector

/-!
# The incomplete Gamma functions for a large parameter and a fixed ratio

For a fixed ratio `λ = z/a`, the incomplete Gamma functions have expansions in powers of `a^{−1}`
away from the transition point `λ = 1`: with the polynomials `b_k`
(`TauCeti.incompleteGammaRatioPoly`) of DLMF 8.11.8–8.11.9,

* `γ(a, λa) ∼ (λa)^a e^{−λa} a^{−1} ∑ (−1)^k b_k(λ)/((1 − λ)^{2k+1} a^k)` for `0 < λ < 1` and
  `|ph a| ≤ π/2 − δ` (DLMF 8.11.6);
* `Γ(a, λa) ∼ (λa)^a e^{−λa} a^{−1} ∑ (−1)^k b_k(λ)/((λ − 1)^{2k+1} a^k)` for `λ > 1` and
  `|ph a| ≤ 3π/2 − δ` (DLMF 8.11.7).

DLMF writes the general term as `(−a)^k b_k(λ)/(z − a)^{2k+1}`. The sector of the second expansion
is wider than the principal sheet, so it is stated for the continuation
`Complex.upperIncompleteGammaLog` in the logarithmic coordinate `α` of `a = e^α`.

## Main results

* `Complex.hasAsymptoticExpansion_lowerIncompleteGamma_ofReal_mul`: DLMF 8.11.6;
* `Complex.hasAsymptoticExpansion_upperIncompleteGammaLog_exp_add_log`: DLMF 8.11.7 in
  `|ph a| ≤ 3π/2 − δ`;
* `Complex.hasAsymptoticExpansion_upperIncompleteGamma_ofReal_mul`: DLMF 8.11.7 for the principal
  function `Γ(a, λa)`, as `a → ∞` in the slit plane, up to the cut;
* `Complex.norm_mul_lowerIncompleteGamma_ofReal_mul_sub_sum_le`,
  `Complex.norm_mul_upperIncompleteGamma_ofReal_mul_sub_sum_le`: for `Re a > 0` the remainder after
  `n` terms is at most `|a|/Re a` times the first neglected term.

## Implementation notes

Let `q_k(s) = (−1)^k b_k(s)/(s − 1)^{2k+1}`. The recurrence for `b_k` says
`s q_k′ = (s − 1) q_{k+1}`, so that, as a function of the logarithm `v` of the ratio, the remainder
`e^{−aα} Γ(a, e^{α+v}) − e^{a(v − e^v)} ∑_{k<n} q_k(e^v) a^{−k−1}` has the derivative
`−a^{−n} e^{a(v − e^v)} (e^v − 1) q_n(e^v)`. Its value at `v = log λ` is therefore bounded by the
mean value inequality along any path that leads to a point where the remainder is known to be small,
and no contour has to be deformed. For `Re a > 0` the path is the real axis, towards `+∞` for
`λ > 1` and towards `−∞` for `λ < 1`; there `|e^{a(v − e^v)} (e^v − 1)|` is, up to sign, the
derivative of `|e^{a(v − e^v)}|/Re a`, which gives the explicit bound. For the other values of
`ph a` the path turns into a vertical segment, on which `Re (a (v − e^v))` decreases, and ends where
`|ph (a e^v)| < π/2` and `Complex.norm_upperIncompleteGammaLog_le` applies. When `Re a < 0` it first
follows the real axis almost to the saddle point `v = 0`.

## References

* NIST Digital Library of Mathematical Functions, §8.11(iii), <https://dlmf.nist.gov/8.11.iii>.
* F. G. Tricomi, *Asymptotische Eigenschaften der unvollständigen Gammafunktion*, Math. Z. **53**
  (1950), 136–148.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §11.2.
-/

public section

noncomputable section

open Asymptotics Filter Finset Polynomial
open scoped Nat Real Topology

namespace Complex

open TauCeti

/-! ### The coefficients as rational functions of the ratio -/

section Coeff

variable {𝕜 : Type*}

/-- The coefficient `q_k(s) = (−1)^k b_k(s)/(s − 1)^{2k+1}` of DLMF 8.11.7. -/
private def ratioCoeff [Field 𝕜] (k : ℕ) (s : 𝕜) : 𝕜 :=
  (-1) ^ k * aeval s (incompleteGammaRatioPoly k) / (s - 1) ^ (2 * k + 1)

private theorem ratioCoeff_zero [Field 𝕜] (s : 𝕜) : ratioCoeff 0 s = (s - 1)⁻¹ := by
  simp [ratioCoeff]

private theorem ofReal_ratioCoeff (k : ℕ) (x : ℝ) :
    ((ratioCoeff k x : ℝ) : ℂ) = ratioCoeff k (x : ℂ) := by
  simp only [ratioCoeff, ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one, ofReal_sub,
    Polynomial.ofReal_aeval]

/-- `s q_k′(s) = (s − 1) q_{k+1}(s)`, which is the recurrence DLMF 8.11.9. -/
private theorem hasDerivAt_ratioCoeff [NontriviallyNormedField 𝕜] (k : ℕ) {s : 𝕜} (hs0 : s ≠ 0)
    (hs1 : s ≠ 1) :
    HasDerivAt (ratioCoeff k) ((s - 1) * ratioCoeff (k + 1) s / s) s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hnum := ((incompleteGammaRatioPoly k).hasDerivAt_aeval s).const_mul ((-1 : 𝕜) ^ k)
  have hden := ((hasDerivAt_id s).sub_const 1).pow (2 * k + 1)
  refine (hnum.div hden (pow_ne_zero _ h1)).congr_deriv ?_
  simp only [ratioCoeff, incompleteGammaRatioPoly_succ, map_add, map_mul, map_sub, map_one,
    aeval_X, id, Pi.pow_apply, Nat.add_sub_cancel, map_ofNat, map_natCast]
  push_cast
  field_simp
  ring

/-- Away from `s = 1`, the coefficients are bounded together with `(s − 1) q_k(s)`. -/
private theorem exists_norm_ratioCoeff_le_aux (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, ρ ≤ ‖s - 1‖ →
      ‖ratioCoeff k s‖ ≤ M ∧ ‖(s - 1) * ratioCoeff k s‖ ≤ M := by
  set K : ℝ := ((2 * k - 1)‼ : ℝ) * (1 + 2 / ρ) ^ k
  have _hK : 0 ≤ K := by positivity
  refine ⟨K / ρ ^ k / ρ + K / ρ ^ k, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < ‖s - 1‖ := hρ.trans_le hs
  have hb : ‖aeval s (incompleteGammaRatioPoly k)‖ ≤ K * ‖s - 1‖ ^ k := by
    refine (norm_aeval_incompleteGammaRatioPoly_le k s).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    have h1 : ‖s‖ ≤ ‖s - 1‖ + 1 := by simpa using norm_add_le (s - 1) 1
    have h2 : 2 ≤ 2 / ρ * ‖s - 1‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      linarith
    linarith
  have hq : ‖(s - 1) * ratioCoeff k s‖ ≤ K / ρ ^ k := by
    calc ‖(s - 1) * ratioCoeff k s‖
        = ‖aeval s (incompleteGammaRatioPoly k)‖ / ‖s - 1‖ ^ k / ‖s - 1‖ ^ k := by
          simp only [ratioCoeff, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          field_simp
          ring
      _ ≤ K / ‖s - 1‖ ^ k := by
          gcongr
          rwa [div_le_iff₀ (by positivity)]
      _ ≤ K / ρ ^ k := by gcongr
  refine ⟨le_add_of_le_of_nonneg ?_ (by positivity), le_add_of_nonneg_of_le (by positivity) hq⟩
  rw [norm_mul, mul_comm, ← le_div_iff₀ hs0] at hq
  exact hq.trans (by gcongr)

/-- One bound for all coefficients up to the `n`-th. -/
private theorem exists_norm_ratioCoeff_le (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ n, ∀ s : ℂ, ρ ≤ ‖s - 1‖ →
      ‖ratioCoeff k s‖ ≤ M ∧ ‖(s - 1) * ratioCoeff k s‖ ≤ M := by
  choose M hM0 hM using fun k => exists_norm_ratioCoeff_le_aux k hρ
  refine ⟨∑ k ∈ range (n + 1), M k, sum_nonneg fun k _ => hM0 k, fun k hk s hs => ?_⟩
  have hle := single_le_sum (fun j _ => hM0 j) (mem_range_succ_iff.2 hk)
  exact ⟨(hM k s hs).1.trans hle, (hM k s hs).2.trans hle⟩

private theorem abs_ratioCoeff_eq (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |ratioCoeff k x| = aeval x (incompleteGammaRatioPoly k) / |x - 1| ^ (2 * k + 1) := by
  rw [ratioCoeff, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg (aeval_incompleteGammaRatioPoly_nonneg k hx)]

/-- On `[0, 1)` the coefficients increase in absolute value. -/
private theorem abs_ratioCoeff_le_of_le_of_lt_one (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y < 1) : |ratioCoeff k x| ≤ |ratioCoeff k y| := by
  rw [abs_ratioCoeff_eq k hx, abs_ratioCoeff_eq k (hx.trans hxy), abs_sub_comm x, abs_sub_comm y,
    abs_of_pos (by linarith : 0 < 1 - x), abs_of_pos (by linarith : 0 < 1 - y)]
  have := aeval_incompleteGammaRatioPoly_mono k hx hxy
  have := aeval_incompleteGammaRatioPoly_nonneg k (hx.trans hxy)
  have : 0 < 1 - y := by linarith
  gcongr

/-- On `(1, ∞)` the coefficients decrease in absolute value. -/
private theorem abs_ratioCoeff_le_of_one_lt_of_le (k : ℕ) {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    |ratioCoeff k y| ≤ |ratioCoeff k x| := by
  have hd (t : ℝ) (ht : 1 < t) := (hasDerivAt_ratioCoeff k (by linarith : t ≠ 0) ht.ne').const_mul
    ((-1 : ℝ) ^ k)
  -- `(−1)^k q_k` is nonnegative on `(1, ∞)`, and its derivative is `−(t − 1)/t` times the next one
  have habs (j : ℕ) {t : ℝ} (ht : 1 < t) : |ratioCoeff j t| = (-1) ^ j * ratioCoeff j t := by
    rw [abs_ratioCoeff_eq j (by linarith), abs_of_pos (by linarith), ratioCoeff, ← mul_div_assoc,
      ← mul_assoc, ← mul_pow]
    simp
  have hanti : AntitoneOn (fun t => (-1 : ℝ) ^ k * ratioCoeff k t) (Set.Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    have ht : 1 < t := interior_subset ht
    rw [(hd t ht).deriv]
    have h := abs_nonneg (ratioCoeff (k + 1) t)
    rw [habs (k + 1) ht, pow_succ] at h
    have h' : 0 ≤ (t - 1) / t := div_nonneg (by linarith) (by linarith)
    calc _ = -((t - 1) / t * ((-1) ^ k * -1 * ratioCoeff (k + 1) t)) := by ring
      _ ≤ 0 := neg_nonpos.2 (mul_nonneg h' h)
  rw [habs k hx, habs k (hx.trans_le hxy)]
  exact hanti hx (hx.trans_le hxy) hxy

end Coeff

/-! ### The normalized remainder -/

/-- The remainder after `n` terms, normalized by `e^{−a(log λ − λ)}` with `a = e^α`, as a function
of the logarithm `v` of the ratio. -/
private def remainder (l : ℝ) (n : ℕ) (α v : ℂ) : ℂ :=
  cexp (-(cexp α * (α + (Real.log l - l)))) * upperIncompleteGammaLog (cexp α) (α + v) -
    cexp (cexp α * (v - cexp v - (Real.log l - l))) *
      ∑ k ∈ range n, ratioCoeff k (cexp v) / cexp α ^ (k + 1)

variable {l : ℝ} {n : ℕ} {α : ℂ}

/-- The remainder has an explicit derivative, of the order of the first neglected term. -/
private theorem hasDerivAt_remainder (l : ℝ) (n : ℕ) (α : ℂ) {v : ℂ} (hv : cexp v ≠ 1) :
    HasDerivAt (remainder l n α)
      (-(cexp (cexp α * (v - cexp v - (Real.log l - l))) *
        ((cexp v - 1) * ratioCoeff n (cexp v)) / cexp α ^ n)) v := by
  have hv1 : cexp v - 1 ≠ 0 := sub_ne_zero.2 hv
  have ha : cexp α ≠ 0 := exp_ne_zero α
  have hΓ := ((hasDerivAt_upperIncompleteGammaLog (cexp α) (α + v)).comp_const_add α v).const_mul
    (cexp (-(cexp α * (α + (Real.log l - l)))))
  have hE : HasDerivAt (fun v => cexp (cexp α * (v - cexp v - (Real.log l - l))))
      (cexp (cexp α * (v - cexp v - (Real.log l - l))) * (cexp α * (1 - cexp v))) v :=
    ((((hasDerivAt_id v).sub (hasDerivAt_exp v)).sub_const _).const_mul _).cexp
  have hq (k : ℕ) : HasDerivAt (fun v => ratioCoeff k (cexp v))
      ((cexp v - 1) * ratioCoeff (k + 1) (cexp v)) v :=
    ((hasDerivAt_ratioCoeff k (exp_ne_zero v) hv).comp v (hasDerivAt_exp v)).congr_deriv
      (div_mul_cancel₀ _ (exp_ne_zero v))
  have hS := HasDerivAt.fun_sum (u := range n) fun k _ => (hq k).div_const (cexp α ^ (k + 1))
  refine (hΓ.sub (hE.mul hS)).congr_deriv ?_
  -- the sums telescope
  have htel : ∑ k ∈ range n, (cexp v - 1) * ratioCoeff (k + 1) (cexp v) / cexp α ^ (k + 1) -
      cexp α * (cexp v - 1) * ∑ k ∈ range n, ratioCoeff k (cexp v) / cexp α ^ (k + 1) =
        (cexp v - 1) * ratioCoeff n (cexp v) / cexp α ^ n - 1 := by
    have h := sum_range_sub (fun k => (cexp v - 1) * ratioCoeff k (cexp v) / cexp α ^ k) n
    rw [ratioCoeff_zero, mul_inv_cancel₀ hv1, pow_zero, div_one] at h
    rw [← h, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    field_simp
  have hexp : cexp (-(cexp α * (α + (Real.log l - l)))) *
      cexp (cexp α * (α + v) - cexp (α + v)) =
        cexp (cexp α * (v - cexp v - (Real.log l - l))) := by
    rw [← exp_add, exp_add α v]
    ring_nf
  linear_combination (-1 : ℂ) * hexp - cexp (cexp α * (v - cexp v - (Real.log l - l))) * htel

/-- The increment of the remainder along a segment, by the mean value inequality. -/
private theorem norm_remainder_sub_le {p d : ℂ} {s t : ℝ} (hst : s ≤ t)
    (hne : ∀ x ∈ Set.Icc s t, cexp (p + (x : ℝ) * d) ≠ 1) {B B' : ℝ → ℝ}
    (hB : ∀ x ∈ Set.Icc s t, HasDerivAt B (B' x) x)
    (hle : ∀ x ∈ Set.Icc s t, ‖cexp (p + (x : ℝ) * d) - 1‖ * ‖ratioCoeff n (cexp (p + x * d))‖ *
      Real.exp (cexp α * (p + x * d - cexp (p + x * d) - (Real.log l - l))).re /
        ‖cexp α‖ ^ n * ‖d‖ ≤ B' x) :
    ‖remainder l n α (p + t * d) - remainder l n α (p + s * d)‖ ≤ B t - B s := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc s t) :=
    ((hasDerivAt_remainder l n α (hne x hx)).comp (x : ℂ)
      (((hasDerivAt_id (x : ℂ)).mul_const d).const_add p)).comp_ofReal
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun x : ℝ => remainder l n α (p + x * d) - remainder l n α (p + s * d))
    (B := fun x => B x - B s) (a := s) (b := t)
    (fun x hx => ((hd x hx).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((hd x (Set.Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt)
    (by simp) (fun x hx => ((hB x hx).sub_const _).continuousAt.continuousWithinAt)
    (fun x hx => ((hB x (Set.Ico_subset_Icc_self hx)).sub_const _).hasDerivWithinAt)
    (fun x hx => ?_) ⟨hst, le_rfl⟩
  refine (le_of_eq ?_).trans (hle x (Set.Ico_subset_Icc_self hx))
  simp only [norm_mul, norm_neg, norm_div, norm_pow, norm_exp, one_mul]
  ring

/-- A bound of the remainder where the continued `Γ(a, e^{α + v})` is elementary. -/
private theorem norm_remainder_le {v : ℂ} {c S : ℝ} (hc : 0 ≤ c) (hac : (cexp α).re - 1 ≤ c)
    (him : |(α + v).im| < π / 2) (hcv : c < (cexp (α + v)).re)
    (hS : ‖∑ k ∈ range n, ratioCoeff k (cexp v) / cexp α ^ (k + 1)‖ ≤ S) :
    ‖remainder l n α v‖ ≤
      Real.exp (cexp α * (v - cexp v - (Real.log l - l))).re *
        (((cexp (α + v)).re - c)⁻¹ + S) := by
  have hexp : cexp (-(cexp α * (α + (Real.log l - l)))) *
      cexp (cexp α * (α + v) - cexp (α + v)) =
        cexp (cexp α * (v - cexp v - (Real.log l - l))) := by
    rw [← exp_add, exp_add α v]
    ring_nf
  have hΓ := norm_upperIncompleteGammaLog_le hc hac him hcv
  rw [remainder, ← norm_exp, ← hexp]
  refine ((norm_sub_le _ _).trans (add_le_add ?_ ?_)).trans_eq (mul_add _ _ _).symm
  · rw [norm_mul, norm_mul, mul_assoc]
    gcongr
  · rw [norm_mul]
    gcongr

/-- At `v = log λ` the remainder is that of the normalized `Γ(a, λa)`, divided by `a`. -/
private theorem exp_mul_remainder_log (hl : 0 < l) (n : ℕ) (α : ℂ) :
    cexp α * remainder l n α (Real.log l) =
      cexp α * cexp (-(cexp α * (α + (Real.log l - l)))) *
          upperIncompleteGammaLog (cexp α) (α + Real.log l) -
        ∑ k ∈ range n, ratioCoeff k (l : ℂ) / cexp α ^ k := by
  have he : cexp (Real.log l) = l := by rw [← ofReal_exp, Real.exp_log hl]
  rw [remainder, he, sub_self, mul_zero, exp_zero, one_mul, mul_sub, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have := exp_ne_zero α
  rw [pow_succ]
  field_simp

/-! ### Real ratios: the half-plane `Re a > 0` -/

/-- The increment of the remainder along a real segment on one side of `v = 0`. -/
private theorem norm_remainder_ofReal_sub_le {s t ε M : ℝ} (hst : s ≤ t)
    (hA : (cexp α).re ≠ 0) (h0 : ∀ x ∈ Set.Icc s t, x ≠ 0)
    (hε : ∀ x ∈ Set.Icc s t, |Real.exp x - 1| = ε * (Real.exp x - 1))
    (hM : ∀ x ∈ Set.Icc s t, |ratioCoeff n (Real.exp x)| ≤ M) :
    ‖remainder l n α t - remainder l n α s‖ ≤ M / ‖cexp α‖ ^ n * (ε / (cexp α).re) *
      (Real.exp ((cexp α).re * (s - Real.exp s - (Real.log l - l))) -
        Real.exp ((cexp α).re * (t - Real.exp t - (Real.log l - l)))) := by
  set A := (cexp α).re
  have hB (x : ℝ) : HasDerivAt
      (fun x => -(M / ‖cexp α‖ ^ n * (ε / A) * Real.exp (A * (x - Real.exp x - (Real.log l - l)))))
      (M / ‖cexp α‖ ^ n * (ε * (Real.exp x - 1)) *
        Real.exp (A * (x - Real.exp x - (Real.log l - l)))) x := by
    refine ((((((hasDerivAt_id x).sub (Real.hasDerivAt_exp x)).sub_const _).const_mul
      A).exp.const_mul (M / ‖cexp α‖ ^ n * (ε / A))).neg).congr_deriv ?_
    simp only [id, Pi.sub_apply]
    field_simp
    ring
  have hcast (x : ℝ) : cexp ((0 : ℂ) + x * 1) = (Real.exp x : ℝ) := by simp
  have h := norm_remainder_sub_le (l := l) (n := n) (α := α) (p := 0) (d := 1) hst
    (fun x hx => ?_) (fun x _ => hB x) fun x hx => ?_
  · simp only [zero_add, mul_one] at h
    refine h.trans_eq ?_
    ring
  · rw [hcast]
    exact_mod_cast (Real.exp_eq_one_iff x).not.2 (h0 x hx)
  · have hre : (cexp α * (0 + (x : ℂ) * 1 - cexp (0 + x * 1) - (Real.log l - l))).re =
        A * (x - Real.exp x - (Real.log l - l)) := by
      rw [hcast, ← re_mul_ofReal]
      push_cast
      ring_nf
    rw [hre, hcast, ← ofReal_ratioCoeff, ← ofReal_one, ← ofReal_sub, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, hε x hx, norm_real, norm_one, mul_one]
    have h1 : 0 ≤ ε * (Real.exp x - 1) := hε x hx ▸ abs_nonneg _
    calc _ = |ratioCoeff n (Real.exp x)| / ‖cexp α‖ ^ n * (ε * (Real.exp x - 1)) *
          Real.exp (A * (x - Real.exp x - (Real.log l - l))) := by ring
      _ ≤ _ := by gcongr; exact hM x hx

private theorem re_exp_mul_ofReal_phase (l : ℝ) (α : ℂ) (x : ℝ) :
    (cexp α * (x - cexp x - (Real.log l - l))).re =
      (cexp α).re * (x - Real.exp x - (Real.log l - l)) := by
  rw [← re_mul_ofReal]
  push_cast
  rfl

/-- On the right half-plane the remainder vanishes as the ratio tends to `+∞`. -/
private theorem tendsto_remainder_atTop (l : ℝ) (n : ℕ) (hα : |α.im| < π / 2) :
    Tendsto (fun x : ℝ => remainder l n α x) atTop (𝓝 0) := by
  have hA := re_exp_pos_of_abs_im_lt hα
  set c := max ((cexp α).re - 1) 0
  obtain ⟨M, -, hM⟩ := exists_norm_ratioCoeff_le n one_pos
  have hre (x : ℝ) : (cexp (α + x)).re = (cexp α).re * Real.exp x := by
    rw [exp_add, ← ofReal_exp, re_mul_ofReal]
  have hx : Tendsto (fun x : ℝ => (cexp α).re * Real.exp x) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop hA
  have hphase : Tendsto (fun x : ℝ => (cexp α).re * (x - Real.exp x - (Real.log l - l)))
      atTop atBot := by
    refine (tendsto_atBot_add_const_right _ _ (tendsto_atBot_mono' _ ?_ tendsto_neg_atTop_atBot)
      ).const_mul_atBot hA
    filter_upwards [eventually_ge_atTop 0] with x hx
    linarith [Real.quadratic_le_exp_of_nonneg hx, sq_nonneg (x - 1)]
  have hlim := (Real.tendsto_exp_atBot.comp hphase).mul
    ((tendsto_atTop_add_const_right _ (-c) hx).inv_tendsto_atTop.add_const
      (∑ k ∈ range n, M / ‖cexp α‖ ^ (k + 1)))
  rw [zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hx.eventually_gt_atTop c, eventually_ge_atTop 1] with x hxc hx1
  have hS : ‖∑ k ∈ range n, ratioCoeff k (cexp x) / cexp α ^ (k + 1)‖ ≤
      ∑ k ∈ range n, M / ‖cexp α‖ ^ (k + 1) := by
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [norm_div, norm_pow]
    gcongr
    refine (hM k (mem_range.1 hk).le _ ?_).1
    rw [← ofReal_exp, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact (by linarith [Real.add_one_le_exp x] : 1 ≤ Real.exp x - 1).trans (le_abs_self _)
  have h := norm_remainder_le (l := l) (le_max_right _ _) (le_max_left _ _) (by simpa using hα)
    (hxc.trans_eq (hre x).symm) hS
  rwa [re_exp_mul_ofReal_phase, hre] at h

/-- On the right half-plane, as the ratio tends to `0`, the remainder tends to the normalized
complete `Γ(a)`. -/
private theorem tendsto_remainder_atBot (l : ℝ) (n : ℕ) (hα : |α.im| < π / 2) :
    Tendsto (fun x : ℝ => remainder l n α x) atBot
      (𝓝 (cexp (-(cexp α * (α + (Real.log l - l)))) * Gamma (cexp α))) := by
  have hA := re_exp_pos_of_abs_im_lt hα
  have hexp : Tendsto (fun x : ℝ => cexp x) atBot (𝓝 0) := by
    rw [tendsto_exp_nhds_zero_iff]
    simpa only [ofReal_re] using! (tendsto_id : Tendsto id atBot (atBot : Filter ℝ))
  have h₁ : Tendsto (fun x : ℝ => cexp (cexp α * (α + x))) atBot (𝓝 0) := by
    rw [tendsto_exp_nhds_zero_iff]
    simp only [mul_add, add_re, re_mul_ofReal]
    exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hA)
  have h₂ : Tendsto (fun x : ℝ => cexp (cexp α * (x - cexp x - (Real.log l - l)))) atBot
      (𝓝 0) := by
    rw [tendsto_exp_nhds_zero_iff]
    simp only [re_exp_mul_ofReal_phase]
    exact (tendsto_atBot_add_const_right _ _ (tendsto_atBot_mono
      (fun x => sub_le_self x (Real.exp_pos x).le) tendsto_id)).const_mul_atBot hA
  have hγ : Tendsto (fun x : ℝ => tricomiIncompleteGamma (cexp α) (cexp (α + x))) atBot
      (𝓝 (tricomiIncompleteGamma (cexp α) (cexp α * 0))) := by
    simp only [exp_add]
    exact ((differentiable_tricomiIncompleteGamma _).continuous.tendsto _).comp
      (hexp.const_mul _)
  have hS : Tendsto (fun x : ℝ => ∑ k ∈ range n, ratioCoeff k (cexp x) / cexp α ^ (k + 1)) atBot
      (𝓝 (∑ k ∈ range n, ratioCoeff k 0 / cexp α ^ (k + 1))) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.div_const ?_ _
    have hq : ContinuousAt (ratioCoeff (𝕜 := ℂ) k) 0 := by
      unfold ratioCoeff
      exact ((Polynomial.continuous_aeval _).continuousAt.const_mul _).div (by fun_prop) (by simp)
    exact hq.tendsto.comp hexp
  have hlim := (((tendsto_const_nhds (x := Gamma (cexp α))).sub
    ((h₁.const_mul (Gamma (cexp α))).mul hγ)).const_mul
      (cexp (-(cexp α * (α + (Real.log l - l)))))).sub (h₂.mul hS)
  simp only [mul_zero, zero_mul, sub_zero] at hlim
  refine hlim.congr fun x => ?_
  rw [remainder, upperIncompleteGammaLog_eq_Gamma_sub (ne_neg_natCast_of_re_pos hA)]

/-- For `λ > 1` and `Re a > 0`, the remainder is at most `|a|/Re a` times the first neglected
term. -/
private theorem norm_remainder_log_le (hl : 1 < l) (n : ℕ) (hα : |α.im| < π / 2) :
    ‖remainder l n α (Real.log l)‖ ≤ |ratioCoeff n l| / ‖cexp α‖ ^ n / (cexp α).re := by
  have hA := re_exp_pos_of_abs_im_lt hα
  have hL : 0 < Real.log l := Real.log_pos hl
  have he : Real.exp (Real.log l) = l := Real.exp_log (by linarith)
  have hlim := ((tendsto_remainder_atTop l n hα).sub_const (remainder l n α (Real.log l))).norm
  rw [zero_sub, norm_neg] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop (Real.log l)] with t ht
  refine (norm_remainder_ofReal_sub_le (ε := 1) (M := |ratioCoeff n l|) ht hA.ne'
    (fun x hx => (hL.trans_le hx.1).ne') (fun x hx => ?_) fun x hx => ?_).trans ?_
  · rw [one_mul, abs_of_nonneg]
    linarith [Real.add_one_le_exp x, hx.1]
  · refine abs_ratioCoeff_le_of_one_lt_of_le n hl ?_
    rw [← he]
    exact Real.exp_le_exp.2 hx.1
  · rw [he, sub_self, mul_zero, Real.exp_zero, div_eq_mul_one_div (_ / _) (cexp α).re]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

/-- For `0 < λ < 1` and `Re a > 0`, the remainder differs from the normalized `Γ(a)` by at most
`|a|/Re a` times the first neglected term. -/
private theorem norm_remainder_log_sub_le (hl0 : 0 < l) (hl : l < 1) (n : ℕ)
    (hα : |α.im| < π / 2) :
    ‖remainder l n α (Real.log l) - cexp (-(cexp α * (α + (Real.log l - l)))) * Gamma (cexp α)‖ ≤
      |ratioCoeff n l| / ‖cexp α‖ ^ n / (cexp α).re := by
  have hA := re_exp_pos_of_abs_im_lt hα
  have hL : Real.log l < 0 := Real.log_neg hl0 hl
  have he : Real.exp (Real.log l) = l := Real.exp_log hl0
  refine le_of_tendsto ((tendsto_remainder_atBot l n hα).const_sub _).norm ?_
  filter_upwards [eventually_le_atBot (Real.log l)] with t ht
  refine (norm_remainder_ofReal_sub_le (ε := -1) (M := |ratioCoeff n l|) ht hA.ne'
    (fun x hx => (hx.2.trans_lt hL).ne) (fun x hx => ?_) fun x hx => ?_).trans ?_
  · rw [neg_one_mul, abs_of_nonpos]
    linarith [Real.exp_le_one_iff.2 (hx.2.trans hL.le)]
  · refine abs_ratioCoeff_le_of_le_of_lt_one n (Real.exp_pos x).le ?_ hl
    rw [← he]
    exact Real.exp_le_exp.2 hx.2
  · rw [he, sub_self, mul_zero, Real.exp_zero]
    calc _ = |ratioCoeff n l| / ‖cexp α‖ ^ n / (cexp α).re *
          (1 - Real.exp ((cexp α).re * (t - Real.exp t - (Real.log l - l)))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ (Real.exp_pos _).le)

/-! ### Complex parameters: the sector `|ph a| ≤ 3π/2 − δ` -/

/-- The phase on a vertical segment, for `ph a = σψ` and `v = x − iσy` with `σ = ±1`. -/
private theorem re_exp_mul_phase {σ ψ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hα : α.im = σ * ψ)
    (l x y : ℝ) :
    (cexp α * (x + y * (-σ * I) - cexp (x + y * (-σ * I)) - (Real.log l - l))).re =
      ‖cexp α‖ * (Real.cos ψ * (x - Real.exp x * Real.cos y - (Real.log l - l)) +
        Real.sin ψ * (y - Real.exp x * Real.sin y)) := by
  rcases hσ with rfl | rfl <;>
    simp [mul_re, exp_re, exp_im, norm_exp, hα] <;> ring

private theorem re_exp_add_vertical {σ ψ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hα : α.im = σ * ψ)
    (x y : ℝ) :
    (cexp (α + (x + y * (-σ * I)))).re = ‖cexp α‖ * (Real.exp x * Real.cos (ψ - y)) := by
  have him : (α + (x + y * (-σ * I))).im = σ * (ψ - y) := by
    simp [hα]
    ring
  have hcos : Real.cos (σ * (ψ - y)) = Real.cos (ψ - y) := by
    rcases hσ with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, Real.cos_neg]
  have hre : (α + (x + y * (-σ * I))).re = α.re + x := by simp
  rw [exp_re, him, hcos, hre, norm_exp, Real.exp_add, mul_assoc]

private theorem re_exp_eq {σ ψ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hα : α.im = σ * ψ) :
    (cexp α).re = ‖cexp α‖ * Real.cos ψ := by
  simpa using re_exp_add_vertical hσ hα 0 0

private theorem abs_im_add_vertical_lt {σ ψ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hα : α.im = σ * ψ)
    {x y : ℝ} (h : |ψ - y| < π / 2) : |(α + (x + y * (-σ * I))).im| < π / 2 := by
  have him : (α + (x + y * (-σ * I))).im = σ * (ψ - y) := by
    simp [hα]
    ring
  rw [him, abs_mul, (abs_eq zero_le_one).2 hσ, one_mul]
  exact h

private theorem norm_sum_ratioCoeff_le {v : ℂ} {M : ℝ} (hα : 1 ≤ ‖cexp α‖)
    (hM : ∀ k ≤ n, ‖ratioCoeff k (cexp v)‖ ≤ M) :
    ‖∑ k ∈ range n, ratioCoeff k (cexp v) / cexp α ^ (k + 1)‖ ≤ n * M := by
  have h : ‖∑ k ∈ range n, ratioCoeff k (cexp v) / cexp α ^ (k + 1)‖ ≤ ∑ _k ∈ range n, M := by
    refine norm_sum_le_of_le _ fun k hk => ?_
    rw [norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hα)).trans (hM k (mem_range.1 hk).le)
  simpa using h

/-- For `π/2 < ψ ≤ 3π/2` there is a vertical segment from the saddle `v = 0` along which the phase
`Re (e^{iψ} (1 + v − e^v))` stays nonpositive, and which ends in the half-plane where `Γ` is
elementary. -/
private theorem exists_descent {ψ : ℝ} (hψ : ψ ≤ 3 * π / 2) (hψ' : π / 2 < ψ)
    (hcos : Real.cos ψ < 0) :
    ∃ y₁ ∈ Set.Icc 0 π, Real.cos (ψ - y₁) = -Real.cos ψ ∧ |ψ - y₁| < π / 2 ∧
      ∀ y ∈ Set.Icc 0 y₁,
        Real.cos ψ * (1 - Real.cos y) + Real.sin ψ * (y - Real.sin y) ≤ 0 := by
  have hπ := Real.pi_pos
  have key {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : x * Real.cos x ≤ Real.sin x := by
    rcases h1.eq_or_lt with rfl | h1
    · simp
    · rcases h0.eq_or_lt with rfl | h0
      · simp
      · have h := Real.cos_le_sinc (by rwa [abs_of_pos h0])
        rwa [Real.sinc_of_ne_zero h0.ne', le_div_iff₀' h0] at h
  rcases le_total ψ π with h | h
  · refine ⟨2 * ψ - π, ⟨by linarith, by linarith⟩, ?_, ?_, fun y hy => ?_⟩
    · rw [show ψ - (2 * ψ - π) = π - ψ by ring, Real.cos_pi_sub]
    · rw [abs_lt]
      constructor <;> linarith
    · have hs : 0 ≤ Real.sin ψ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h
      have hc : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
      -- `y − sin y ≤ (y/2) (1 − cos y)` on `[0, π]`, and `cos ψ + (ψ − π/2) sin ψ ≤ 0`
      have h₁ : y - Real.sin y ≤ y / 2 * (1 - Real.cos y) := by
        have h := mul_le_mul_of_nonneg_left (key (x := y / 2) (by linarith [hy.1])
          (by linarith [hy.2])) (Real.cos_nonneg_of_mem_Icc
            ⟨by linarith [hy.1], by linarith [hy.2]⟩ : 0 ≤ Real.cos (y / 2))
        have h2 : y = 2 * (y / 2) := by ring
        have hc2 := Real.cos_two_mul (y / 2)
        have hs2 := Real.sin_two_mul (y / 2)
        rw [← h2] at hc2 hs2
        rw [hc2, hs2]
        linarith
      have h₂ : Real.cos ψ + (ψ - π / 2) * Real.sin ψ ≤ 0 := by
        have h' := key (x := ψ - π / 2) (by linarith) (by linarith)
        rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two] at h'
        linarith
      have h₃ : Real.sin ψ * (y - Real.sin y) ≤
          Real.sin ψ * ((ψ - π / 2) * (1 - Real.cos y)) := by
        gcongr
        refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hc)
        linarith [hy.2]
      nlinarith [mul_nonneg (neg_nonneg.2 h₂) hc]
  · refine ⟨π, ⟨hπ.le, le_rfl⟩, Real.cos_sub_pi ψ, ?_, fun y hy => ?_⟩
    · rw [abs_lt]
      constructor
      · linarith
      · refine lt_of_le_of_ne (by linarith) fun h' => hcos.ne ?_
        rw [show ψ = π / 2 + π by linarith, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    · have hs : Real.sin ψ ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_sub_pi]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg hcos.le (by linarith [Real.cos_le_one y]))
        (mul_nonpos_of_nonpos_of_nonneg hs (sub_nonneg.2 (Real.sin_le hy.1)))

/-! #### Vertical segments -/

private theorem exp_sub_one_le_norm_vertical (σ x y : ℝ) :
    Real.exp x - 1 ≤ ‖cexp (x + y * (-σ * I)) - 1‖ := by
  refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
  simp [norm_exp]

/-- The increment of the remainder along the vertical segment from `x` to `x − iσy₁`. -/
private theorem norm_remainder_vertical_sub_le {σ x y₁ M : ℝ} (hσ : σ = 1 ∨ σ = -1) (hx : 0 < x)
    (hy₁ : 0 ≤ y₁) (hM : ∀ s : ℂ, Real.exp x - 1 ≤ ‖s - 1‖ → ‖(s - 1) * ratioCoeff n s‖ ≤ M)
    {B B' : ℝ → ℝ} (hB : ∀ y, HasDerivAt B (B' y) y)
    (hle : ∀ y ∈ Set.Icc 0 y₁, M * Real.exp (cexp α * (x + y * (-σ * I) -
      cexp (x + y * (-σ * I)) - (Real.log l - l))).re / ‖cexp α‖ ^ n ≤ B' y) :
    ‖remainder l n α (x + y₁ * (-σ * I)) - remainder l n α x‖ ≤ B y₁ - B 0 := by
  have h := norm_remainder_sub_le (l := l) (n := n) (α := α) (p := x) (d := -σ * I) hy₁
    (fun y _ h => ?_) (fun y _ => hB y) fun y hy => ?_
  · simpa only [ofReal_zero, zero_mul, add_zero] using h
  · have := exp_sub_one_le_norm_vertical σ x y
    rw [h, sub_self, norm_zero] at this
    linarith [Real.add_one_le_exp x]
  · have hd : ‖(-σ * I : ℂ)‖ = 1 := by rcases hσ with rfl | rfl <;> simp
    rw [hd, mul_one, ← norm_mul]
    refine le_trans ?_ (hle y hy)
    gcongr
    exact hM _ (exp_sub_one_le_norm_vertical σ x y)

/-- The remainder at a point `x − iσy₁` where `Γ` is elementary. -/
private theorem norm_remainder_vertical_le {σ ψ x y₁ c τ κ M : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα : α.im = σ * ψ) (hr : 1 ≤ ‖cexp α‖) (hc : 0 ≤ c) (hac : (cexp α).re - 1 ≤ c)
    (hy₁ : |ψ - y₁| < π / 2) (hτ : 0 < τ)
    (hre : τ ≤ ‖cexp α‖ * (Real.exp x * Real.cos (ψ - y₁)) - c)
    (hM : ∀ k ≤ n, ∀ s : ℂ, Real.exp x - 1 ≤ ‖s - 1‖ → ‖ratioCoeff k s‖ ≤ M)
    (hphase : (cexp α * (x + y₁ * (-σ * I) - cexp (x + y₁ * (-σ * I)) -
      (Real.log l - l))).re ≤ -κ) :
    ‖remainder l n α (x + y₁ * (-σ * I))‖ ≤ Real.exp (-κ) * (τ⁻¹ + n * M) := by
  rw [← re_exp_add_vertical hσ hα] at hre
  have hpos := hτ.trans_le hre
  have hM0 : 0 ≤ M := (norm_nonneg _).trans
    (hM 0 n.zero_le _ (exp_sub_one_le_norm_vertical σ x y₁))
  refine (norm_remainder_le hc hac (abs_im_add_vertical_lt hσ hα hy₁) (sub_pos.1 hpos)
    (norm_sum_ratioCoeff_le hr fun k hk =>
      hM k hk _ (exp_sub_one_le_norm_vertical σ x y₁))).trans ?_
  gcongr

/-- The remainder at the end of a path: an exponentially small term is of the order of the first
neglected term. -/
private theorem exp_neg_mul_mul_add_le {κ r K K' : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hK : 0 ≤ K)
    (n : ℕ) : Real.exp (-(κ * r)) * K + K' / r ^ n ≤ ((n ! : ℝ) / κ ^ n * K + K') / r ^ n := by
  have h := TauCeti.exp_neg_le_factorial_div_pow (mul_pos hκ hr) n
  calc _ ≤ (n ! : ℝ) / (κ * r) ^ n * K + K' / r ^ n := by gcongr
    _ = _ := by rw [mul_pow]; field_simp

/-! #### The left half-plane -/

/-- The phase on a vertical segment close to the saddle is at most a negative multiple of `|a|`. -/
private theorem re_phase_vertical_le {σ ψ η κ x₀ y : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα : α.im = σ * ψ) (hη : 0 < η) (hcos : Real.cos ψ ≤ -η)
    (hκ : 2 * κ ≤ η * (l - Real.log l - 1)) (hκ0 : 0 < κ) (hx₀ : 0 < x₀)
    (hx₀κ : 2 * (Real.exp x₀ - 1) ≤ κ)
    (hdesc : Real.cos ψ * (1 - Real.cos y) + Real.sin ψ * (y - Real.sin y) ≤ 0) :
    (cexp α * (x₀ + y * (-σ * I) - cexp (x₀ + y * (-σ * I)) - (Real.log l - l))).re ≤
      -(κ * ‖cexp α‖) := by
  rw [re_exp_mul_phase hσ hα]
  have hl0 : 0 ≤ l - Real.log l - 1 := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hη h]
  have hx₀1 : 0 < Real.exp x₀ - 1 := by linarith [Real.add_one_le_exp x₀]
  have h₁ := mul_le_mul_of_nonneg_right hcos hl0
  have h₂ : Real.cos ψ * x₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx₀.le
  have h₃ : -(Real.cos ψ * Real.cos y + Real.sin ψ * Real.sin y) * (Real.exp x₀ - 1) ≤
      1 * (Real.exp x₀ - 1) := by
    rw [← Real.cos_sub]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (ψ - y)]) hx₀1.le
  have h := mul_le_mul_of_nonneg_left (by linarith :
    Real.cos ψ * (x₀ - Real.exp x₀ * Real.cos y - (Real.log l - l)) +
      Real.sin ψ * (y - Real.exp x₀ * Real.sin y) ≤ -κ) (norm_nonneg (cexp α))
  linarith

/-- In the left half-plane, the increment of the remainder along the real segment from `x₀ > 0`
to `log λ`. -/
private theorem norm_remainder_log_sub_ofReal_le {η x₀ M : ℝ} (hl : 0 < l) (hη : 0 < η)
    (hA : (cexp α).re ≤ -(‖cexp α‖ * η)) (hx₀ : 0 < x₀) (hx₀l : x₀ ≤ Real.log l) (hM0 : 0 ≤ M)
    (hM : ∀ s : ℂ, Real.exp x₀ - 1 ≤ ‖s - 1‖ → ‖ratioCoeff n s‖ ≤ M) :
    ‖remainder l n α (Real.log l) - remainder l n α x₀‖ ≤ M / η / ‖cexp α‖ ^ (n + 1) := by
  have hr0 : 0 < ‖cexp α‖ := norm_pos_iff.2 (exp_ne_zero α)
  have hAneg : (cexp α).re < 0 := hA.trans_lt (neg_neg_of_pos (mul_pos hr0 hη))
  refine (norm_remainder_ofReal_sub_le (ε := 1) (M := M) hx₀l hAneg.ne
    (fun x hx => (hx₀.trans_le hx.1).ne') (fun x hx => ?_) fun x hx => ?_).trans ?_
  · rw [one_mul, abs_of_nonneg]
    linarith [Real.add_one_le_exp x, hx.1]
  · have h := hM (Real.exp x) ?_
    · rwa [← ofReal_ratioCoeff, norm_real] at h
    · rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
      exact (sub_le_sub_right (Real.exp_le_exp.2 hx.1) 1).trans (le_abs_self _)
  · rw [Real.exp_log hl, sub_self, mul_zero, Real.exp_zero]
    calc _ = M / ‖cexp α‖ ^ n * ((1 - Real.exp ((cexp α).re *
            (x₀ - Real.exp x₀ - (Real.log l - l)))) / -(cexp α).re) := by
          rw [div_neg, ← neg_div, neg_sub]
          ring
      _ ≤ M / ‖cexp α‖ ^ n * (1 / (‖cexp α‖ * η)) := by
          gcongr
          · exact sub_le_self _ (Real.exp_pos _).le
          · linarith
      _ = _ := by rw [pow_succ]; field_simp

/-- **The sector `Re a < 0`.** The path runs along the real segment from `log λ` almost to the
saddle `v = 0`, and then vertically into the half-plane where `Γ` is elementary. -/
private theorem exists_norm_remainder_log_le_of_cos_neg (hl : 1 < l) (n : ℕ) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, ∀ (α : ℂ) (σ ψ : ℝ), (σ = 1 ∨ σ = -1) → α.im = σ * ψ → π / 2 < ψ →
      ψ ≤ 3 * π / 2 → Real.cos ψ ≤ -η → 1 ≤ ‖cexp α‖ →
        ‖remainder l n α (Real.log l)‖ ≤ C / ‖cexp α‖ ^ (n + 1) := by
  have hL : 0 < Real.log l := Real.log_pos hl
  obtain ⟨κ, hκ, hκη⟩ : ∃ κ > 0, 2 * κ ≤ η * (l - Real.log l - 1) := by
    have := Real.log_lt_sub_one_of_pos (by linarith : 0 < l) hl.ne'
    exact ⟨η * (l - Real.log l - 1) / 2, half_pos (mul_pos hη (by linarith)), by linarith⟩
  -- the corner `x₀` of the path
  obtain ⟨x₀, hx₀, hx₀L, hx₀κ⟩ : ∃ x₀ > 0, x₀ ≤ Real.log l ∧ 2 * (Real.exp x₀ - 1) ≤ κ := by
    refine ⟨min (Real.log l) (Real.log (1 + κ / 2)),
      lt_min hL (Real.log_pos (by linarith)), min_le_left _ _, ?_⟩
    have := (Real.exp_le_exp.2 (min_le_right (Real.log l) (Real.log (1 + κ / 2)))).trans_eq
      (Real.exp_log (by positivity))
    linarith
  obtain ⟨M, hM0, hM⟩ := exists_norm_ratioCoeff_le n
    (by linarith [Real.add_one_le_exp x₀] : 0 < Real.exp x₀ - 1)
  refine ⟨_, fun α σ ψ hσ hα hψ hψ' hcos hr => le_trans ?_ (exp_neg_mul_mul_add_le
    (K := M * π + (η⁻¹ + n * M)) (K' := M / η) hκ (by linarith) (by positivity) (n + 1))⟩
  obtain ⟨y₁, ⟨hy₁0, hy₁π⟩, hcos₁, habs, hdesc⟩ := exists_descent hψ' hψ (by linarith)
  have hphase (y : ℝ) (hy : y ∈ Set.Icc 0 y₁) :=
    re_phase_vertical_le (l := l) hσ hα hη hcos hκη hκ hx₀ hx₀κ (hdesc y hy)
  have hA : (cexp α).re ≤ -(‖cexp α‖ * η) := by
    rw [re_exp_eq hσ hα, ← mul_neg]
    gcongr
  -- the real segment, the vertical segment and the end of the path
  have h₁ := norm_remainder_log_sub_ofReal_le (by linarith) hη hA hx₀ hx₀L hM0
    fun s hs => (hM n le_rfl s hs).1
  have h₂ : ‖remainder l n α (x₀ + y₁ * (-σ * I)) - remainder l n α x₀‖ ≤
      Real.exp (-(κ * ‖cexp α‖)) * (M * π) := by
    refine (norm_remainder_vertical_sub_le hσ hx₀ hy₁0 (fun s hs => (hM n le_rfl s hs).2)
      (fun y => (hasDerivAt_id y).const_mul (M * Real.exp (-(κ * ‖cexp α‖)))) fun y hy => ?_).trans
        ?_
    · rw [mul_one]
      refine (div_le_self (by positivity) (one_le_pow₀ hr)).trans ?_
      gcongr
      exact hphase y hy
    · rw [id, id, mul_zero, sub_zero, mul_comm M, mul_assoc]
      gcongr
  have h₃ : ‖remainder l n α (x₀ + y₁ * (-σ * I))‖ ≤
      Real.exp (-(κ * ‖cexp α‖)) * (η⁻¹ + n * M) := by
    refine norm_remainder_vertical_le hσ hα hr le_rfl ?_ habs hη ?_
      (fun k hk s hs => (hM k hk s hs).1) (hphase y₁ ⟨hy₁0, le_rfl⟩)
    · linarith [mul_pos (zero_lt_one.trans_le hr) hη]
    · rw [hcos₁, sub_zero]
      calc η = 1 * (1 * η) := by ring
        _ ≤ ‖cexp α‖ * (Real.exp x₀ * -Real.cos ψ) := by
          gcongr
          · exact Real.one_le_exp hx₀.le
          · linarith
  linarith [norm_sub_norm_le (remainder l n α (Real.log l)) (remainder l n α x₀),
    norm_sub_norm_le (remainder l n α x₀) (remainder l n α (x₀ + y₁ * (-σ * I))),
    norm_sub_rev (remainder l n α x₀) (remainder l n α (x₀ + y₁ * (-σ * I)))]

/-! #### Near the imaginary axis -/

/-- The phase, divided by `|a|`, on the vertical segment from `log λ`. -/
private def verticalPhase (l ψ y : ℝ) : ℝ :=
  Real.cos ψ * (Real.log l - l * Real.cos y - (Real.log l - l)) +
    Real.sin ψ * (y - l * Real.sin y)

private theorem hasDerivAt_verticalPhase (l ψ y : ℝ) : HasDerivAt (verticalPhase l ψ)
    (Real.cos ψ * (l * Real.sin y) + Real.sin ψ * (1 - l * Real.cos y)) y := by
  refine ((((((Real.hasDerivAt_cos y).const_mul l).const_sub (Real.log l)).sub_const
    _).const_mul _).add (((hasDerivAt_id y).sub ((Real.hasDerivAt_sin y).const_mul
      l)).const_mul _)).congr_deriv ?_
  ring

/-- For `ψ` close to `π/2`, the phase decreases on a short vertical segment at a fixed rate. -/
private theorem deriv_verticalPhase_le {ψ y₁ y : ℝ} (hl : 1 < l) (hy₁ : y₁ < π / 2)
    (hly₁ : l * Real.cos y₁ = (1 + l) / 2) (hcos : |Real.cos ψ| * l ≤ (l - 1) / 8)
    (hsin : 1 / 2 ≤ Real.sin ψ) (hy : y ∈ Set.Icc 0 y₁) :
    Real.cos ψ * (l * Real.sin y) + Real.sin ψ * (1 - l * Real.cos y) ≤ -((l - 1) / 8) := by
  have h1 : Real.cos ψ * (l * Real.sin y) ≤ (l - 1) / 8 := by
    refine (le_abs_self _).trans (le_trans ?_ hcos)
    rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < l)]
    gcongr
    exact mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one y)
  have h2 : l * Real.cos y₁ ≤ l * Real.cos y := by
    gcongr
    exact Real.cos_le_cos_of_nonneg_of_le_pi hy.1 (by linarith [Real.pi_pos]) hy.2
  nlinarith

/-- The value and the increment along that segment. -/
private theorem verticalPhase_le {ψ y₁ : ℝ} (hl : 1 < l) (hy₁0 : 0 ≤ y₁) (hy₁ : y₁ < π / 2)
    (hly₁ : l * Real.cos y₁ = (1 + l) / 2) (hcos : |Real.cos ψ| * l ≤ (l - 1) / 8)
    (hsin : 1 / 2 ≤ Real.sin ψ) : verticalPhase l ψ y₁ ≤ -((l - 1) / 8 * y₁) := by
  have h := (convex_Icc 0 y₁).image_sub_le_mul_sub_of_deriv_le
    (fun y _ => (hasDerivAt_verticalPhase l ψ y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_verticalPhase l ψ y).differentiableAt.differentiableWithinAt)
    (fun y hy => (hasDerivAt_verticalPhase l ψ y).deriv ▸
      deriv_verticalPhase_le hl hy₁ hly₁ hcos hsin (interior_subset hy))
    0 ⟨le_rfl, hy₁0⟩ y₁ ⟨hy₁0, le_rfl⟩ hy₁0
  have h0 : verticalPhase l ψ 0 = 0 := by simp [verticalPhase]
  linarith

/-- The increment of the remainder along the segment, for `ph a` close to `±π/2`. -/
private theorem norm_remainder_vertical_sub_log_le {σ ψ y₁ M : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hα : α.im = σ * ψ) (hl : 1 < l) (hy₁0 : 0 ≤ y₁) (hy₁ : y₁ < π / 2)
    (hly₁ : l * Real.cos y₁ = (1 + l) / 2) (hcos : |Real.cos ψ| * l ≤ (l - 1) / 8)
    (hsin : 1 / 2 ≤ Real.sin ψ) (hM0 : 0 ≤ M)
    (hM : ∀ s : ℂ, Real.exp (Real.log l) - 1 ≤ ‖s - 1‖ → ‖(s - 1) * ratioCoeff n s‖ ≤ M) :
    ‖remainder l n α (Real.log l + y₁ * (-σ * I)) - remainder l n α (Real.log l)‖ ≤
      M / ((l - 1) / 8) / ‖cexp α‖ ^ (n + 1) := by
  set r := ‖cexp α‖ with hr
  have hr0 : 0 < r := norm_pos_iff.2 (exp_ne_zero α)
  set ν : ℝ := (l - 1) / 8
  have hν : 0 < ν := div_pos (sub_pos.2 hl) (by norm_num)
  have h := norm_remainder_vertical_sub_le (l := l) (α := α) hσ (Real.log_pos hl) hy₁0 hM
    (fun y => ((((hasDerivAt_verticalPhase l ψ y).const_mul r).exp.const_mul
      (M / r ^ n / (r * ν))).neg)) fun y hy => ?_
  · have h0 : verticalPhase l ψ 0 = 0 := by simp [verticalPhase]
    simp only [Pi.neg_apply, h0, mul_zero, Real.exp_zero, mul_one] at h
    refine h.trans ?_
    have h' : 0 ≤ M / r ^ n / (r * ν) * Real.exp (r * verticalPhase l ψ y₁) := by positivity
    calc _ ≤ M / r ^ n / (r * ν) := by linarith
      _ = _ := by rw [pow_succ]; field_simp
  · rw [re_exp_mul_phase hσ hα, Real.exp_log (by linarith), ← verticalPhase, ← hr]
    calc _ = M / r ^ n / (r * ν) * (Real.exp (r * verticalPhase l ψ y) * (r * ν)) := by
          field_simp
      _ ≤ M / r ^ n / (r * ν) * (Real.exp (r * verticalPhase l ψ y) * (r *
            -(Real.cos ψ * (l * Real.sin y) + Real.sin ψ * (1 - l * Real.cos y)))) := by
          gcongr
          exact le_neg.1 (deriv_verticalPhase_le hl hy₁ hly₁ hcos hsin hy)
      _ = _ := by ring

/-- The segment ends in the half-plane where `Γ` is elementary. -/
private theorem cos_sub_estimate {ψ y₁ : ℝ} (hl : 1 < l) (hy₁0 : 0 < y₁) (hy₁ : y₁ < π / 2)
    (hψ : 0 ≤ ψ) (hψ' : ψ ≤ π) (hcos : |Real.cos ψ| ≤ Real.sin y₁ / 8)
    (hsin : 1 / 2 ≤ Real.sin ψ) :
    Real.sin y₁ / 4 + |Real.cos ψ| ≤ l * Real.cos (ψ - y₁) ∧ |ψ - y₁| < π / 2 := by
  have hs : 0 < Real.sin y₁ := Real.sin_pos_of_pos_of_lt_pi hy₁0 (by linarith)
  have h1 : -|Real.cos ψ| ≤ Real.cos ψ * Real.cos y₁ := by
    refine le_trans ?_ (neg_abs_le _)
    rw [abs_mul]
    exact neg_le_neg (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have h2 : Real.sin y₁ / 4 + |Real.cos ψ| ≤ Real.cos (ψ - y₁) := by
    rw [Real.cos_sub]
    nlinarith
  have h3 : 0 < Real.cos (ψ - y₁) := by linarith [abs_nonneg (Real.cos ψ)]
  refine ⟨h2.trans (le_mul_of_one_le_left h3.le hl.le),
    abs_lt.2 ⟨by linarith, not_le.1 fun h => h3.not_ge ?_⟩⟩
  exact Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)

/-- **The sector around `Re a = 0`.** A short vertical segment from `v = log λ`, along which the
phase decreases at a fixed rate, reaches the half-plane where `Γ` is elementary. -/
private theorem exists_norm_remainder_log_le_of_abs_cos_le (hl : 1 < l) (n : ℕ) :
    ∃ η > 0, ∃ C : ℝ, ∀ (α : ℂ) (σ ψ : ℝ), (σ = 1 ∨ σ = -1) → α.im = σ * ψ → 0 ≤ ψ →
      ψ ≤ π → |Real.cos ψ| ≤ η → 1 ≤ ‖cexp α‖ →
        ‖remainder l n α (Real.log l)‖ ≤ C / ‖cexp α‖ ^ (n + 1) := by
  have he : Real.exp (Real.log l) = l := Real.exp_log (by linarith)
  -- the length `y₁` of the segment
  obtain ⟨y₁, hy₁0, hy₁π, hy₁⟩ : ∃ y₁ > 0, y₁ < π / 2 ∧ l * Real.cos y₁ = (1 + l) / 2 := by
    have h1 : (1 + l) / (2 * l) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h0 : 0 < (1 + l) / (2 * l) := by positivity
    refine ⟨Real.arccos ((1 + l) / (2 * l)), Real.arccos_pos.2 h1,
      Real.arccos_lt_pi_div_two.2 h0, ?_⟩
    rw [Real.cos_arccos (by linarith) h1.le]
    field_simp
  have hs : 0 < Real.sin y₁ := Real.sin_pos_of_pos_of_lt_pi hy₁0 (by linarith)
  have hν : 0 < (l - 1) / 8 := by linarith
  obtain ⟨M, hM0, hM⟩ := exists_norm_ratioCoeff_le n (by linarith : 0 < Real.exp (Real.log l) - 1)
  refine ⟨min (1 / 2) (min ((l - 1) / 8 / l) (Real.sin y₁ / 8)), by positivity, _,
    fun α σ ψ hσ hα hψ hψ' hcos hr => le_trans ?_ (exp_neg_mul_mul_add_le
      (K := (Real.sin y₁ / 4)⁻¹ + n * M) (K' := M / ((l - 1) / 8)) (mul_pos hν hy₁0)
        (by linarith) (by positivity) (n + 1))⟩
  have hcos₁ : |Real.cos ψ| ≤ 1 / 2 := hcos.trans (min_le_left _ _)
  have hcos₂ : |Real.cos ψ| * l ≤ (l - 1) / 8 := by
    rw [← le_div_iff₀ (by linarith)]
    exact hcos.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsin : 1 / 2 ≤ Real.sin ψ := by
    have h0 := Real.sin_nonneg_of_nonneg_of_le_pi hψ hψ'
    have h1 := Real.sin_sq_add_cos_sq ψ
    have h2 : Real.cos ψ ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' (abs_le.1 hcos₁).1 (abs_le.1 hcos₁).2
    nlinarith
  obtain ⟨hend, habs⟩ := cos_sub_estimate hl hy₁0 hy₁π hψ hψ'
    (hcos.trans ((min_le_right _ _).trans (min_le_right _ _))) hsin
  have h₁ := norm_remainder_vertical_sub_log_le hσ hα hl hy₁0.le hy₁π hy₁ hcos₂ hsin hM0
    fun s hs => (hM n le_rfl s hs).2
  have hA : (cexp α).re ≤ ‖cexp α‖ * |Real.cos ψ| := by
    rw [re_exp_eq hσ hα]
    gcongr
    exact le_abs_self _
  have h₂ := norm_remainder_vertical_le (l := l) (n := n) (c := ‖cexp α‖ * |Real.cos ψ|)
    (κ := (l - 1) / 8 * y₁ * ‖cexp α‖) hσ hα hr (by positivity) (by linarith) habs
    (by positivity : 0 < Real.sin y₁ / 4) (by
      rw [he, ← mul_sub]
      exact (by linarith : Real.sin y₁ / 4 ≤ l * Real.cos (ψ - y₁) - |Real.cos ψ|).trans
        (le_mul_of_one_le_left (by linarith) hr))
    (fun k hk s hs => (hM k hk s hs).1) (by
      rw [re_exp_mul_phase hσ hα, he, ← verticalPhase]
      have := mul_le_mul_of_nonneg_left (verticalPhase_le hl hy₁0.le hy₁π hy₁ hcos₂ hsin)
        (norm_nonneg (cexp α))
      linarith)
  linarith [norm_sub_norm_le (remainder l n α (Real.log l))
      (remainder l n α (Real.log l + y₁ * (-σ * I))),
    norm_sub_rev (remainder l n α (Real.log l)) (remainder l n α (Real.log l + y₁ * (-σ * I)))]

/-- For `λ > 1`, the remainder is of the order of the first neglected term, uniformly in
`|ph a| ≤ 3π/2 − δ`. -/
private theorem exists_norm_remainder_log_le (hl : 1 < l) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ α : ℂ, |α.im| ≤ 3 * π / 2 - δ → 1 ≤ ‖cexp α‖ →
      ‖remainder l n α (Real.log l)‖ ≤ C / ‖cexp α‖ ^ (n + 1) := by
  have _hπ := Real.pi_pos
  obtain ⟨η₀, hη₀, C₂, hC₂⟩ := exists_norm_remainder_log_le_of_abs_cos_le hl n
  set θ := min δ (π / 2)
  have hθ : 0 < θ := by positivity
  have hθπ : θ ≤ π / 2 := min_le_right _ _
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  set η := min η₀ (Real.sin θ)
  have hη : 0 < η := lt_min hη₀ hsin
  obtain ⟨C₁, hC₁⟩ := exists_norm_remainder_log_le_of_cos_neg hl n hη
  refine ⟨max (|ratioCoeff n l| / η) (max C₁ C₂), fun α hα hr => ?_⟩
  have _hr0 : 0 < ‖cexp α‖ := by linarith
  have hαθ : |α.im| ≤ 3 * π / 2 - θ := hα.trans (by linarith [min_le_left δ (π / 2)])
  obtain ⟨σ, hσ, hσα⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ α.im = σ * |α.im| := by
    rcases abs_choice α.im with h | h
    · exact ⟨1, .inl rfl, by rw [h, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [h]; ring⟩
  have hle {C : ℝ} (hC : C ≤ max (|ratioCoeff n l| / η) (max C₁ C₂)) :
      C / ‖cexp α‖ ^ (n + 1) ≤
        max (|ratioCoeff n l| / η) (max C₁ C₂) / ‖cexp α‖ ^ (n + 1) := by gcongr
  rcases le_or_gt η (Real.cos |α.im|) with h₁ | h₁
  · -- the right half-plane
    have hlt : |α.im| < π / 2 := not_le.1 fun h => (hη.trans_le h₁).not_ge
      (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith))
    refine (norm_remainder_log_le hl n hlt).trans (le_trans ?_ (hle (le_max_left _ _)))
    rw [exp_re, ← norm_exp, ← Real.cos_abs]
    calc _ ≤ |ratioCoeff n l| / ‖cexp α‖ ^ n / (‖cexp α‖ * η) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp
  · rcases le_or_gt (Real.cos |α.im|) (-η) with h₂ | h₂
    · -- the left half-plane
      have hlt : π / 2 < |α.im| := not_le.1 fun h => (by linarith : Real.cos |α.im| < 0).not_ge
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg α.im], h⟩)
      exact (hC₁ α σ _ hσ hσα hlt (by linarith) h₂ hr).trans
        (hle ((le_max_left _ _).trans (le_max_right _ _)))
    · -- near the imaginary axis
      have hπ' : |α.im| ≤ π := by
        by_contra! h
        have h₃ : Real.sin θ ≤ Real.cos (|α.im| - π) := by
          rw [← Real.cos_pi_div_two_sub]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
        rw [Real.cos_sub_pi] at h₃
        linarith [min_le_right η₀ (Real.sin θ)]
      exact (hC₂ α σ _ hσ hσα (abs_nonneg _) hπ'
        ((abs_lt.2 ⟨h₂, h₁⟩).le.trans (min_le_left _ _)) hr).trans
          (hle ((le_max_right _ _).trans (le_max_right _ _)))

/-! ### The expansions -/

/-- **DLMF 8.11.7**: for fixed `λ > 1`, as `a → ∞` in `|ph a| ≤ 3π/2 − δ`,
`Γ(a, λa) ∼ (λa)^a e^{−λa} a^{−1} ∑ (−1)^k b_k(λ)/((λ − 1)^{2k+1} a^k)`. The function is the
continuation of `Γ(a, z)`, in the logarithmic coordinate `α` of `a = e^α`: the remainder after `n`
terms is `O(e^{−nα})` as `Re α → ∞` with `|Im α| ≤ 3π/2 − δ`. -/
theorem hasAsymptoticExpansion_upperIncompleteGammaLog_exp_add_log (hl : 1 < l) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {α | |α.im| ≤ 3 * π / 2 - δ})
      (fun k α => cexp (-(k * α)))
      (fun k => (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) / (l - 1) ^ (2 * k + 1))
      (fun α => cexp α * cexp (-(cexp α * (α + (Real.log l - l)))) *
        upperIncompleteGammaLog (cexp α) (α + Real.log l)) := by
  refine .of_isBigO fun n => ?_
  obtain ⟨C, hC⟩ := exists_norm_remainder_log_le hl n hδ
  refine .of_bound C ?_
  filter_upwards [mem_inf_of_left (tendsto_comap.eventually_ge_atTop 0),
    mem_inf_of_right (mem_principal_self _)] with α hα₀ hα
  have hr : 1 ≤ ‖cexp α‖ := by rw [norm_exp]; exact Real.one_le_exp hα₀
  have _hr0 : 0 < ‖cexp α‖ := by linarith
  have hpow (k : ℕ) : cexp (-(k * α)) = (cexp α ^ k)⁻¹ := by rw [exp_neg, exp_natCast_mul]
  have h := exp_mul_remainder_log (by linarith : 0 < l) n α
  simp only [ratioCoeff, div_eq_inv_mul (_ / _)] at h
  simp only [hpow, smul_eq_mul, ← h]
  rw [norm_mul, norm_inv, norm_pow]
  calc _ ≤ ‖cexp α‖ * (C / ‖cexp α‖ ^ (n + 1)) := by gcongr; exact hC α hα hr
    _ = _ := by rw [pow_succ]; field_simp

/-- The normalizing factor in principal powers. -/
private theorem exp_mul_exp_log_eq (hl : 0 < l) {a : ℂ} (ha : a ≠ 0) :
    cexp (log a) * cexp (-(cexp (log a) * (log a + (Real.log l - l)))) =
      a * ((l * a) ^ (-a) * cexp (l * a)) := by
  rw [exp_log ha, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hl.ne') ha),
    log_ofReal_mul hl ha, ← exp_add]
  ring_nf

private theorem upperIncompleteGammaLog_log_add_log (hl : 0 < l) {a : ℂ} (ha : a ∈ slitPlane) :
    upperIncompleteGammaLog a (log a + Real.log l) = upperIncompleteGamma a (l * a) := by
  have hla : (l * a : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff_arg, arg_ofReal_mul hl a]
    exact ⟨(mem_slitPlane_iff_arg.1 ha).1, mul_ne_zero (ofReal_ne_zero.2 hl.ne')
      (slitPlane_ne_zero ha)⟩
  rw [← upperIncompleteGammaLog_log hla, log_ofReal_mul hl (slitPlane_ne_zero ha), add_comm]

/-- **DLMF 8.11.7 on the principal sheet**: for fixed `λ > 1`,
`Γ(a, λa) ∼ (λa)^a e^{−λa} a^{−1} ∑ (−1)^k b_k(λ)/((λ − 1)^{2k+1} a^k)` as `a → ∞` in the slit
plane, with principal powers. The expansion is uniform up to the cut. -/
theorem hasAsymptoticExpansion_upperIncompleteGamma_ofReal_mul (hl : 1 < l) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane)
      (fun k a => (a ^ k)⁻¹)
      (fun k => (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) / (l - 1) ^ (2 * k + 1))
      (fun a => a * ((l * a) ^ (-a) * cexp (l * a)) * upperIncompleteGamma a (l * a)) := by
  have hlog : Tendsto log (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane)
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - π / 2}) := by
    refine tendsto_log_cobounded.inf (tendsto_principal_principal.2 fun z _ => ?_)
    rw [Set.mem_ofPred_eq, log_im]
    linarith [abs_arg_le_pi z]
  have hmem : ∀ᶠ z : ℂ in Bornology.cobounded ℂ ⊓ 𝓟 slitPlane, z ∈ slitPlane :=
    mem_inf_of_right (mem_principal_self _)
  refine (((hasAsymptoticExpansion_upperIncompleteGammaLog_exp_add_log hl
    (half_pos Real.pi_pos)).comp_tendsto hlog).congr_scale fun k => ?_).congr' ?_
  · filter_upwards [hmem] with a ha
    rw [exp_neg, exp_natCast_mul, exp_log (slitPlane_ne_zero ha)]
  · filter_upwards [hmem] with a ha
    rw [Function.comp_apply, exp_mul_exp_log_eq (by linarith) (slitPlane_ne_zero ha),
      exp_log (slitPlane_ne_zero ha), upperIncompleteGammaLog_log_add_log (by linarith) ha]

/-- **The remainder of DLMF 8.11.7 in the right half-plane**: for `λ > 1` and `Re a > 0`, the
remainder after `n` terms is at most `|a|/Re a` times the first neglected term. For real `a > 0`
it is at most the first neglected term. -/
theorem norm_mul_upperIncompleteGamma_ofReal_mul_sub_sum_le (hl : 1 < l) (n : ℕ) {a : ℂ}
    (ha : 0 < a.re) :
    ‖a * ((l * a) ^ (-a) * cexp (l * a)) * upperIncompleteGamma a (l * a) -
        ∑ k ∈ range n, (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) /
          (l - 1) ^ (2 * k + 1) / a ^ k‖ ≤
      ‖a‖ / a.re * (aeval l (incompleteGammaRatioPoly n) / (l - 1) ^ (2 * n + 1) / ‖a‖ ^ n) := by
  have hl0 : 0 < l := by linarith
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have h := exp_mul_remainder_log hl0 n (log a)
  rw [exp_mul_exp_log_eq hl0 ha0, exp_log ha0,
    upperIncompleteGammaLog_log_add_log hl0 (Or.inl ha)] at h
  simp only [ratioCoeff] at h
  have hr := norm_remainder_log_le hl n (α := log a) (by
    rw [log_im]; exact abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  rw [exp_log ha0, abs_ratioCoeff_eq n hl0.le, abs_of_pos (by linarith : 0 < l - 1)] at hr
  rw [← h, norm_mul]
  refine (mul_le_mul_of_nonneg_left hr (norm_nonneg a)).trans_eq ?_
  ring

/-- **The remainder of DLMF 8.11.6 in the right half-plane**: for `0 < λ < 1` and `Re a > 0`, the
remainder after `n` terms is at most `|a|/Re a` times the first neglected term. For real `a > 0`
it is at most the first neglected term. -/
theorem norm_mul_lowerIncompleteGamma_ofReal_mul_sub_sum_le (hl0 : 0 < l) (hl : l < 1) (n : ℕ)
    {a : ℂ} (ha : 0 < a.re) :
    ‖a * ((l * a) ^ (-a) * cexp (l * a)) * lowerIncompleteGamma a (l * a) -
        ∑ k ∈ range n, (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) /
          (1 - l) ^ (2 * k + 1) / a ^ k‖ ≤
      ‖a‖ / a.re * (aeval l (incompleteGammaRatioPoly n) / (1 - l) ^ (2 * n + 1) / ‖a‖ ^ n) := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hla : (l * a : ℂ) ∈ slitPlane := Or.inl (by rw [re_ofReal_mul]; positivity)
  have h := exp_mul_remainder_log hl0 n (log a)
  have hr := norm_remainder_log_sub_le hl0 hl n (α := log a) (by
    rw [log_im]; exact abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  rw [exp_log ha0, abs_ratioCoeff_eq n hl0.le, abs_sub_comm l, abs_of_pos (by linarith : 0 < 1 - l),
    norm_sub_rev] at hr
  have hsum : ∑ k ∈ range n, (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) /
      (1 - l) ^ (2 * k + 1) / a ^ k = -∑ k ∈ range n, ratioCoeff k (l : ℂ) / a ^ k := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [ratioCoeff, ← neg_div, ← div_neg, ← Odd.neg_pow ⟨k, rfl⟩, neg_sub]
  have hK := exp_mul_exp_log_eq hl0 ha0
  rw [hK, exp_log ha0, upperIncompleteGammaLog_log_add_log hl0 (Or.inl ha)] at h
  rw [exp_log ha0] at hK
  have hsplit := upperIncompleteGamma_add_lowerIncompleteGamma (ne_neg_natCast_of_re_pos ha) hla
  rw [show a * ((l * a) ^ (-a) * cexp (l * a)) * lowerIncompleteGamma a (l * a) -
        ∑ k ∈ range n, (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) /
          (1 - l) ^ (2 * k + 1) / a ^ k =
      a * (cexp (-(a * (log a + (Real.log l - l)))) * Gamma a -
        remainder l n (log a) (Real.log l)) by
    rw [hsum]
    linear_combination (a * ((l * a) ^ (-a) * cexp (l * a))) * hsplit - Gamma a * hK + h,
    norm_mul]
  refine (mul_le_mul_of_nonneg_left hr (norm_nonneg a)).trans_eq ?_
  ring

/-- **DLMF 8.11.6**: for fixed `0 < λ < 1`, as `a → ∞` in `|ph a| ≤ π/2 − δ`,
`γ(a, λa) ∼ (λa)^a e^{−λa} a^{−1} ∑ (−1)^k b_k(λ)/((1 − λ)^{2k+1} a^k)`. -/
theorem hasAsymptoticExpansion_lowerIncompleteGamma_ofReal_mul (hl0 : 0 < l) (hl : l < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 {a | |arg a| ≤ π / 2 - δ})
      (fun k a => (a ^ k)⁻¹)
      (fun k => (-1) ^ k * aeval (l : ℂ) (incompleteGammaRatioPoly k) / (1 - l) ^ (2 * k + 1))
      (fun a => a * ((l * a) ^ (-a) * cexp (l * a)) * lowerIncompleteGamma a (l * a)) := by
  refine .of_isBigO fun n => ?_
  refine .of_bound ((Real.sin δ)⁻¹ *
    (aeval l (incompleteGammaRatioPoly n) / (1 - l) ^ (2 * n + 1))) ?_
  filter_upwards [mem_inf_of_left (Bornology.eventually_ne_cobounded 0),
    mem_inf_of_right (mem_principal_self _)] with a ha0 (ha : |arg a| ≤ π / 2 - δ)
  have hδ' : δ ≤ π / 2 := by linarith [abs_nonneg (arg a)]
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hre : ‖a‖ * Real.sin δ ≤ a.re := by
    rw [← Real.cos_pi_div_two_sub, ← arg_mem_Icc_iff_norm_mul_cos_le_re ⟨by linarith, by linarith⟩]
    exact abs_le.1 ha
  have hn : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hb := aeval_incompleteGammaRatioPoly_nonneg n hl0.le
  have _h1l : 0 < 1 - l := by linarith
  have h := norm_mul_lowerIncompleteGamma_ofReal_mul_sub_sum_le hl0 hl n
    ((mul_pos hn hsin).trans_le hre)
  simp only [div_eq_inv_mul (_ / _) (a ^ _)] at h
  simp only [smul_eq_mul]
  refine h.trans ?_
  rw [norm_inv, norm_pow, mul_assoc, div_eq_mul_inv _ (‖a‖ ^ n)]
  gcongr
  rw [← one_div, div_le_div_iff₀ ((mul_pos hn hsin).trans_le hre) hsin]
  linarith

end Complex
