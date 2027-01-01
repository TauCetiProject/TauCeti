/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Continuation
import Mathlib.Analysis.SpecificLimits.RCLike
import TauCeti.Analysis.Asymptotics.Expansion.LogCoordinate
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.RayIntegral

import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic

/-!
# The upper incomplete Gamma function for large argument

For fixed `a` and `u_k = (a − 1)(a − 2)⋯(a − k)`,
`Γ(a, z) ∼ z^{a−1} e^{−z} ∑ u_k z^{−k}` as `z → ∞` in `|ph z| ≤ 3π/2 − δ` (DLMF 8.11.2–8.11.3). The
sector is wider than the principal sheet, so the expansion is stated for the continuation
`Complex.upperIncompleteGammaLog` in the logarithmic coordinate `w` of `z = e^w`, as `Re w → ∞`
with `|Im w| ≤ 3π/2 − δ`. The coefficient `u_k` is `(descPochhammer ℂ k).eval (a - 1)`.

Write `G(a, w) = e^{(1−a)w + e^w} Γ(a, e^w)`, the normalized function that is expanded. The
recurrence in `a` gives the remainder after `n` terms exactly: it is `u_n e^{−nw} G(a − n, w)`. So
the expansion holds because `G(a − n, ·)` is bounded, and for real `a` and `x > 0` it encloses the
remainder because `0 < G(b, log x) ≤ 1` for `b ≤ 1`. For `a = n + 1` the coefficients vanish from
`u_{n+1}` on, and the expansion is a finite identity.

## Main results

* `Complex.exp_mul_upperIncompleteGammaLog_eq_sum_add`,
  `Complex.cpow_mul_exp_mul_upperIncompleteGamma_eq_sum_add`: the exact remainder after `n` terms,
  for every `a`, on the logarithmic plane and on `slitPlane`;
* `Complex.exp_mul_upperIncompleteGammaLog_natCast_add_one`: the finite expansion at `a = n + 1`;
* `Complex.hasAsymptoticExpansion_upperIncompleteGammaLog`: DLMF 8.11.2–8.11.3 in
  `|ph z| ≤ 3π/2 − δ`;
* `Complex.hasAsymptoticExpansion_upperIncompleteGamma`: the expansion of the principal function
  `Γ(a, z)` as `z → ∞` in the slit plane, up to the cut;
* `Real.tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop`: its leading term on the
  positive axis, `x^{1−a} e^x Γ(a, x) → 1` as `x → ∞` for real `a`;
* `Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add`: the recurrence DLMF 8.8.2 for
  `N(a, x) = x^{1−a} e^x Γ(a, x)`, namely `N(a, x) = 1 + ((a − 1)/x) N(a − 1, x)`;
* `Complex.exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_sub_sum_mem_uIcc`: for real `a`, `x > 0`
  and `n ≥ a − 1`, the remainder lies between `0` and the first neglected term `u_n / x^n`.

## References

* NIST Digital Library of Mathematical Functions, §8.11(i), <https://dlmf.nist.gov/8.11.i>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, §1.1,
  pp. 66–67 (the exact remainder by repeated integration by parts, and its bound for real `a`), and
  Ch. 4, §§2.1–2.4, pp. 109–111 (the sector `|ph z| ≤ 3π/2 − δ`).

The proofs are new; nothing is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>). It also proves DLMF 8.11.3, as
`upperIncompleteGamma_log_asymptotic` in
`DLMF/IncompleteGamma/Asymptotics/LargeArgumentRemainders.lean`, by a different route, from the
expansion of the generalized exponential integral.
-/

public section

noncomputable section

open Asymptotics Filter Finset Polynomial
open scoped Real Topology

namespace Complex

/-! ### The exact remainder -/

/-- **The remainder of the large-argument expansion of `Γ(a, z)`.** With
`u_k = (a − 1)(a − 2)⋯(a − k)`, for every `a`, `w` and `n`,
`e^{(1−a)w + e^w} Γ(a, e^w) = ∑_{k<n} u_k e^{−kw} + u_n e^{−nw} e^{(1−(a−n))w + e^w} Γ(a − n, e^w)`.
-/
theorem exp_mul_upperIncompleteGammaLog_eq_sum_add (a w : ℂ) (n : ℕ) :
    cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w =
      ∑ k ∈ range n, cexp (-(k * w)) * (descPochhammer ℂ k).eval (a - 1) +
        cexp (-(n * w)) * (descPochhammer ℂ n).eval (a - 1) *
          (cexp ((1 - (a - n)) * w + cexp w) * upperIncompleteGammaLog (a - n) w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- one step of the recurrence, at the parameter `a - (n + 1)`
    have h := upperIncompleteGammaLog_add_one (a - (n + 1)) w
    rw [sub_add_eq_sub_sub, sub_add_cancel, ← sub_add_eq_sub_sub] at h
    have h₁ : cexp ((1 - (a - n)) * w + cexp w) * cexp ((a - (n + 1)) * w - cexp w) = 1 := by
      rw [← exp_add, exp_eq_one_iff]
      exact ⟨0, by push_cast; ring⟩
    have h₂ : cexp (-(n * w)) * cexp ((1 - (a - n)) * w + cexp w) =
        cexp (-((n + 1) * w)) * cexp ((1 - (a - (n + 1))) * w + cexp w) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    rw [ih, sum_range_succ, descPochhammer_succ_eval, h]
    push_cast
    linear_combination (cexp (-(n * w)) * (descPochhammer ℂ n).eval (a - 1)) * h₁ +
      ((descPochhammer ℂ n).eval (a - 1) * (a - (n + 1)) *
        upperIncompleteGammaLog (a - (n + 1)) w) * h₂

/-- **The expansion terminates at `a = n + 1`**: with `u_k = n(n − 1)⋯(n − k + 1)`,
`e^{−nw + e^w} Γ(n + 1, e^w) = ∑_{k≤n} u_k e^{−kw}` for every `w` (DLMF 8.4.8). -/
theorem exp_mul_upperIncompleteGammaLog_natCast_add_one (n : ℕ) (w : ℂ) :
    cexp (-(n * w) + cexp w) * upperIncompleteGammaLog (n + 1) w =
      ∑ k ∈ range (n + 1), cexp (-(k * w)) * (descPochhammer ℂ k).eval (n : ℂ) := by
  have h := exp_mul_upperIncompleteGammaLog_eq_sum_add (n + 1) w (n + 1)
  rw [add_sub_cancel_right, descPochhammer_eval_natCast_of_lt n.lt_succ_self, mul_zero, zero_mul,
    add_zero] at h
  rw [← h]
  ring_nf

/-- **The remainder of the large-argument expansion of `Γ(a, z)`** (DLMF 8.11.2) on the principal
sheet. With the coefficients `u_k = (a − 1)(a − 2)⋯(a − k)` of DLMF 8.11.1, for every `a` and `n`
and for `z ∈ slitPlane`,
`z^{1−a} e^z Γ(a, z) = ∑_{k<n} u_k z^{−k} + u_n z^{−n} (z^{1−(a−n)} e^z Γ(a − n, z))`. -/
theorem cpow_mul_exp_mul_upperIncompleteGamma_eq_sum_add (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane)
    (n : ℕ) :
    z ^ (1 - a) * cexp z * upperIncompleteGamma a z =
      ∑ k ∈ range n, (z ^ k)⁻¹ * (descPochhammer ℂ k).eval (a - 1) +
        (z ^ n)⁻¹ * (descPochhammer ℂ n).eval (a - 1) *
          (z ^ (1 - (a - n)) * cexp z * upperIncompleteGamma (a - n) z) := by
  have hz0 := slitPlane_ne_zero hz
  have h := exp_mul_upperIncompleteGammaLog_eq_sum_add a (log z) n
  simp_rw [upperIncompleteGammaLog_log hz, exp_neg, exp_natCast_mul, exp_add, exp_log hz0,
    mul_comm _ (log z), ← cpow_def_of_ne_zero hz0] at h
  exact h

/-! ### The expansion in the sector `|ph z| ≤ 3π/2 − δ` -/

/-- For `Re a ≤ 1`, `e^{(1−a)w + e^w} Γ(a, e^w)` is bounded on every strip
`|Im w| ≤ 3π/2 − δ`. -/
private theorem exists_norm_exp_mul_upperIncompleteGammaLog_le {a : ℂ} (ha : a.re ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) : ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ →
      ‖cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w‖ ≤ C := by
  -- it suffices to treat small `δ`, written `2 η`
  obtain ⟨η, hη, hηδ, hηπ⟩ : ∃ η > 0, 2 * η ≤ δ ∧ η ≤ π / 4 :=
    ⟨min (δ / 2) (π / 4), lt_min (by linarith) (by positivity),
      by linarith [min_le_left (δ / 2) (π / 4)], min_le_right _ _⟩
  have := Real.pi_pos
  have hsin : 0 < Real.sin (η / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin' : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη (by linarith)
  refine ⟨Real.exp (π * |a.im|) * Real.sin (η / 2) ^ (a.re - 1) / Real.sin η, fun w hw => ?_⟩
  -- the ray `θ = -κ Im w` satisfies both `|θ| ≤ π - η` and `|Im w + θ| ≤ π / 2 - η`
  set Θ : ℝ := 3 * π / 2 - 2 * η with hΘ
  have hΘ0 : 0 < Θ := by linarith
  set κ : ℝ := (π - η) / Θ
  have hκΘ : κ * Θ = π - η := div_mul_cancel₀ _ hΘ0.ne'
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) hΘ0.le
  have hκ1 : κ ≤ 1 := (div_le_one hΘ0).2 (by linarith)
  have hwΘ : |w.im| ≤ Θ := by linarith
  have hθ : |-(κ * w.im)| ≤ π - η := by
    rw [abs_neg, abs_mul, abs_of_nonneg hκ0, ← hκΘ]
    exact mul_le_mul_of_nonneg_left hwΘ hκ0
  have hθw : |w.im + -(κ * w.im)| ≤ π / 2 - η := by
    rw [show w.im + -(κ * w.im) = (1 - κ) * w.im by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hκ1)]
    calc (1 - κ) * |w.im| ≤ (1 - κ) * Θ := mul_le_mul_of_nonneg_left hwΘ (sub_nonneg.2 hκ1)
      _ = π / 2 - η := by rw [sub_mul, hκΘ, hΘ]; ring
  have hcos₁ : Real.sin (η / 2) ≤ Real.cos (-(κ * w.im) / 2) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (-(κ * w.im) / 2), abs_div, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  have hcos₂ : Real.sin η ≤ Real.cos (w.im + -(κ * w.im)) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (w.im + -(κ * w.im))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hθw
  refine (norm_exp_mul_upperIncompleteGammaLog_le ha (θ := -(κ * w.im)) (by linarith)
    (by linarith)).trans ?_
  gcongr ?_ * ?_ / ?_
  exact Real.rpow_le_rpow_of_nonpos hsin hcos₁ (by linarith)

/-- For every `a`, `e^{(1−a)w + e^w} Γ(a, e^w)` stays bounded as `Re w → ∞` in the strip
`|Im w| ≤ 3π/2 − δ`. -/
private theorem isBigO_one_exp_mul_upperIncompleteGammaLog (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    (fun w => cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}] fun _ => (1 : ℂ) := by
  -- after `m` steps of the recurrence the parameter `a - m` has real part at most `1`
  obtain ⟨m, hm⟩ := exists_nat_ge (a.re - 1)
  obtain ⟨C, hC⟩ := exists_norm_exp_mul_upperIncompleteGammaLog_le (a := a - m)
    (by rw [sub_re, natCast_re]; linarith) hδ
  have hexp (k : ℕ) : (fun w : ℂ => cexp (-(k * w)))
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}] fun _ => (1 : ℂ) := by
    refine .of_bound 1 ?_
    filter_upwards [mem_inf_of_left (tendsto_comap.eventually_ge_atTop 0)] with w hw
    rw [norm_exp, neg_re, ← ofReal_natCast, re_ofReal_mul, norm_one, mul_one,
      Real.exp_le_one_iff]
    exact neg_nonpos.2 (by positivity)
  have hG : (fun w => cexp ((1 - (a - m)) * w + cexp w) * upperIncompleteGammaLog (a - m) w)
      =O[comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}] fun _ => (1 : ℂ) := by
    refine .of_bound C ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    simpa using hC w hw
  simp_rw [exp_mul_upperIncompleteGammaLog_eq_sum_add a _ m]
  have hterm (k : ℕ) := (hexp k).mul (isBigO_const_const ((descPochhammer ℂ k).eval (a - 1))
    (one_ne_zero (α := ℂ)) (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ}))
  simp only [mul_one] at hterm
  exact (IsBigO.fun_sum fun k _ => hterm k).add (by simpa only [mul_one] using (hterm m).mul hG)

/-- **DLMF 8.11.2–8.11.3**: with `u_k = (a − 1)(a − 2)⋯(a − k)`, as `z → ∞` in
`|ph z| ≤ 3π/2 − δ`, `z^{1−a} e^z Γ(a, z) ∼ ∑ u_k z^{−k}`. The function is the continuation of
`Γ(a, z)`, in the logarithmic coordinate `w` of `z = e^w`: the remainder after `n` terms is
`O(e^{−nw})` as `Re w → ∞` with `|Im w| ≤ 3π/2 − δ`. -/
theorem hasAsymptoticExpansion_upperIncompleteGammaLog (a : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticExpansion (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - δ})
      (fun k w => cexp (-(k * w))) (fun k => (descPochhammer ℂ k).eval (a - 1))
      (fun w => cexp ((1 - a) * w + cexp w) * upperIncompleteGammaLog a w) := by
  refine .of_isBigO fun n => ?_
  simp_rw [smul_eq_mul, exp_mul_upperIncompleteGammaLog_eq_sum_add a _ n, add_sub_cancel_left]
  simp_rw [mul_assoc (cexp _)]
  simpa only [mul_one] using (isBigO_refl (fun w : ℂ => cexp (-(n * w))) _).mul
    ((isBigO_one_exp_mul_upperIncompleteGammaLog (a - n) hδ).const_mul_left
      ((descPochhammer ℂ n).eval (a - 1)))

/-- **DLMF 8.11.2–8.11.3 on the principal sheet**: with `u_k = (a − 1)(a − 2)⋯(a − k)`,
`z^{1−a} e^z Γ(a, z) ∼ ∑ u_k z^{−k}` as `z → ∞` in the slit plane. The expansion is uniform up to
the cut. -/
theorem hasAsymptoticExpansion_upperIncompleteGamma (a : ℂ) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane)
      (fun k z => (z ^ k)⁻¹) (fun k => (descPochhammer ℂ k).eval (a - 1))
      (fun z => z ^ (1 - a) * cexp z * upperIncompleteGamma a z) := by
  refine ((hasAsymptoticExpansion_upperIncompleteGammaLog a (half_pos Real.pi_pos)).comp_log
    (T := slitPlane) fun z _ => ?_).congr' ?_
  · rw [Set.mem_ofPred_eq, log_im]
    linarith [abs_arg_le_pi z]
  · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
    have hz0 := slitPlane_ne_zero hz
    rw [upperIncompleteGammaLog_log hz, exp_add, exp_log hz0, cpow_def_of_ne_zero hz0,
      mul_comm (log z)]

/-! ### The limit and the remainder for real parameter and argument -/

/-- `x^{1−a} e^x Γ(a, x) → 1` as `x → ∞`, for every real `a`. This is the leading term of DLMF
8.11.2–8.11.3 on the positive axis. -/
theorem _root_.Real.tendsto_rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_atTop (a : ℝ) :
    Tendsto (fun x : ℝ => x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re) atTop
      (𝓝 1) := by
  have h := ((hasAsymptoticExpansion_upperIncompleteGamma a).congr_scale fun k =>
    .of_forall fun z => (inv_pow z k).symm).tendsto_coeff_zero_of_pow
      (tendsto_inv₀_cobounded.mono_left inf_le_left)
  have hx : Tendsto ((↑) : ℝ → ℂ) atTop (Bornology.cobounded ℂ ⊓ 𝓟 slitPlane) :=
    tendsto_inf.2 ⟨RCLike.tendsto_ofReal_atTop_cobounded ℂ, tendsto_principal.2 <|
      (eventually_gt_atTop 0).mono fun _ hx => ofReal_mem_slitPlane.2 hx⟩
  have h1 := (continuous_re.tendsto _).comp (h.comp hx)
  simp only [descPochhammer_zero, Polynomial.eval_one, one_re] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, Function.comp_apply, ← re_ofReal_mul]
  push_cast [ofReal_cpow hx.le]
  rfl

/-- The exact remainder for real `a` and `x > 0`. -/
private theorem exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_eq (a : ℝ) {x : ℝ} (hx : 0 < x)
    (n : ℕ) :
    Real.exp x * x ^ (1 - a) * (upperIncompleteGamma a x).re =
      ∑ k ∈ range n, (descPochhammer ℝ k).eval (a - 1) / x ^ k +
        (descPochhammer ℝ n).eval (a - 1) / x ^ n *
          (Real.exp x * x ^ (1 - (a - n)) * (upperIncompleteGamma (a - n : ℝ) x).re) := by
  have hexp (b : ℝ) : cexp ((1 - b) * Real.log x + cexp (Real.log x)) =
      ((Real.exp x * x ^ (1 - b) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos hx, ← ofReal_exp, Real.exp_log hx, ← Real.exp_add]
    push_cast
    ring_nf
  have hpow (k : ℕ) : cexp (-(k * Real.log x)) = ((x ^ k)⁻¹ : ℝ) := by
    rw [exp_neg, exp_natCast_mul, ← ofReal_exp, Real.exp_log hx, ofReal_inv, ofReal_pow]
  have hu (k : ℕ) : (descPochhammer ℂ k).eval ((a : ℂ) - 1) =
      ((descPochhammer ℝ k).eval (a - 1) : ℝ) := by
    simp [descPochhammer_eval_eq_prod_range]
  have hΓ (b : ℝ) : upperIncompleteGammaLog b (Real.log x) =
      ((upperIncompleteGamma b x).re : ℝ) := by
    rw [upperIncompleteGammaLog_ofReal, ← ofReal_exp, Real.exp_log hx]
    exact Complex.ext (by rw [ofReal_re])
      (by rw [upperIncompleteGamma_ofReal_im b hx.le, ofReal_im])
  have h := exp_mul_upperIncompleteGammaLog_eq_sum_add a (Real.log x) n
  rw [← ofReal_natCast n, ← ofReal_sub, ofReal_natCast] at h
  simp_rw [hexp, hpow, hu, hΓ] at h
  simp_rw [div_eq_inv_mul]
  exact_mod_cast h

/-- The recurrence DLMF 8.8.2 for the normalized function `N(a, x) = x^{1−a} e^x Γ(a, x)`:
`N(a, x) = 1 + ((a − 1)/x) N(a − 1, x)`, the exact remainder of the expansion after one term. So the
factor `ϑ` of DLMF 8.10.3 is `N(a − 1, x)`. -/
theorem _root_.Real.rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_eq_one_add (a : ℝ) {x : ℝ}
    (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * (upperIncompleteGamma a x).re =
      1 + (a - 1) / x *
        (x ^ (1 - (a - 1)) * Real.exp x * (upperIncompleteGamma (a - 1 : ℝ) x).re) := by
  simpa [mul_comm (Real.exp x)] using exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_eq a hx 1

/-- **The remainder is bounded by the first neglected term** (DLMF §8.11(i)): for real `a`,
`x > 0` and `n ≥ a − 1`, with `u_k = (a − 1)(a − 2)⋯(a − k)`, the remainder
`x^{1−a} eˣ Γ(a, x) − ∑_{k<n} u_k / x^k` lies between `0` and `u_n / x^n`. -/
theorem exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_sub_sum_mem_uIcc {a x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : a - 1 ≤ n) :
    Real.exp x * x ^ (1 - a) * (upperIncompleteGamma a x).re -
        ∑ k ∈ range n, (descPochhammer ℝ k).eval (a - 1) / x ^ k ∈
      Set.uIcc 0 ((descPochhammer ℝ n).eval (a - 1) / x ^ n) := by
  rw [exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_eq a hx n, add_sub_cancel_left]
  have hpos : 0 < Real.exp x * x ^ (1 - (a - n)) := by positivity
  set ρ : ℝ := Real.exp x * x ^ (1 - (a - n)) * (upperIncompleteGamma (a - n : ℝ) x).re
  have hρ0 : 0 ≤ ρ := mul_nonneg hpos.le (upperIncompleteGamma_ofReal_re_pos _ hx).le
  have hρ1 : ρ ≤ 1 := by
    simpa only [ρ, mul_comm (Real.exp x)] using
      rpow_mul_exp_mul_upperIncompleteGamma_ofReal_re_le_one (a := a - n) (by linarith) hx
  rw [Set.mem_uIcc]
  rcases le_total 0 ((descPochhammer ℝ n).eval (a - 1) / x ^ n) with h | h
  · exact Or.inl ⟨mul_nonneg h hρ0, mul_le_of_le_one_right h hρ1⟩
  · exact Or.inr ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg h hρ0⟩

-- At `a = 2` the enclosure with `n = 1` is attained: the remainder is the neglected term `1 / x`.
example {x : ℝ} (hx : 0 < x) :
    Real.exp x * x ^ (1 - (2 : ℝ)) * (upperIncompleteGamma (2 : ℝ) x).re -
      ∑ k ∈ range 1, (descPochhammer ℝ k).eval ((2 : ℝ) - 1) / x ^ k = 1 / x := by
  rw [exp_mul_rpow_mul_upperIncompleteGamma_ofReal_re_eq 2 hx 2]
  norm_num [sum_range_succ, descPochhammer_succ_eval]

/-- For `Re a < 1`, `Γ(a, (z + t) e^{c}) → 0` as `t → ∞` on the sheets `c = ±πi/2`. -/
theorem tendsto_upperIncompleteGammaLog_log_add_ofReal {a : ℂ} (ha : a.re < 1) (z : ℂ)
    {c : ℂ} (hc : c = π * I / 2 ∨ c = -(π * I / 2)) :
    Tendsto (fun t : ℝ ↦ upperIncompleteGammaLog a (Complex.log (z + t) + c)) atTop (𝓝 0) := by
  have hre := tendsto_re_log_add_ofReal_atTop z
  have him := tendsto_im_log_add_ofReal_atTop z
  have hcre : c.re = 0 := by rcases hc with rfl | rfl <;> simp
  have hcim : |c.im| ≤ π / 2 := by
    rcases hc with rfl | rfl <;> simp [abs_of_pos Real.pi_div_two_pos]
  have hcexp (t : ℝ) (ht : z + t ≠ 0) :
      (cexp (Complex.log (z + t) + c)).re = (z * cexp c).re := by
    have hc' : (cexp c).re = 0 := by
      rcases hc with rfl | rfl <;> simp [Complex.exp_re]
    simp only [Complex.exp_add, Complex.exp_log ht, add_mul, add_re, re_ofReal_mul, hc',
      mul_zero, add_zero]
  have hw : Tendsto (fun t : ℝ ↦ Complex.log (z + t) + c) atTop
      (comap re atTop ⊓ 𝓟 {w | |w.im| ≤ 3 * π / 2 - π / 2}) := by
    refine tendsto_inf.2 ⟨tendsto_comap_iff.2 (by simpa [Function.comp_def, hcre] using hre),
      tendsto_principal.2 ?_⟩
    filter_upwards [him.eventually (Metric.ball_mem_nhds 0 (half_pos Real.pi_pos))] with t ht
    rw [dist_zero_right, Real.norm_eq_abs] at ht
    rw [add_im]
    linarith [abs_add_le (Complex.log (z + t)).im c.im]
  -- `e^{(1−a)w + e^w} Γ(a, e^w)` is bounded, and `e^{−(1−a)w − e^w}` tends to `0`
  have hbdd := ((hasAsymptoticExpansion_upperIncompleteGammaLog a (half_pos Real.pi_pos)).isBigO
    0).comp_tendsto hw
  have hexp : Tendsto (fun t : ℝ ↦ cexp (-((1 - a) * (Complex.log (z + t) + c) +
      cexp (Complex.log (z + t) + c)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp]
    refine Real.tendsto_exp_atBot.comp ?_
    have h₁ := hre.const_mul_atTop (sub_pos.2 ha)
    have h₂ : Tendsto (fun t : ℝ ↦ a.im * ((Complex.log (z + t)).im + c.im) + (z * cexp c).re)
        atTop (𝓝 (a.im * (0 + c.im) + (z * cexp c).re)) :=
      ((him.add_const c.im).const_mul a.im).add_const _
    refine (tendsto_neg_atTop_atBot.comp (h₁.atTop_add h₂)).congr' ?_
    filter_upwards [hre.eventually_gt_atTop 0] with t ht
    have hz : z + t ≠ 0 := fun h ↦ by simp [h] at ht
    simp only [Function.comp_apply, neg_re, add_re, hcexp t hz, mul_re (1 - a), sub_re,
      sub_im, one_re, one_im, add_im, hcre]
    ring
  simp only [Function.comp_def, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero,
    zero_mul, neg_zero, Complex.exp_zero] at hbdd
  refine ((hbdd.mul (Asymptotics.isBigO_refl _ _)).trans_tendsto
    (by simpa only [one_mul] using hexp)).congr fun t ↦ ?_
  rw [mul_right_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

end Complex
