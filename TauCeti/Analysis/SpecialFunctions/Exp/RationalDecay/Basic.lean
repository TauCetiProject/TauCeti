/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.FieldTheory.RatFunc.NumDenom
import TauCeti.Topology.Algebra.Order.Polynomial

/-!
# Rational approximation of `e^{-x}` on the half-line

The error of best uniform approximation of `e^{-x}` on `[0, ∞)` by real rational functions of
type `(m, n)` is `E_{mn}(e^{-x})`, the infimum of the numbers `ε` for which some rational function
`r = p / q`, in lowest terms with `deg p ≤ m`, `deg q ≤ n` and `q` without zeros on `[0, ∞)`,
satisfies `|e^{-x} - r(x)| ≤ ε` for all `x ≥ 0`. No supremum over the unbounded interval is
taken. The zero function shows that `ε = 1` is admissible, and every admissible `ε` is
nonnegative, so the infimum is a genuine one. The condition on the zeros of `q` is automatic:
a rational function in lowest terms with a pole in `[0, ∞)` is unbounded near it, so it has no
finite error even with the junk value `p(x) / 0 = 0` at the pole.

Lowering the numerator degree to `n - 1` costs at most a factor two: a rational function of type
`(m, n)` with finite error on `[0, ∞)` has a limit `α` at `+∞` with `|α| ≤ ε`, and `r - α` has a
numerator of degree less than that of the denominator, with error at most `2ε`. Hence
`E_{nn} ≤ E_{n-1,n} ≤ 2 E_{nn}` [Braess, Ch. V, (5.21), p. 144], and more generally
`E_{n-1,n} ≤ 2 E_{mn}` for every `m`.

## Main definitions

* `TauCeti.expDecayError m n`: the error `E_{mn}(e^{-x})` of best rational approximation of type
  `(m, n)` of `e^{-x}` on `[0, ∞)`.

## Main results

* `TauCeti.expDecayError_le`: every admissible bound bounds the error from above; poles on
  `[0, ∞)` need not be excluded by hand.
* `TauCeti.expDecayError_le_of_eval_div`: the same for a quotient of polynomials that need not be
  in lowest terms.
* `TauCeti.le_expDecayError`: a common lower bound of the admissible bounds bounds the error.
* `TauCeti.expDecayError_nonneg`, `TauCeti.expDecayError_le_one`: `0 ≤ E_{mn} ≤ 1`.
* `TauCeti.expDecayError_anti`: `E_{mn}` decreases in `m` and in `n`.
* `TauCeti.expDecayError_zero_right`: `E_{m0} = 1/2`: polynomials do not help.
* `TauCeti.expDecayError_pred_le_two_mul`: `E_{n-1,n} ≤ 2 E_{mn}` for all `m` and `n`.
* `TauCeti.expDecayError_le_pred_and_le_two_mul`: `E_{nn} ≤ E_{n-1,n} ≤ 2 E_{nn}`.

## References

* D. Braess, *Nonlinear Approximation Theory*, Springer Series in Computational Mathematics 7,
  Springer, 1986, Ch. V, §5, (5.21), p. 144.
-/

public section

open Filter Polynomial
open scoped Topology

namespace TauCeti

/-- The error `E_{mn}(e^{-x})` of best uniform approximation of `e^{-x}` on `[0, ∞)` by real
rational functions of type `(m, n)` without poles there: the infimum of the bounds `ε ≥ 0` for
which some rational function `r`, whose normalized numerator and denominator have degrees at most
`m` and `n` and whose denominator has no zero on `[0, ∞)`, satisfies `|e^{-x} - r(x)| ≤ ε` for all
`x ≥ 0`. -/
noncomputable def expDecayError (m n : ℕ) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∃ r : RatFunc ℝ, r.num.natDegree ≤ m ∧ r.denom.natDegree ≤ n ∧
    (∀ x : ℝ, 0 ≤ x → r.denom.eval x ≠ 0) ∧
    ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε}

/-- The defining infimum of `expDecayError`. -/
theorem expDecayError_def (m n : ℕ) :
    expDecayError m n = sInf {ε : ℝ | 0 ≤ ε ∧ ∃ r : RatFunc ℝ, r.num.natDegree ≤ m ∧
      r.denom.natDegree ≤ n ∧ (∀ x : ℝ, 0 ≤ x → r.denom.eval x ≠ 0) ∧
      ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε} :=
  (rfl)

/-- If a rational function `r = p / q` approximates `e^{-x}` within `ε` on `[0, ∞)`, then
`|r(x)| ≤ 1 + ε` there (with the junk value `p(x) / 0 = 0` at zeros of `q`). -/
private theorem abs_div_le_one_add {r : RatFunc ℝ} {ε : ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) {x : ℝ}
    (hx : 0 ≤ x) : |r.num.eval x / r.denom.eval x| ≤ 1 + ε := by
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
  have h2 := abs_sub_abs_le_abs_sub (r.num.eval x / r.denom.eval x) (Real.exp (-x))
  rw [abs_sub_comm, abs_of_pos (Real.exp_pos _)] at h2
  linarith [hr x hx]

/-- If a rational function `r = p / q` in lowest terms approximates `e^{-x}` within `ε` on
`[0, ∞)`, where the quotient takes the junk value `0` at zeros of `q`, then `q` has no zero on
`[0, ∞)`: near a zero of `q` the function `r` is unbounded. -/
private theorem eval_denom_ne_zero_of_abs_exp_neg_sub_le {r : RatFunc ℝ} {ε : ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) {x : ℝ}
    (hx : 0 ≤ x) : r.denom.eval x ≠ 0 := by
  intro h0
  -- `p` does not vanish at a zero of `q`, since `p` and `q` are coprime.
  obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
  have hp : r.num.eval x ≠ 0 := fun hp ↦ by
    simpa [hp, h0] using congrArg (eval x) hab
  -- Off the zeros of `q`, `|p| ≤ (1 + ε) |q|` on `[0, ∞)`; let `y` tend to `x` from the right.
  have hbound : ∀ᶠ y in 𝓝[>] x, |r.num.eval y| ≤ (1 + ε) * |r.denom.eval y| := by
    filter_upwards [(eventually_eval_ne_zero_codiscrete r.denom_ne_zero).filter_mono
      ((nhdsGT_le_nhdsNE x).trans (nhdsNE_le_codiscrete x)), self_mem_nhdsWithin] with y hy hyx
    rw [← div_le_iff₀ (abs_pos.2 hy), ← abs_div]
    exact abs_div_le_one_add hr (hx.trans (le_of_lt hyx))
  have h := le_of_tendsto_of_tendsto
    ((r.num.continuous.tendsto x).abs.mono_left nhdsWithin_le_nhds)
    (((r.denom.continuous.tendsto x).abs.const_mul (1 + ε)).mono_left nhdsWithin_le_nhds) hbound
  rw [h0, abs_zero, mul_zero] at h
  exact hp (abs_nonpos_iff.1 h)

/-- If a rational function `r = p / q` in lowest terms approximates `e^{-x}` within `ε` on
`[0, ∞)`, then `deg p ≤ deg q`, and the limit `α = p_{deg q}` of `r` at `+∞` satisfies
`|α| ≤ ε`. -/
private theorem degree_num_le_and_abs_coeff_le {r : RatFunc ℝ} {ε : ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) :
    r.num.degree ≤ r.denom.degree ∧ |r.num.coeff r.denom.natDegree| ≤ ε := by
  have hq : r.denom.Monic := r.monic_denom
  -- `|r| ≤ 1 + ε` on `[0, ∞)`, so `deg p ≤ deg q`.
  have hdeg : r.num.degree ≤ r.denom.degree := by
    by_contra h
    obtain ⟨x, hx, hx0⟩ := ((abs_div_tendsto_atTop_atTop_of_degree_gt (not_le.1 h)
      hq.ne_zero).eventually_gt_atTop (1 + ε)).and (eventually_ge_atTop 0) |>.exists
    exact (abs_div_le_one_add hr hx0).not_gt hx
  have hlim : Tendsto (fun x ↦ r.num.eval x / r.denom.eval x) atTop
      (𝓝 (r.num.coeff r.denom.natDegree)) := by
    simpa only [hq.leadingCoeff, div_one] using
      div_tendsto_atTop_coeff_natDegree_div_leadingCoeff_of_degree_le hdeg
  refine ⟨hdeg, ?_⟩
  simpa only [zero_sub, abs_neg] using
    le_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.sub hlim).abs
      ((eventually_ge_atTop 0).mono hr)

/-- If a rational function `r` of type `(m, n)` approximates `e^{-x}` within `ε` on `[0, ∞)`,
then `E_{mn}(e^{-x}) ≤ ε`. The quotient `p(x) / q(x)` takes the junk value `0` at zeros of `q`,
but such an `r` has no pole on `[0, ∞)`. -/
theorem expDecayError_le {m n : ℕ} {ε : ℝ} {r : RatFunc ℝ} (hm : r.num.natDegree ≤ m)
    (hn : r.denom.natDegree ≤ n)
    (hr : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) :
    expDecayError m n ≤ ε :=
  csInf_le ⟨0, fun _ hε ↦ hε.1⟩ ⟨(abs_nonneg _).trans (hr 0 le_rfl), r, hm, hn,
    fun _ ↦ eval_denom_ne_zero_of_abs_exp_neg_sub_le hr, hr⟩

/-- If a quotient `p / q` of polynomials of degrees at most `m` and `n`, not necessarily in lowest
terms, approximates `e^{-x}` within `ε` on `[0, ∞)`, then `E_{mn}(e^{-x}) ≤ ε`. The quotient takes
the junk value `0` at zeros of `q`. -/
theorem expDecayError_le_of_eval_div {m n : ℕ} {ε : ℝ} {p q : ℝ[X]} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) (h : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - p.eval x / q.eval x| ≤ ε) :
    expDecayError m n ≤ ε := by
  rcases eq_or_ne p 0 with rfl | hp0
  · exact expDecayError_le (r := 0) (by simp) (by simp) (by simpa using h)
  rcases eq_or_ne q 0 with rfl | hq0
  · exact expDecayError_le (r := 0) (by simp) (by simp) (by simpa using h)
  set r : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  have hdvd : r.denom ∣ q := RatFunc.denom_div_dvd p q
  refine expDecayError_le ((natDegree_le_of_dvd (RatFunc.num_div_dvd p hq0) hp0).trans hp)
    ((natDegree_le_of_dvd hdvd hq0).trans hq) fun x hx ↦ ?_
  -- Off the zeros of `q` the two quotients agree, so `|e^{-y} d(y) - p₀(y)| ≤ ε |d(y)|` for the
  -- numerator `p₀` and the denominator `d` of `r`; let `y` tend to `x` from the right.
  have hbound : ∀ᶠ y in 𝓝[>] x,
      |Real.exp (-y) * r.denom.eval y - r.num.eval y| ≤ ε * |r.denom.eval y| := by
    filter_upwards [(eventually_eval_ne_zero_codiscrete hq0).filter_mono
      ((nhdsGT_le_nhdsNE x).trans (nhdsNE_le_codiscrete x)), self_mem_nhdsWithin] with y hy hyx
    have hd : r.denom.eval y ≠ 0 := fun h0 ↦ hy (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0)
    have hy' := h y (hx.trans (le_of_lt hyx))
    rw [← eval₂_id (p := p), ← eval₂_id (p := q), ← RingHom.eval_algebraMap_div_algebraMap _
      (by rwa [eval₂_id]), RatFunc.eval_id_eq_div] at hy'
    calc |Real.exp (-y) * r.denom.eval y - r.num.eval y|
        = |Real.exp (-y) - r.num.eval y / r.denom.eval y| * |r.denom.eval y| := by
          rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hd]
      _ ≤ ε * |r.denom.eval y| := by gcongr
  have hle : |Real.exp (-x) * r.denom.eval x - r.num.eval x| ≤ ε * |r.denom.eval x| :=
    le_of_tendsto_of_tendsto
      ((Continuous.tendsto (by fun_prop) x).mono_left nhdsWithin_le_nhds)
      ((Continuous.tendsto (by fun_prop) x).mono_left nhdsWithin_le_nhds) hbound
  -- A zero of `d` would be a common zero of `p₀` and `d`.
  have hd : r.denom.eval x ≠ 0 := fun h0 ↦ by
    obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
    have hnum : r.num.eval x = 0 := by simpa [h0] using hle
    simpa [hnum, h0] using congrArg (eval x) hab
  rwa [← mul_div_cancel_right₀ (Real.exp (-x)) hd, ← sub_div, abs_div, div_le_iff₀ (abs_pos.2 hd)]

/-- The zero function approximates `e^{-x}` within `1` on `[0, ∞)`. -/
private theorem abs_exp_neg_sub_zero_le_one {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (0 : RatFunc ℝ).num.eval x / (0 : RatFunc ℝ).denom.eval x| ≤ 1 := by
  rw [RatFunc.num_zero, eval_zero, zero_div, sub_zero, abs_of_pos (Real.exp_pos _),
    Real.exp_le_one_iff, neg_nonpos]
  exact hx

/-- The zero function approximates `e^{-x}` within `1` on `[0, ∞)`, so `E_{mn}(e^{-x}) ≤ 1`. -/
theorem expDecayError_le_one (m n : ℕ) : expDecayError m n ≤ 1 :=
  expDecayError_le (r := 0) (by simp) (by simp) fun _ ↦ abs_exp_neg_sub_zero_le_one

/-- A common lower bound `c` of all errors `ε` with which a rational function of type `(m, n)`
without poles on `[0, ∞)` approximates `e^{-x}` on `[0, ∞)` is a lower bound of
`E_{mn}(e^{-x})`. -/
theorem le_expDecayError {m n : ℕ} {c : ℝ}
    (h : ∀ (ε : ℝ) (r : RatFunc ℝ), r.num.natDegree ≤ m → r.denom.natDegree ≤ n →
      (∀ x : ℝ, 0 ≤ x → r.denom.eval x ≠ 0) →
      (∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) → c ≤ ε) :
    c ≤ expDecayError m n :=
  le_csInf ⟨1, zero_le_one, 0, by simp, by simp, by simp, fun _ ↦ abs_exp_neg_sub_zero_le_one⟩
    fun _ ⟨_, r, hm, hn, hpole, hr⟩ ↦ h _ r hm hn hpole hr

/-- The error `E_{mn}(e^{-x})` is nonnegative. -/
theorem expDecayError_nonneg (m n : ℕ) : 0 ≤ expDecayError m n :=
  le_expDecayError fun _ _ _ _ _ hr ↦ (abs_nonneg _).trans (hr 0 le_rfl)

/-- The error `E_{mn}(e^{-x})` decreases as the degrees `m` and `n` increase. -/
theorem expDecayError_anti {m m' n n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    expDecayError m' n' ≤ expDecayError m n :=
  le_expDecayError fun _ _ hrm hrn _ hr ↦ expDecayError_le (hrm.trans hm) (hrn.trans hn) hr

/-- If a rational function `r = p / q` in lowest terms approximates `e^{-x}` within `ε` on
`[0, ∞)`, then `r - α`, with `α` the limit of `r` at `+∞`, has a numerator of degree at most
`deg q - 1`, the same denominator `q`, and approximates `e^{-x}` within `2ε` on `[0, ∞)`. -/
private theorem exists_natDegree_num_le_pred_abs_exp_neg_sub_le {r : RatFunc ℝ} {ε : ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r.num.eval x / r.denom.eval x| ≤ ε) :
    ∃ r' : RatFunc ℝ, r'.num.natDegree ≤ r.denom.natDegree - 1 ∧ r'.denom = r.denom ∧
      ∀ x : ℝ, 0 ≤ x → |Real.exp (-x) - r'.num.eval x / r'.denom.eval x| ≤ 2 * ε := by
  have hq : r.denom.Monic := r.monic_denom
  obtain ⟨hdeg, hα⟩ := degree_num_le_and_abs_coeff_le hr
  set α := r.num.coeff r.denom.natDegree
  refine ⟨r - RatFunc.C α, ?_, RatFunc.denom_sub_C r α, fun x hx ↦ ?_⟩
  · -- The coefficient of `p - α q` in degree `deg q` vanishes, and those above it too.
    rw [RatFunc.num_sub_C, natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : r.denom.natDegree ≤ N := by omega
    rw [coeff_sub, coeff_C_mul]
    rcases hN'.eq_or_lt with rfl | hlt
    · rw [hq.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
      exact coeff_eq_zero_of_natDegree_lt ((natDegree_le_natDegree hdeg).trans_lt hlt)
  · rw [RatFunc.num_sub_C, RatFunc.denom_sub_C]
    by_cases hqx : r.denom.eval x = 0
    · -- At a zero of `q` both `r` and `r - α` take the junk value `0`.
      have h := hr x hx
      rw [hqx, div_zero, sub_zero] at h
      rw [hqx, div_zero, sub_zero]
      linarith [(abs_nonneg _).trans h]
    · rw [eval_sub, eval_mul, eval_C, sub_div, mul_div_cancel_right₀ _ hqx, ← sub_add]
      linarith [abs_add_le (Real.exp (-x) - r.num.eval x / r.denom.eval x) α, hr x hx]

/-- Polynomials do not help on the half-line: `E_{m0}(e^{-x}) = 1/2` for every `m`, the error
of the constant `1/2`. -/
@[simp]
theorem expDecayError_zero_right (m : ℕ) : expDecayError m 0 = 2⁻¹ := by
  refine le_antisymm (expDecayError_le (r := RatFunc.C 2⁻¹)
    (by rw [RatFunc.num_C, natDegree_C]; exact m.zero_le) (by rw [RatFunc.denom_C, natDegree_one])
    fun x hx ↦ ?_) (le_expDecayError fun ε r _ hn _ hr ↦ ?_)
  · have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hx)
    rw [RatFunc.num_C, RatFunc.denom_C, eval_C, eval_one, div_one, abs_le]
    constructor <;> linarith [Real.exp_pos (-x)]
  · have hq : r.denom = 1 :=
      eq_one_of_monic_natDegree_zero r.monic_denom (Nat.le_zero.1 hn)
    obtain ⟨-, hα⟩ := degree_num_le_and_abs_coeff_le hr
    have h0 := hr 0 le_rfl
    rw [hq, natDegree_one] at hα
    rw [hq, eval_one, div_one, neg_zero, Real.exp_zero, ← coeff_zero_eq_eval_zero] at h0
    linarith [abs_le.1 hα, abs_le.1 h0]

/-- Lowering the numerator degree to `n - 1` costs at most a factor two:
`E_{n-1,n}(e^{-x}) ≤ 2 E_{mn}(e^{-x})` for all `m` and `n`. -/
theorem expDecayError_pred_le_two_mul (m n : ℕ) :
    expDecayError (n - 1) n ≤ 2 * expDecayError m n := by
  rw [← div_le_iff₀' two_pos]
  refine le_expDecayError fun ε r _ hn _ hr ↦ ?_
  obtain ⟨r', hnum, hden, hr'⟩ := exists_natDegree_num_le_pred_abs_exp_neg_sub_le hr
  rw [div_le_iff₀' two_pos]
  exact expDecayError_le (hnum.trans (Nat.sub_le_sub_right hn 1)) (hden ▸ hn) hr'

/-- Lowering the numerator degree by one costs at most a factor two:
`E_{nn}(e^{-x}) ≤ E_{n-1,n}(e^{-x}) ≤ 2 E_{nn}(e^{-x})`. For `n = 0` both inequalities are
trivial, since `n - 1 = 0`. -/
theorem expDecayError_le_pred_and_le_two_mul (n : ℕ) :
    expDecayError n n ≤ expDecayError (n - 1) n ∧
      expDecayError (n - 1) n ≤ 2 * expDecayError n n :=
  ⟨expDecayError_anti (Nat.sub_le n 1) le_rfl, expDecayError_pred_le_two_mul n n⟩

end TauCeti
