/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.Complex.SingularityAnalysis.StandardScaleCoeff

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Asymptotics.TruncatedPowerSeries
import TauCeti.Analysis.Asymptotics.Sum.Telescoping
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.RingTheory.Binomial
import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# The coefficients of `(1 - z) ^ (-α)`: leading term and full expansion

The `n`-th Taylor coefficient of `(1 - z) ^ (-α)` at `0` is the generalized binomial coefficient
`Ring.choose (α + n - 1) n = α (α + 1) ⋯ (α + n - 1) / n!`
(`Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero`). These coefficients are the
comparison scale of singularity analysis: the transfer theorems compare a generating function
with `(1 - z) ^ (-α)` near its dominant singularity, and read off the asymptotics of its
coefficients from those of `(1 - z) ^ (-α)`.

This file proves, for every complex `α` and every `N`, the expansion of Flajolet–Sedgewick,
Theorem VI.1,
`Ring.choose (α + n - 1) n = n ^ (α - 1) / Γ(α) * ∑_{k < N} eₖ(α) / n ^ k + O(n ^ (Re α - 1 - N))`
as `n → ∞`, where `eₖ(α)` is `TauCeti.standardScaleCoeff α k`. In particular
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`. Here `(Γ α)⁻¹` is Lean's reciprocal of
`Complex.Gamma`, which vanishes at `α = 0, -1, -2, …`, where both sides are `0` for large `n`.

The leading term is Euler's limit formula in Pochhammer form
(`Complex.tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial`). For the expansion, the
normalized coefficients `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)` satisfy
`vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)`, and the last two factors are `1 + O(n⁻²)`. The generating
function `E(w) = ∑ eₖ(α) wᵏ` satisfies the matching functional equation
`E(w / (1 + w)) = (1 + w) ^ (-α) (1 + α w) E(w)` as a formal power series
(`TauCeti.subst_mk_standardScaleCoeff`), and `1 / (n + 1) = w / (1 + w)` at `w = 1 / n`. So the
truncation of `E` to degree `N` satisfies the recurrence of `vₙ` with an error `O(n^{-(N + 1)})`,
and a bootstrap on the difference
(`TauCeti.isBigO_inv_pow_of_tendsto_of_isBigO_succ_sub_sub`) shows that it is `O(n^{-N})`.

## Main results

* `TauCeti.tendsto_ringChoose_add_sub_one_div_cpow`:
  `Ring.choose (α + n - 1) n / n ^ (α - 1) → 1/Γ(α)`. For real exponents
  `TauCeti.tendsto_multichoose_div_rpow` is the same limit in `ℝ`.
* `TauCeti.isEquivalent_ringChoose_add_sub_one`:
  `Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`.
* `TauCeti.ringChoose_expansion`: the full expansion, to every order `N`, together with the
  leading term.
* `TauCeti.isBigO_ringChoose_add_sub_one_sub`:
  `Ring.choose (α + n - 1) n - n ^ (α - 1) / Γ(α) = O(n ^ (Re α - 2))`, the case `N = 1`.
* `TauCeti.isBigO_ringChoose_add_sub_one`: `Ring.choose (α + n - 1) n = O(n ^ (Re α - 1))`.
* `TauCeti.hasSum_multichoose_neg_mul_pow_of_norm_le_one`: for `Re α > 0`, the Taylor series of
  `(1 - z) ^ α` at `0` converges to it on the closed unit disc;
  `TauCeti.hasSum_multichoose_neg_mul_pow_of_abs_le_one` is the real form, on `[-1, 1]`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.1, p. 381.
* R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, 2nd ed.,
  Cambridge University Press, 2024, Lemma 3.10, p. 68.
-/

public section

open Asymptotics Complex Filter Finset
open scoped Nat Topology

namespace TauCeti

/-- The Taylor coefficients of `(1 - z) ^ (-α)`, normalized by `n ^ (α - 1)`, tend to
`1/Γ(α)`, for every complex `α`. -/
theorem tendsto_ringChoose_add_sub_one_div_cpow (α : ℂ) :
    Tendsto (fun n : ℕ ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1)) atTop
      (𝓝 (Gamma α)⁻¹) := by
  refine (tendsto_ascPochhammer_eval_div_natCast_cpow_mul_factorial α).congr fun n ↦ ?_
  rw [← Ring.multichoose_eq, Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
    inv_mul_eq_div, div_div, mul_comm]

/-- For real `a`, the coefficients `Ring.multichoose a n` of `(1 - x) ^ (-a)`, normalized by
`n ^ (a - 1)`, tend to `1/Γ(a)`. At `a = 0, -1, -2, …` the limit is `0`, by the convention
`Γ(a) = 0`. -/
theorem tendsto_multichoose_div_rpow (a : ℝ) :
    Tendsto (fun n : ℕ ↦ Ring.multichoose a n / (n : ℝ) ^ (a - 1)) atTop
      (𝓝 (Real.Gamma a)⁻¹) := by
  have h := (continuous_re.tendsto _).comp (tendsto_ringChoose_add_sub_one_div_cpow a)
  rw [Gamma_ofReal, ← ofReal_inv, ofReal_re] at h
  refine h.congr fun n ↦ ?_
  rw [Function.comp_apply, ← Ring.multichoose_eq, ← ofReal_multichoose, ← ofReal_one, ← ofReal_sub,
    ← ofReal_natCast, ← ofReal_cpow n.cast_nonneg, ← ofReal_div, ofReal_re]

/-- **Leading term of the coefficients of `(1 - z) ^ (-α)`**:
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)` for every complex `α`. At
`α = 0, -1, -2, …` both sides vanish for large `n`. -/
theorem isEquivalent_ringChoose_add_sub_one (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n) ~[atTop]
      fun n ↦ (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹ := by
  have hlim := tendsto_ringChoose_add_sub_one_div_cpow α
  by_cases hΓ : (Gamma α)⁻¹ = 0
  · -- At a pole of `Γ` the normalized coefficients are eventually `0`.
    refine (IsEquivalent.refl (u := fun n : ℕ ↦ (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹)).congr_left ?_
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, α = -k := by
      by_contra h
      push Not at h
      exact Gamma_ne_zero h (inv_eq_zero.1 hΓ)
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [hΓ, mul_zero, ← Ring.multichoose_eq,
      Ring.multichoose_eq_inv_factorial_mul_eval_ascPochhammer,
      ascPochhammer_eval_neg_natCast_of_lt hn, mul_zero]
  · refine isEquivalent_of_tendsto_one ?_
    have := hlim.div_const (Gamma α)⁻¹
    rw [div_self hΓ] at this
    refine this.congr' ?_
    exact Eventually.of_forall fun n ↦ by simp only [Pi.div_apply, div_div]

/-- The ratio of consecutive normalized coefficients of `(1 - z) ^ (-α)`:
`vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)` for `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)`
and `n ≠ 0`. -/
private theorem ringChoose_div_cpow_succ (α : ℂ) {n : ℕ} (hn : n ≠ 0) :
    Ring.choose (α + (n + 1 : ℕ) - 1) (n + 1) / ((n + 1 : ℕ) : ℂ) ^ (α - 1) =
      Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) *
        ((1 + (n : ℂ)⁻¹) ^ (-α) * (1 + α * (n : ℂ)⁻¹)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hrec := Ring.add_one_nsmul_multichoose_add_one α n
  rw [nsmul_eq_mul, Ring.multichoose_eq, Ring.multichoose_eq] at hrec
  -- Split `(n + 1) ^ (α - 1) = n ^ (α - 1) (1 + 1/n) ^ (α - 1)` over the positive reals.
  have hsplit : ((n + 1 : ℕ) : ℂ) ^ (α - 1) = (n : ℂ) ^ (α - 1) * (1 + (n : ℂ)⁻¹) ^ (α - 1) := by
    have h := ofReal_mul_cpow (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (1 + (n : ℂ)⁻¹) (α - 1)
    simp only [ofReal_natCast] at h
    push_cast
    rw [← h, mul_add, mul_one, mul_inv_cancel₀ hn']
  have hpos : (1 + (n : ℂ)⁻¹) ≠ 0 := by
    have h : ((1 + (n : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 1 + (n : ℝ)⁻¹).ne'
    simpa using h
  have hcpow : (n : ℂ) ^ (α - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hn')
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : Ring.choose (α + (n + 1 : ℕ) - 1) (n + 1) =
      Ring.choose (α + n - 1) n * (α + n) / (n + 1) := by
    rw [eq_div_iff hn1, ← hrec]; push_cast; ring
  rw [hc, hsplit, cpow_sub _ _ hpos, cpow_one, cpow_neg]
  field_simp
  ring

/-- The ratio `vₙ₊₁ / vₙ = (1 + w) ^ (-α) (1 + α w)` at `w = 1/n` is `1 + O(w²)`, by the binomial
series `(1 + w) ^ (-α) = 1 - α w + O(w²)`. -/
private theorem isBigO_one_add_cpow_neg_mul_sub_one (α : ℂ) :
    (fun z : ℂ ↦ (1 + z) ^ (-α) * (1 + α * z) - 1) =O[𝓝 0] fun z ↦ z ^ 2 := by
  have hE := isBigO_one_add_cpow_sub_sum (-α) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Ring.choose_zero_right,
    Ring.choose_one_right, pow_zero, pow_one, zero_add, one_mul] at hE
  have hb : (fun z : ℂ ↦ 1 + α * z) =O[𝓝 0] fun _ ↦ (1 : ℂ) :=
    ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0).isBigO_one ℂ
  refine (((hE.mul hb).congr_right fun z ↦ mul_one _).sub
    (isBigO_const_mul_self (α ^ 2) (fun z : ℂ ↦ z ^ 2) (𝓝 0))).congr_left fun z ↦ ?_
  ring

/-! ### The full expansion -/

/-- `(X / (1 + X)) ^ k = X ^ k (1 + X) ^ (-k)`, with `(1 + X) ^ (-1)` the binomial series. -/
private theorem pow_X_mul_binomialSeries_neg_one (k : ℕ) :
    (PowerSeries.X * PowerSeries.binomialSeries ℂ (-1 : ℂ)) ^ k =
      PowerSeries.X ^ k * PowerSeries.binomialSeries ℂ (-(k : ℂ)) := by
  rw [mul_pow, ← PowerSeries.binomialSeries_nsmul, nsmul_eq_mul, mul_neg_one]

/-- Modulo `X ^ M`, the substitution `f (X / (1 + X))` only sees the coefficients of `f` below `M`:
it is congruent to `∑_{k < M} fₖ X ^ k (1 + X) ^ (-k)`. -/
private theorem X_pow_dvd_subst_sub_sum (f : PowerSeries ℂ) (M : ℕ) :
    PowerSeries.X ^ M ∣ f.subst (PowerSeries.X * PowerSeries.binomialSeries ℂ (-1 : ℂ)) -
      ∑ k ∈ range M, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k *
        PowerSeries.binomialSeries ℂ (-(k : ℂ)) := by
  set T := PowerSeries.X * PowerSeries.binomialSeries ℂ (-1 : ℂ)
  have hT0 : PowerSeries.constantCoeff T = 0 := by simp [T]
  have hT : PowerSeries.HasSubst T := .of_constantCoeff_zero' hT0
  have hsum : PowerSeries.subst (R := ℂ) T (PowerSeries.trunc M f : PowerSeries ℂ) =
      ∑ k ∈ range M, PowerSeries.C (PowerSeries.coeff k f) * PowerSeries.X ^ k *
        PowerSeries.binomialSeries ℂ (-(k : ℂ)) := by
    rw [PowerSeries.subst_coe hT, PowerSeries.aeval_trunc]
    simp only [T, pow_X_mul_binomialSeries_neg_one, PowerSeries.smul_eq_C_mul, mul_assoc]
  have h := PowerSeries.X_pow_dvd_subst hT0 (PowerSeries.X_pow_dvd_sub_trunc M f)
  rwa [PowerSeries.subst_sub hT, hsum] at h

/-- Truncating every binomial series in the functional equation of `TauCeti.standardScaleCoeff`
gives a polynomial identity modulo `X ^ M`. -/
private theorem X_pow_dvd_recurrence_poly (α : ℂ) (M : ℕ) :
    Polynomial.X ^ M ∣
      PowerSeries.trunc M (PowerSeries.binomialSeries ℂ (-α)) *
          (1 + Polynomial.C α * Polynomial.X) *
          PowerSeries.trunc M (PowerSeries.mk (standardScaleCoeff α)) -
        ∑ k ∈ range M, Polynomial.C (standardScaleCoeff α k) * Polynomial.X ^ k *
          PowerSeries.trunc M (PowerSeries.binomialSeries ℂ (-(k : ℂ))) := by
  have hπ (f : PowerSeries ℂ) :
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries ℂ) ^ M})
        (PowerSeries.trunc M f) = Ideal.Quotient.mk _ f :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2
      (dvd_sub_comm.1 (PowerSeries.X_pow_dvd_sub_trunc M f)))
  -- Modulo `X ^ M`, the functional equation of `standardScaleCoeff` says that
  -- `(1 + X) ^ (-α) (1 + α X) E` agrees with `∑_{k < M} eₖ X ^ k (1 + X) ^ (-k)`.
  have hsub := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_subst_sub_sum
    (PowerSeries.mk (standardScaleCoeff α)) M))
  rw [subst_mk_standardScaleCoeff] at hsub
  simp only [map_sum, map_mul, map_pow, map_add, map_one, PowerSeries.coeff_mk] at hsub
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [← Polynomial.coeff_coe]
  refine PowerSeries.X_pow_dvd_iff.1 ?_ d hd
  -- Truncating each series changes nothing modulo `X ^ M`, so the polynomial vanishes there.
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_mul, map_pow, map_sub,
    map_add, map_one]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, hπ]
  exact sub_eq_zero.2 hsub

/-- The truncation `F(w) = ∑_{k < M} eₖ(α) wᵏ` of the generating function of
`TauCeti.standardScaleCoeff` satisfies its functional equation
`F(w / (1 + w)) = (1 + w) ^ (-α) (1 + α w) F(w)` up to `O(w ^ M)`; here `(w / (1 + w)) ^ k` is
written `wᵏ (1 + w) ^ (-k)`. -/
private theorem isBigO_standardScale_recurrence (α : ℂ) (M : ℕ) :
    (fun w : ℂ ↦ (1 + w) ^ (-α) * (1 + α * w) * ∑ k ∈ range M, standardScaleCoeff α k * w ^ k -
        ∑ k ∈ range M, standardScaleCoeff α k * w ^ k * (1 + w) ^ (-(k : ℂ)))
      =O[𝓝 0] fun w ↦ w ^ M := by
  set F : ℂ → ℂ := fun w ↦ ∑ k ∈ range M, standardScaleCoeff α k * w ^ k
  set t : ℂ → Polynomial ℂ := fun c ↦ PowerSeries.trunc M (PowerSeries.binomialSeries ℂ c)
  have ht (c : ℂ) : (fun w : ℂ ↦ (1 + w) ^ c - (t c).eval w) =O[𝓝 0] fun w ↦ w ^ M := by
    simpa [t, PowerSeries.eval_trunc] using isBigO_one_add_cpow_sub_sum c M
  have hbdd {f : ℂ → ℂ} (hf : Continuous f) : f =O[𝓝 0] fun _ ↦ (1 : ℂ) :=
    (hf.tendsto 0).isBigO_one ℂ
  -- The polynomial obtained by truncating every binomial series vanishes to order `M`.
  have hpoly : (fun w : ℂ ↦ (t (-α)).eval w * (1 + α * w) * F w -
      ∑ k ∈ range M, standardScaleCoeff α k * w ^ k * (t (-(k : ℂ))).eval w)
        =O[𝓝 0] fun w ↦ w ^ M := by
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_finsetSum,
      PowerSeries.eval_trunc, PowerSeries.coeff_mk, id_eq, F, t] using
      Polynomial.isBigO_eval_of_X_pow_dvd tendsto_id (X_pow_dvd_recurrence_poly α M)
  -- Replacing each binomial series by its truncation costs `O(w ^ M)`.
  have hF : Continuous fun w ↦ (1 + α * w) * F w := by fun_prop
  have h1 : (fun w : ℂ ↦ ((1 + w) ^ (-α) - (t (-α)).eval w) * ((1 + α * w) * F w))
      =O[𝓝 0] fun w ↦ w ^ M :=
    ((ht (-α)).mul (hbdd hF)).congr_right fun w ↦ mul_one _
  have h2 : (fun w : ℂ ↦ ∑ k ∈ range M, standardScaleCoeff α k * w ^ k *
      ((1 + w) ^ (-(k : ℂ)) - (t (-(k : ℂ))).eval w)) =O[𝓝 0] fun w ↦ w ^ M := by
    refine IsBigO.fun_sum fun k _ ↦ ?_
    have hk : Continuous fun w : ℂ ↦ standardScaleCoeff α k * w ^ k := by fun_prop
    exact ((hbdd hk).mul (ht _)).congr_right fun w ↦ one_mul _
  refine ((h1.sub h2).add hpoly).congr_left fun w ↦ ?_
  simp only [F, mul_sub, sum_sub_distrib]
  ring

/-- `(1/n)ᵏ (1 + 1/n) ^ (-k) = (1/(n + 1))ᵏ`. -/
private theorem inv_natCast_pow_mul_one_add_cpow_neg (n k : ℕ) (hn : n ≠ 0) :
    (n : ℂ)⁻¹ ^ k * (1 + (n : ℂ)⁻¹) ^ (-(k : ℂ)) = ((n + 1 : ℕ) : ℂ)⁻¹ ^ k := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [cpow_neg, cpow_natCast, ← inv_pow, ← mul_pow, ← mul_inv, mul_add, mul_one,
    mul_inv_cancel₀ hn']
  push_cast
  rw [add_comm]

/-- The normalized coefficients `vₙ = Ring.choose (α + n - 1) n / n ^ (α - 1)` differ from
`(Γ α)⁻¹ ∑_{k ≤ N} eₖ(α) / n ^ k` by `O(n^{-N})`. -/
private theorem isBigO_ringChoose_div_cpow_sub_sum (α : ℂ) (N : ℕ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) -
        (Gamma α)⁻¹ * ∑ k ∈ range (N + 1), standardScaleCoeff α k * (n : ℂ)⁻¹ ^ k)
      =O[atTop] fun n ↦ ((n : ℝ) ^ N)⁻¹ := by
  set F : ℂ → ℂ := fun w ↦ ∑ k ∈ range (N + 1), standardScaleCoeff α k * w ^ k with hF_def
  set r : ℕ → ℂ := fun n ↦ Ring.choose (α + n - 1) n / (n : ℂ) ^ (α - 1) -
    (Gamma α)⁻¹ * F (n : ℂ)⁻¹ with hr_def
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hF : Tendsto (fun n : ℕ ↦ F (n : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa [hF_def, sum_range_succ', Function.comp_def] using
      ((by fun_prop : Continuous F).tendsto 0).comp hinv
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using (tendsto_ringChoose_add_sub_one_div_cpow α).sub (hF.const_mul (Gamma α)⁻¹)
  -- `r (n + 1) = (1 + aₙ) r n + sₙ`, where `aₙ = O(n⁻²)` and `sₙ = O(n^{-(N + 1)})` is the
  -- defect of `F` in the recurrence `vₙ₊₁ = vₙ (1 + 1/n) ^ (-α) (1 + α/n)`.
  set s : ℕ → ℂ := fun n ↦ (Gamma α)⁻¹ * ((1 + (n : ℂ)⁻¹) ^ (-α) * (1 + α * (n : ℂ)⁻¹) *
    F (n : ℂ)⁻¹ - ∑ k ∈ range (N + 1),
      standardScaleCoeff α k * (n : ℂ)⁻¹ ^ k * (1 + (n : ℂ)⁻¹) ^ (-(k : ℂ))) with hs_def
  have hs : s =O[atTop] fun n ↦ ((n : ℝ) ^ (N + 1))⁻¹ :=
    ((isBigO_const_mul_self _ _ _).trans
      ((isBigO_standardScale_recurrence α (N + 1)).comp_tendsto hinv)).trans_le fun n ↦ by simp
  have hstep : (fun n ↦ r (n + 1) - r n - s n) =O[atTop] fun n ↦ ((n : ℝ) ^ 2)⁻¹ * ‖r n‖ := by
    refine (((isBigO_one_add_cpow_neg_mul_sub_one α).comp_tendsto hinv).mul
      (isBigO_refl r atTop)).norm_right.congr' ?_ (Eventually.of_forall fun n ↦ ?_)
    · filter_upwards [eventually_ne_atTop 0] with n hn
      have hF1 : F ((n + 1 : ℕ) : ℂ)⁻¹ = ∑ k ∈ range (N + 1),
          standardScaleCoeff α k * (n : ℂ)⁻¹ ^ k * (1 + (n : ℂ)⁻¹) ^ (-(k : ℂ)) := by
        simp only [hF_def, mul_assoc, inv_natCast_pow_mul_one_add_cpow_neg n _ hn]
      simp only [Function.comp_apply, hr_def, hs_def, ringChoose_div_cpow_succ α hn, hF1]
      ring
    · simp [norm_pow, norm_inv]
  exact isBigO_inv_pow_of_tendsto_of_isBigO_succ_sub_sub hr hstep hs

/-- **The coefficients of `(1 - z) ^ (-α)`** (Flajolet–Sedgewick, Theorem VI.1): for every complex
`α`, their full expansion in descending powers of `n`: for every `N`,
`Ring.choose (α + n - 1) n = n ^ (α - 1) / Γ(α) * ∑_{k < N} eₖ(α) / n ^ k + O(n ^ (Re α - 1 - N))`,
where `eₖ(α)` is `TauCeti.standardScaleCoeff α k`; together with the leading term
`Ring.choose (α + n - 1) n ∼ n ^ (α - 1) / Γ(α)`. At `α = 0, -1, -2, …` both sides vanish for large
`n`, since `(Γ α)⁻¹ = 0`. -/
theorem ringChoose_expansion (α : ℂ) :
    (∀ N : ℕ, (fun n : ℕ ↦ Ring.choose (α + n - 1) n -
        (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹ *
          ∑ k ∈ Finset.range N, standardScaleCoeff α k / (n : ℂ) ^ k)
      =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1 - N)) ∧
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n) ~[atTop]
      fun n ↦ (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹ := by
  refine ⟨fun N ↦ ?_, isEquivalent_ringChoose_add_sub_one α⟩
  have hpow : (fun n : ℕ ↦ (n : ℂ) ^ (α - 1)) =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [norm_natCast_cpow_of_pos hn, Real.norm_of_nonneg (by positivity), one_mul, sub_re,
      one_re]
  -- The term of degree `N` of `isBigO_ringChoose_div_cpow_sub_sum` is itself `O(n^{-N})`.
  have hlast : (fun n : ℕ ↦ (Gamma α)⁻¹ * (standardScaleCoeff α N * (n : ℂ)⁻¹ ^ N)) =O[atTop]
      fun n ↦ ((n : ℝ) ^ N)⁻¹ :=
    ((isBigO_const_mul_self _ _ _).trans (isBigO_const_mul_self _ _ _)).trans_le
      fun n ↦ by simp
  refine (hpow.mul ((isBigO_ringChoose_div_cpow_sub_sum α N).add hlast)).congr' ?_ ?_
  · filter_upwards [eventually_ne_atTop 0] with n hn
    have hcpow : (n : ℂ) ^ (α - 1) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast hn))
    simp only [sum_range_succ, div_eq_mul_inv, inv_pow]
    field_simp
    ring
  · filter_upwards [eventually_ne_atTop 0] with n hn
    rw [Real.rpow_sub (by exact_mod_cast Nat.pos_of_ne_zero hn) (α.re - 1) N, Real.rpow_natCast,
      div_eq_mul_inv]

/-- **First-order rate for the coefficients of `(1 - z) ^ (-α)`**: for every complex `α`,
`Ring.choose (α + n - 1) n = n ^ (α - 1) / Γ(α) + O(n ^ (Re α - 2))`. -/
theorem isBigO_ringChoose_add_sub_one_sub (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n - (n : ℂ) ^ (α - 1) * (Gamma α)⁻¹) =O[atTop]
      fun n ↦ (n : ℝ) ^ (α.re - 2) := by
  have h := (ringChoose_expansion α).1 1
  rw [show α.re - 1 - ((1 : ℕ) : ℝ) = α.re - 2 by push_cast; ring] at h
  simpa using h

/-- The coefficients of `(1 - z) ^ (-α)` are `O(n ^ (Re α - 1))`. -/
theorem isBigO_ringChoose_add_sub_one (α : ℂ) :
    (fun n : ℕ ↦ Ring.choose (α + n - 1) n) =O[atTop] fun n ↦ (n : ℝ) ^ (α.re - 1) := by
  refine (isEquivalent_ringChoose_add_sub_one α).isBigO.trans (IsBigO.of_bound ‖(Gamma α)⁻¹‖ ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [norm_mul, norm_natCast_cpow_of_pos hn, Real.norm_of_nonneg (by positivity), sub_re, one_re,
    mul_comm]

/-- For `Re α > 0` the coefficients of `(1 - z) ^ α` are absolutely summable. -/
theorem summable_norm_multichoose_neg {α : ℂ} (hα : 0 < α.re) :
    Summable fun n : ℕ ↦ ‖Ring.multichoose (-α) n‖ := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ ((-α).re - 1) :=
    Real.summable_nat_rpow.2 (by rw [neg_re]; linarith)
  simpa only [Ring.multichoose_eq] using
    (summable_of_isBigO_nat h (isBigO_ringChoose_add_sub_one (-α))).norm

/-- **The binomial series on the closed disc.** For `Re α > 0`, the Taylor series of `(1 - z) ^ α`
at `0` converges to it for every `z` with `‖z‖ ≤ 1`. The condition on `α` is there for the boundary:
for `α = -1` the series at `z = 1` is `1 + 1 + ⋯`. -/
theorem hasSum_multichoose_neg_mul_pow_of_norm_le_one {α z : ℂ} (hα : 0 < α.re) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose (-α) n * z ^ n) ((1 - z) ^ α) := by
  have hbound (n : ℕ) (w : ℂ) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
      ‖Ring.multichoose (-α) n * w ^ n‖ ≤ ‖Ring.multichoose (-α) n‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg w) (mem_closedBall_zero_iff.1 hw))
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
  -- Both sides are continuous on the closed disc and agree on the open disc.
  have heq : Set.EqOn (fun w ↦ ∑' n : ℕ, Ring.multichoose (-α) n * w ^ n) (fun w ↦ (1 - w) ^ α)
      (Metric.closedBall 0 1) := by
    refine Set.EqOn.of_subset_closure (s := Metric.ball 0 1) (fun w hw ↦ ?_)
      (continuousOn_tsum (fun n ↦ by fun_prop) (summable_norm_multichoose_neg hα) hbound)
      (fun w hw ↦ ?_) Metric.ball_subset_closedBall (closure_ball (0 : ℂ) one_ne_zero).ge
    · simpa using (hasSum_multichoose_mul_pow_cpow_neg_of_norm_lt_one (r := -α)
        (mem_ball_zero_iff.1 hw)).tsum_eq
    · have hre : 0 ≤ (1 - w).re := by
        rw [sub_re, one_re, sub_nonneg]
        exact (re_le_norm w).trans (mem_closedBall_zero_iff.1 hw)
      exact ((continuousAt_cpow_const_of_re_pos (.inl hre) hα).comp
        (f := fun w : ℂ ↦ 1 - w) (by fun_prop)).continuousWithinAt
  have hs : Summable fun n : ℕ ↦ Ring.multichoose (-α) n * z ^ n :=
    .of_norm_bounded (summable_norm_multichoose_neg hα) fun n ↦ hbound n z hz'
  simpa only [heq hz'] using hs.hasSum

/-- **The binomial series on `[-1, 1]`.** For real `a > 0`, the Taylor series of `(1 - x) ^ a` at
`0` converges to it for every real `x` with `|x| ≤ 1`. -/
theorem hasSum_multichoose_neg_mul_pow_of_abs_le_one {a x : ℝ} (ha : 0 < a) (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ Ring.multichoose (-a) n * x ^ n) ((1 - x) ^ a) := by
  have h := hasSum_multichoose_neg_mul_pow_of_norm_le_one (α := a) (z := x) (by simpa using ha)
    (by simpa using hx)
  simp only [← ofReal_neg, ← ofReal_multichoose] at h
  rw [← hasSum_ofReal, ofReal_cpow (by linarith [(abs_le.1 hx).2])]
  simpa using h

end TauCeti
