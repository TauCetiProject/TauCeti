/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Analytic.Binomial
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Bessel.Generating
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Binomial

/-!
# Weisner's generating function for the Bessel functions

For a complex parameter `m`, the entire function

`E_m(y) = ∑ₖ (-y/4)ᵏ / (2ᵐ k! Γ(m + k + 1)) = 2⁻ᵐ ₀𝐅₁(; m + 1; -y/4)`

(`Complex.besselJEntire`), where `₀𝐅₁(; b; z) = ∑ₖ zᵏ / (k! Γ(b + k))` is Mathlib's regularized
hypergeometric function `Complex.regularizedHGFun 0 {b}`, is the even part of `J_m`:
`J_m(u) = uᵐ E_m(u²)` for every complex `u`.
Weisner's generating function (Miller (3.38)) weights the Bessel functions of integer order by
the reciprocal Gamma function: for `t ≠ 0` and `‖x t‖ < 2`,

`∑_{n ∈ ℤ} J_n(x) tⁿ / Γ(m - n + 1) = (2 + x t)ᵐ E_m(x² + 2x/t)`,

where `1 / Γ` vanishes at the poles of `Γ`, as Mathlib's `(Complex.Gamma s)⁻¹` does. At
`m = 0` only the terms `n ≤ 0` survive, and the identity is the multiplication theorem
`∑_{n ≥ 0} J_{-n}(x) t⁻ⁿ / n! = J₀(√(x² + 2x/t))`. Unlike the generating function
`e^{x(t − t⁻¹)/2} = ∑ J_n(x) tⁿ` (`Complex.hasSum_besselJ_generating`), which holds for every
`t ≠ 0`, the identity is stated on the punctured disc `0 < ‖t‖ < 2 / ‖x‖`, where
`(2 + x t)ᵐ = 2ᵐ (1 + x t / 2)ᵐ` is the sum of its binomial series.

## Main results

* `Complex.besselJEntire`, `Complex.hasSum_besselJEntire`, `Complex.differentiable_besselJEntire`:
  the entire function `E_m` and its power series.
* `Complex.besselJ_eq_cpow_mul_besselJEntire`: `J_m(u) = uᵐ E_m(u²)`.
* `Complex.hasSum_besselJ_weisner`: Weisner's generating function.

## Implementation notes

Miller derives the identity from the Casimir operator of his two-variable realization of the
complex Euclidean group `T₃`, which forces every Laurent coefficient of the right-hand side to be
a multiple of a Bessel function. The proof here is a direct rearrangement of an absolutely
convergent double series, with `X = x t / 2` and `Y = -x / (2t)`. Since `x² + 2x/t = -4Y(1 + X)`
and `(2 + x t)ᵐ = 2ᵐ (1 + X)ᵐ`, the right-hand side is
`∑ₖ Yᵏ (1 + X)ᵐ⁺ᵏ / (k! Γ(m + k + 1))`; the binomial series of `(1 + X)ᵐ⁺ᵏ` (`‖X‖ < 1`) and
`C(m + k, j) / Γ(m + k + 1) = 1 / (j! Γ(m + k - j + 1))` turn it into
`∑_{j, k} Xʲ Yᵏ / (j! k! Γ(m - (j - k) + 1))`. Grouped by `n = j - k`, the weight is constant on
each group and the rest is the `n`-th Laurent coefficient `tⁿ J_n(x)` of the generating function
(`Complex.hasSum_besselJ_generating_fiber`). Absolute convergence follows from
`‖C(a, j)‖ ≤ C(‖a‖ + j - 1, j)`, the binomial series of `(1 - ‖X‖)^{-(‖m‖ + k)}`, and the
absolute convergence of the series of `₀𝐅₁`.

## References

* W. Miller, Jr., *Lie Theory and Special Functions*, Academic Press, 1968, §3-4, (3.33)–(3.38).
* L. Weisner, *Group-theoretic origin of certain generating functions*, Pacific J. Math. 5 (1955),
  1033–1039.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The entire function `E_m(y) = ∑ₖ (-y/4)ᵏ / (2ᵐ k! Γ(m + k + 1))`, that is
`2⁻ᵐ ₀𝐅₁(; m + 1; -y/4)`, with `J_m(u) = uᵐ E_m(u²)` (`Complex.besselJ_eq_cpow_mul_besselJEntire`).
Unlike `J_m`, it is entire in its argument for every complex order `m`. -/
def besselJEntire (m y : ℂ) : ℂ :=
  regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m

/-- `E_m(y)` is `2⁻ᵐ ₀𝐅₁(; m + 1; -y/4)`. -/
theorem besselJEntire_def (m y : ℂ) :
    besselJEntire m y = regularizedHGFun 0 {m + 1} (-y / 4) / 2 ^ m :=
  (rfl)

/-- The power series `E_m(y) = ∑ₖ (-y/4)ᵏ / (2ᵐ k! Γ(m + k + 1))`, which converges at every `y`,
including at the poles of `Γ(m + k + 1)`, where the term vanishes. -/
theorem hasSum_besselJEntire (m y : ℂ) :
    HasSum (fun k : ℕ => (-y / 4) ^ k / (2 ^ m * k ! * Gamma (m + k + 1)))
      (besselJEntire m y) := by
  refine ((hasSum_regularizedHGFun (a := 0) (b := {m + 1}) (by simp) (-y / 4)).div_const
    (2 ^ m)).congr_fun fun k => ?_
  rw [regularizedHGFunCoeff_zero_singleton, add_right_comm]
  ring

/-- `E_m` is an entire function of its argument. -/
theorem differentiable_besselJEntire (m : ℂ) : Differentiable ℂ (besselJEntire m) :=
  ((differentiable_regularizedHGFun_of_card_le (by simp)).comp
    (differentiable_id.neg.div_const 4)).div_const _

/-- `J_m(u) = uᵐ E_m(u²)` for every complex order `m` and every complex `u`. -/
theorem besselJ_eq_cpow_mul_besselJEntire (m u : ℂ) :
    besselJ m u = u ^ m * besselJEntire m (u ^ 2) := by
  have h2 : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
  have hu : u ^ m = 2 ^ m * (u / 2) ^ m := by
    rw [← ofReal_ofNat, ← ofReal_mul_cpow (by norm_num), ofReal_ofNat,
      mul_div_cancel₀ _ two_ne_zero]
  rw [besselJ_def, besselJEntire_def, hu, show -u ^ 2 / 4 = -(u / 2) ^ 2 by ring]
  field_simp

/-! ### The double series -/

/-- The term `Xʲ Yᵏ / (j! k! Γ(m - (j - k) + 1))` of the double series that is rearranged into
both sides of Weisner's generating function. -/
private def weisnerTerm (m X Y : ℂ) (p : ℕ × ℕ) : ℂ :=
  X ^ p.1 / p.1 ! * (Y ^ p.2 / p.2 !) * (Gamma (m - (((p.1 : ℤ) - p.2 : ℤ) : ℂ) + 1))⁻¹

/-- `Xʲ Yᵏ / (j! k! Γ(m + k - j + 1)) = Yᵏ / (k! Γ(m + k + 1)) · C(m + k, j) Xʲ`, including at the
poles of `Γ`. -/
private theorem weisnerTerm_eq (m X Y : ℂ) (j k : ℕ) : weisnerTerm m X Y (j, k) =
    Y ^ k / k ! * (Gamma (m + k + 1))⁻¹ * (Ring.choose (m + k) j * X ^ j) := by
  have hΓ : (Gamma (m - (((j : ℤ) - k : ℤ) : ℂ) + 1))⁻¹ =
      (descPochhammer ℂ j).eval (m + k) * (Gamma (m + k + 1))⁻¹ := by
    push_cast
    rw [descPochhammer_eval_eq_ascPochhammer, show m - (j - k) + 1 = m + k - j + 1 by ring,
      inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (m + k - j + 1) j,
      show m + k - j + 1 + j = m + k + 1 by ring]
  rw [weisnerTerm, hΓ, TauCeti.Ring.choose_eq_inv_factorial_mul_eval_descPochhammer]
  field_simp

/-- For `‖X‖ < 1`, the row `k` of the double series is `Yᵏ / (k! Γ(m + k + 1))` times the binomial
series of `(1 + X) ^ (m + k)`. -/
private theorem hasSum_weisnerTerm_row (m Y : ℂ) {X : ℂ} (hX : ‖X‖ < 1) (k : ℕ) :
    HasSum (fun j => weisnerTerm m X Y (j, k))
      (Y ^ k / k ! * (Gamma (m + k + 1))⁻¹ * (1 + X) ^ (m + k)) := by
  have hb : (1 + X) ^ (m + k) = (binomialSeries ℂ (m + k)).sum X := by
    simpa using one_add_cpow_hasFPowerSeriesOnBall_zero.sum (y := X)
      (by rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one])
  rw [hb]
  refine ((TauCeti.hasSum_binomialSeries (m + k) hX).mul_left _).congr_fun fun j => ?_
  rw [weisnerTerm_eq, smul_eq_mul]

/-- For `‖X‖ < 1`, the double series converges absolutely. Its row `k` is dominated by
`‖Y‖ᵏ ‖1 / Γ(m + k + 1)‖ / k!` times the binomial series of `(1 - ‖X‖) ^ (-(‖m‖ + k))`, and these
row bounds are the terms of the absolutely convergent series of `₀𝐅₁(; m + 1; z)` at
`z = ‖Y‖ / (1 - ‖X‖)`, times `(1 - ‖X‖) ^ (-‖m‖)`. -/
private theorem summable_norm_weisnerTerm (m Y : ℂ) {X : ℂ} (hX : ‖X‖ < 1) :
    Summable fun p => ‖weisnerTerm m X Y p‖ := by
  have hX0 : |‖X‖| < 1 := by rwa [abs_norm]
  have hb : 0 < 1 - ‖X‖ := by linarith
  have hmc (k : ℕ) := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ‖m‖ + k) hX0
  have hmc0 (k j : ℕ) : 0 ≤ Ring.multichoose (‖m‖ + k) j :=
    (norm_nonneg _).trans (TauCeti.norm_multichoose_le_of_norm_le (w := (0 : ℝ))
      (by rw [norm_zero]; positivity) j)
  have hbound (j k : ℕ) : ‖weisnerTerm m X Y (j, k)‖ ≤
      ‖Y‖ ^ k / k ! * ‖(Gamma (m + k + 1))⁻¹‖ * (Ring.multichoose (‖m‖ + k) j * ‖X‖ ^ j) := by
    -- `‖C(a, j)‖ = ‖C(-a + j - 1, j)‖ ≤ C(‖a‖ + j - 1, j)`.
    have hc : ‖Ring.choose (m + k) j‖ ≤ Ring.multichoose (‖m‖ + k) j := by
      rw [← neg_neg (m + k), Ring.choose_neg']
      rcases Int.units_eq_one_or (Int.negOnePow j) with h | h <;> rw [h]
      all_goals simp only [one_smul, Units.neg_smul, norm_neg]
      all_goals refine TauCeti.norm_multichoose_le_of_norm_le ?_ j
      all_goals rw [norm_neg]
      all_goals exact (norm_add_le _ _).trans (by rw [Complex.norm_natCast])
    rw [weisnerTerm_eq, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_pow,
      Complex.norm_natCast]
    gcongr
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hbound p.2 p.1) ?_
  rw [summable_prod_of_nonneg fun p => mul_nonneg (by positivity) (mul_nonneg (hmc0 _ _)
    (by positivity))]
  refine ⟨fun k => (hmc k).summable.mul_left (‖Y‖ ^ k / k ! * ‖(Gamma (m + k + 1))⁻¹‖), ?_⟩
  have hF := (summable_norm_regularizedHGFun (a := 0) (b := {m + 1}) (by simp)
    (((‖Y‖ / (1 - ‖X‖) : ℝ)) : ℂ)).mul_left (1 / (1 - ‖X‖) ^ ‖m‖)
  refine hF.congr fun k => ?_
  simp only [tsum_mul_left, (hmc k).tsum_eq, regularizedHGFunCoeff_zero_singleton,
    add_right_comm m 1, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_div, abs_norm, abs_of_pos hb, div_pow]
  rw [Real.rpow_add hb, Real.rpow_natCast]
  field_simp

/-! ### Weisner's generating function -/

/-- **Weisner's generating function** (Miller (3.38)): for every complex `m`, `t ≠ 0` and
`‖x t‖ < 2`, `∑_{n ∈ ℤ} J_n(x) tⁿ / Γ(m - n + 1) = (2 + x t)ᵐ E_m(x² + 2x/t)`, where
`1 / Γ(m - n + 1)` is `0` at the poles of `Γ`. -/
theorem hasSum_besselJ_weisner (m x t : ℂ) (ht : t ≠ 0) (hxt : ‖x * t‖ < 2) :
    HasSum (fun n : ℤ => besselJ n x * t ^ n * (Gamma (m - n + 1))⁻¹)
      ((2 + x * t) ^ m * besselJEntire m (x ^ 2 + 2 * x / t)) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = x / 2 * t := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = -(x / 2) * t⁻¹ := ⟨_, rfl⟩
  have hX : ‖X‖ < 1 := by
    rw [hXdef, div_mul_eq_mul_div, norm_div, Complex.norm_two]
    linarith
  have hX1 : 1 + X ≠ 0 := fun h => by
    rw [show X = -1 by linear_combination h, norm_neg, norm_one] at hX
    exact lt_irrefl _ hX
  have hsum := (summable_norm_weisnerTerm m Y hX).of_norm
  -- Summed by rows, the double series is the right-hand side, since `(2 + x t)ᵐ = 2ᵐ (1 + X)ᵐ`
  -- and `-(x² + 2x/t)/4 = Y (1 + X)`.
  have hrhs : HasSum (weisnerTerm m X Y)
      ((2 + x * t) ^ m * besselJEntire m (x ^ 2 + 2 * x / t)) := by
    have hrows := ((Equiv.prodComm ℕ ℕ).summable_iff.2 hsum).hasSum.prod_fiberwise
      (hasSum_weisnerTerm_row m Y hX)
    have hE := (hasSum_besselJEntire m (x ^ 2 + 2 * x / t)).mul_left ((2 + x * t) ^ m)
    have h2 : (2 + x * t) ^ m = 2 ^ m * (1 + X) ^ m := by
      rw [← ofReal_ofNat, ← ofReal_mul_cpow (by norm_num), ofReal_ofNat, hXdef]
      congr 1
      ring
    have h2m : (2 : ℂ) ^ m ≠ 0 := by simp [cpow_eq_zero_iff]
    have hY : -(x ^ 2 + 2 * x / t) / 4 = Y * (1 + X) := by
      rw [hXdef, hYdef]
      field_simp
      ring
    have hk (k : ℕ) : (2 + x * t) ^ m * ((-(x ^ 2 + 2 * x / t) / 4) ^ k /
        (2 ^ m * k ! * Gamma (m + k + 1))) =
        Y ^ k / k ! * (Gamma (m + k + 1))⁻¹ * (1 + X) ^ (m + k) := by
      rw [h2, hY, cpow_add _ _ hX1, cpow_natCast, mul_pow]
      field_simp
    simp_rw [hk] at hE
    rw [hE.unique hrows]
    exact ((Equiv.prodComm ℕ ℕ).tsum_eq (weisnerTerm m X Y)).symm ▸ hsum.hasSum
  -- Summed along the diagonals `j - k = n`, where the Gamma factor is constant, it is the
  -- left-hand side.
  refine (hrhs.tsum_fiberwise fun p : ℕ × ℕ => (p.1 : ℤ) - p.2).congr_fun fun n => ?_
  refine (HasSum.tsum_eq ?_).symm
  convert (hasSum_besselJ_generating_fiber x ht n).mul_right (Gamma (m - n + 1))⁻¹ using 1
  · ext p
    have hp : (p.val.1 : ℤ) - p.val.2 = n := p.property
    simp only [weisnerTerm, hp, hXdef, hYdef]
  · ring

end Complex
