/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Order.Interval.Finset.Defs
public import TauCeti.Analysis.Multiresolution.Daubechies.Polynomial
public import TauCeti.Analysis.Multiresolution.RefinableFunction
-- Proof-only: integer intervals, degrees of compositions, the Fejér–Riesz theorem for real
-- polynomials, the characterization of conjugate quadrature filters on the circle, and the zeros of
-- the cosine.
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.Analysis.Complex.Polynomial.Autocorrelation
import TauCeti.Analysis.PositiveDefinite.FejerRiesz

/-!
# Daubechies masks

A Daubechies mask of order `N` is a real sequence `h` supported in `[0, 2 N - 1]` with sum `2` and
`∑ₙ hₙ hₙ₊₂ₖ = 2 δ_{k,0}`, whose symbol `H(z) = ∑ₙ hₙ zⁿ` is divisible by `(1 + z)ᴺ`. These are the
coefficients of the refinement equation `φ = ∑ₙ hₙ φ(2 · - n)` of Daubechies' orthonormal scaling
functions, and the divisibility gives the corresponding wavelets `N` vanishing moments.

Daubechies masks exist in every order `N ≥ 1`, and the squared modulus of their symbol on the unit
circle does not depend on the mask: with `z = exp (i ω)`,
`‖H(z)‖² = 4 (cos² (ω / 2))ᴺ P_N(sin² (ω / 2))` for the Daubechies polynomial `P_N`. In
particular the symbol vanishes on the circle only at `z = -1`, so Cohen's criterion for the
orthonormality of the integer translates of the scaling function applies.

## Main definitions

* `TauCeti.IsDaubechiesMask N h`: `h : ℤ → ℝ` is a Daubechies mask of order `N`.

## Main statements

* `TauCeti.exists_isDaubechiesMask`: Daubechies masks exist in every order `N ≥ 1`.
* `TauCeti.IsDaubechiesMask.norm_sum_mul_pow_sq_add_norm_sum_mul_neg_pow_sq`: the symbol of a
  Daubechies mask satisfies `‖H(z)‖² + ‖H(-z)‖² = 4` on the circle.
* `TauCeti.IsDaubechiesMask.norm_sum_mul_pow_sq`: the squared modulus of the symbol.
* `TauCeti.IsDaubechiesMask.sum_mul_pow_eq_zero_iff`: the only zero of the symbol on the circle
  is `-1`.
* `TauCeti.refinementSymbol_Icc_eq_sum_range`: the refinement symbol `m(ξ)` of a mask indexed by
  `[0, 2 N - 1]` is `H(e^{-2πiξ}) / 2`.
* `TauCeti.IsDaubechiesMask.norm_refinementSymbol_sq_add_norm_refinementSymbol_add_half_sq`,
  `TauCeti.IsDaubechiesMask.norm_refinementSymbol_sq` and
  `TauCeti.IsDaubechiesMask.refinementSymbol_eq_zero_iff`: the same three facts for the refinement
  symbol, namely `‖m(ξ)‖² + ‖m(ξ + 1/2)‖² = 1`, `‖m(ξ)‖² = cos²ᴺ(πξ) P_N(sin²(πξ))`, and `m`
  vanishes exactly at the half-integers.
* `TauCeti.isDaubechiesMask_one_iff`: the only Daubechies mask of order `1` is the Haar mask
  `h₀ = h₁ = 1`.

## Implementation notes

The orthogonality relations say that `‖H(z)‖² + ‖H(-z)‖² = 4` on the circle. Write
`H = (1 + X)ᴺ Q`. With `y = (1 - Re z) / 2`, the squared modulus `‖Q(z)‖²` is a polynomial in `y` of
degree less than `N`, and the relation becomes Bezout's equation for it, which determines it.
Conversely, `P_N` is positive for `y ≥ 0`, so the Fejér–Riesz theorem provides `Q`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, §2.10.
* I. Daubechies, *Orthonormal bases of compactly supported wavelets*, Comm. Pure Appl. Math. 41
  (1988), 909–996.
-/

public section

open Polynomial Finset
open scoped FourierTransform Real

namespace TauCeti

/-- A **Daubechies mask** of order `N`: a real sequence supported in `[0, 2 N - 1]`, with sum `2`
and `∑ₙ hₙ hₙ₊₂ₖ = 2 δ_{k,0}`, whose symbol `∑ₙ hₙ Xⁿ` is divisible by `(1 + X)ᴺ`. -/
structure IsDaubechiesMask (N : ℕ) (h : ℤ → ℝ) : Prop where
  /-- The mask is supported in `[0, 2 N - 1]`. -/
  support : ∀ n : ℤ, h n ≠ 0 → 0 ≤ n ∧ n ≤ 2 * N - 1
  /-- The mask has sum `2`. -/
  sum_eq : ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n = 2
  /-- The even translates of the mask are orthogonal, and the squares of the mask sum to `2`. -/
  orthogonal : ∀ k : ℤ,
    ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * k) = if k = 0 then 2 else 0
  /-- The symbol of the mask vanishes at `-1` to order at least `N`. -/
  flat : (X + 1) ^ N ∣ ∑ n ∈ range (2 * N), C (h n) * X ^ n

variable {N : ℕ} {h : ℤ → ℝ}

/-- The sum over the support of a mask as a sum over natural numbers. -/
private lemma sum_Icc_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℤ → M) :
    ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), f n = ∑ n ∈ range (2 * N), f n := by
  have h := sum_Ico_int_add_eq_sum_range 0 (2 * N) f
  rw [← Finset.Icc_sub_one_right_eq_Ico] at h
  simpa using h

/-- The refinement symbol of a mask indexed by `[0, 2 N - 1]` is half the value of the polynomial
`∑ₙ hₙ zⁿ` at the point `z = e^{-2πiξ}` of the unit circle. -/
theorem refinementSymbol_Icc_eq_sum_range (N : ℕ) (h : ℤ → ℂ) (ξ : ℝ) :
    refinementSymbol (Icc 0 (2 * N - 1)) h ξ =
      (∑ n ∈ range (2 * N), h n * (𝐞 (-ξ) : ℂ) ^ n) / 2 := by
  rw [refinementSymbol_def, sum_Icc_eq_sum_range]
  congr 1
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_neg, Int.cast_natCast]

/-- The symbol `∑ₙ hₙ Xⁿ` of a mask supported in `[0, 2 N - 1]`. -/
private noncomputable def symbol (N : ℕ) (h : ℤ → ℝ) : ℝ[X] :=
  ∑ n ∈ range (2 * N), C (h n) * X ^ n

private lemma coeff_symbol (hs : ∀ n : ℤ, h n ≠ 0 → 0 ≤ n ∧ n ≤ 2 * N - 1) (n : ℕ) :
    (symbol N h).coeff n = h n := by
  simp only [symbol, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with hn
  · rfl
  · by_contra h0
    have := hs n (Ne.symm h0)
    omega

private lemma natDegree_symbol_lt (hN : 0 < N) (h : ℤ → ℝ) : (symbol N h).natDegree < 2 * N := by
  refine Nat.lt_of_le_pred (by omega) (natDegree_sum_le_of_forall_le _ _ fun n hn ↦ ?_)
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt (mem_range.1 hn))

private lemma aeval_symbol (N : ℕ) (h : ℤ → ℝ) (z : ℂ) :
    aeval z (symbol N h) = ∑ n ∈ range (2 * N), (h n : ℂ) * z ^ n := by
  simp [symbol]

/-- A real scalar factor `c` of a real polynomial contributes `c²` to the squared modulus. -/
private lemma norm_aeval_C_mul_sq (c : ℝ) (q : ℝ[X]) (z : ℂ) :
    ‖aeval z (C c * q)‖ ^ 2 = c ^ 2 * ‖aeval z q‖ ^ 2 := by
  simp [mul_pow]

/-- On the circle, a factor `(X + 1)ᴺ` contributes `(2 (1 + Re z))ᴺ` to the squared modulus. -/
private lemma norm_aeval_X_add_one_pow_mul_sq (N : ℕ) (q : ℝ[X]) (z : Circle) :
    ‖aeval (z : ℂ) ((X + 1) ^ N * q)‖ ^ 2 =
      (2 * (1 + (z : ℂ).re)) ^ N * ‖aeval (z : ℂ) q‖ ^ 2 := by
  rw [← Circle.norm_coe_add_one_sq]
  simp [mul_pow, pow_right_comm]

/-- The correlations of a mask of finite support are even in the shift. -/
private lemma sum_mul_shift_neg (hs : ∀ n : ℤ, h n ≠ 0 → 0 ≤ n ∧ n ≤ 2 * N - 1) (k : ℤ) :
    ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * -k) =
      ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * k) := by
  have hfin (k : ℤ) : ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * k) =
      ∑ᶠ n, h n * h (n + 2 * k) :=
    (finsum_eq_sum_of_support_subset _ fun n hn ↦
      Finset.mem_coe.2 (Finset.mem_Icc.2 (hs n (left_ne_zero_of_mul hn)))).symm
  rw [hfin, hfin, ← finsum_comp_equiv (Equiv.addRight (2 * k))]
  refine finsum_congr fun n ↦ ?_
  rw [Equiv.coe_addRight, mul_comm]
  congr 2
  ring

/-- The orthogonality relations of a mask in terms of its symbol. -/
private lemma orthogonal_iff (hs : ∀ n : ℤ, h n ≠ 0 → 0 ≤ n ∧ n ≤ 2 * N - 1) :
    (∀ k : ℤ, ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * k) = if k = 0 then 2 else 0) ↔
      ∀ z : Circle, ‖aeval (z : ℂ) (symbol N h)‖ ^ 2 + ‖aeval (-(z : ℂ)) (symbol N h)‖ ^ 2 = 4 := by
  rcases N.eq_zero_or_pos with rfl | hN
  · -- both sides are false: the sums and the symbol are zero
    exact iff_of_false (fun H ↦ by simpa using H 0) fun H ↦ by simpa [symbol] using H 1
  have hdeg : ((symbol N h).map (algebraMap ℝ ℂ)).natDegree < 2 * N := by
    rw [natDegree_map]
    exact natDegree_symbol_lt hN h
  have hmain := forall_norm_eval_sq_add_norm_eval_neg_sq_eq_iff hdeg 2
  norm_num only [eval_map_algebraMap] at hmain
  rw [hmain]
  have hsum (k : ℕ) : ∑ i ∈ range (2 * N), (starRingEnd ℂ)
        (((symbol N h).map (algebraMap ℝ ℂ)).coeff i) *
          ((symbol N h).map (algebraMap ℝ ℂ)).coeff (i + 2 * k) =
      ((∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * (k : ℤ)) : ℝ) : ℂ) := by
    rw [sum_Icc_eq_sum_range N fun n ↦ h n * h (n + 2 * k)]
    simp [coeff_symbol hs]
  simp only [hsum]
  constructor
  · intro H k
    rw [H k]
    split_ifs <;> simp_all
  · intro H k
    have hnat (k : ℕ) : ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n * h (n + 2 * (k : ℤ)) =
        if (k : ℤ) = 0 then 2 else 0 := by
      have := H k
      split_ifs at this ⊢ <;> first | omega | exact_mod_cast this
    obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
    · exact hnat k
    · rw [sum_mul_shift_neg hs, hnat]
      simp

namespace IsDaubechiesMask

/-- The order of a Daubechies mask is positive. -/
theorem pos (hh : IsDaubechiesMask N h) : 0 < N := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  simpa using hh.sum_eq

/-- **The quadrature identity.** On the unit circle, the symbol `H(z) = ∑ₙ hₙ zⁿ` of a Daubechies
mask satisfies `‖H(z)‖² + ‖H(-z)‖² = 4`. -/
theorem norm_sum_mul_pow_sq_add_norm_sum_mul_neg_pow_sq (hh : IsDaubechiesMask N h) (z : Circle) :
    ‖∑ n ∈ range (2 * N), (h n : ℂ) * (z : ℂ) ^ n‖ ^ 2 +
      ‖∑ n ∈ range (2 * N), (h n : ℂ) * (-(z : ℂ)) ^ n‖ ^ 2 = 4 := by
  simpa only [aeval_symbol] using (orthogonal_iff hh.support).1 hh.orthogonal z

/-- **The symbol of a Daubechies mask.** On the unit circle, the squared modulus of the symbol
`∑ₙ hₙ zⁿ` of a Daubechies mask of order `N` is `4 ((1 + Re z) / 2)ᴺ P_N((1 - Re z) / 2)`, that is,
`4 (cos² (ω / 2))ᴺ P_N(sin² (ω / 2))` at `z = exp (i ω)`. It is the same for all Daubechies masks of
order `N`. -/
theorem norm_sum_mul_pow_sq (hh : IsDaubechiesMask N h) (z : Circle) :
    ‖∑ n ∈ range (2 * N), (h n : ℂ) * (z : ℂ) ^ n‖ ^ 2 =
      4 * ((1 + (z : ℂ).re) / 2) ^ N *
        (daubechiesPolynomial ℝ N).eval ((1 - (z : ℂ).re) / 2) := by
  obtain ⟨Q, hQ⟩ : (X + 1) ^ N ∣ symbol N h := hh.flat
  obtain ⟨S, hS, hSQ⟩ := Q.exists_eval_re_eq_norm_aeval_sq
  have hN := hh.pos
  have hnorm (z : Circle) : ‖aeval (z : ℂ) (symbol N h)‖ ^ 2 =
      (2 * (1 + (z : ℂ).re)) ^ N * S.eval (z : ℂ).re := by
    rw [hQ, norm_aeval_X_add_one_pow_mul_sq, hSQ]
  -- `P(y) = 4 ^ (N - 1) S(1 - 2 y)` has degree less than `N` and solves Bezout's equation
  set P : ℝ[X] := C (4 ^ N / 4) * S.comp (1 - 2 * X) with hP
  have hQdeg : Q.natDegree < N := by
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simpa using hN
    have hmonic : ((X + 1 : ℝ[X]) ^ N).Monic := (monic_X_add_C 1).pow N
    have h1 : (symbol N h).natDegree = N + Q.natDegree := by
      rw [hQ, hmonic.natDegree_mul' hQ0, natDegree_pow, ← C_1, natDegree_X_add_C, mul_one]
    have h2 := natDegree_symbol_lt hN h
    omega
  have hPdeg : P.degree < N := by
    refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (lt_of_le_of_lt ?_ (hS.trans_lt hQdeg)))
    exact (natDegree_C_mul_le _ _).trans
      (natDegree_comp_le_of_natDegree_le_one (by compute_degree))
  have hbez : (1 - X) ^ N * P + X ^ N * P.comp (1 - X) = 1 := by
    refine eq_of_infinite_eval_eq _ _ ((Set.Icc_infinite zero_lt_one).mono fun y hy ↦ ?_)
    let w := Circle.upperSemicircle ⟨1 - 2 * y, by linarith [hy.2], by linarith [hy.1]⟩
    have hw : (w : ℂ).re = 1 - 2 * y := Circle.re_upperSemicircle _
    have := (orthogonal_iff hh.support).1 hh.orthogonal w
    rw [← Circle.coe_neg, hnorm, hnorm, Circle.coe_neg, Complex.neg_re, hw] at this
    simp only [Set.mem_ofPred_eq, hP, eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
      eval_comp, eval_C, eval_ofNat]
    rw [show 2 * (1 + (1 - 2 * y)) = 4 * (1 - y) by ring,
      show 2 * (1 + -(1 - 2 * y)) = 4 * y by ring, mul_pow, mul_pow] at this
    rw [show 1 - 2 * (1 - y) = -(1 - 2 * y) by ring]
    linear_combination this / 4
  rw [← aeval_symbol, hnorm, ← eq_daubechiesPolynomial_of_one_sub_X_pow_mul_add_eq_one hPdeg hbez]
  simp only [hP, eval_mul, eval_comp, eval_C, eval_sub, eval_one, eval_X, eval_ofNat]
  rw [show 1 - 2 * ((1 - (z : ℂ).re) / 2) = (z : ℂ).re by ring,
    show 2 * (1 + (z : ℂ).re) = 4 * ((1 + (z : ℂ).re) / 2) by ring, mul_pow]
  ring

/-- On the unit circle, the symbol of a Daubechies mask vanishes only at `-1`. -/
theorem sum_mul_pow_eq_zero_iff (hh : IsDaubechiesMask N h) (z : Circle) :
    ∑ n ∈ range (2 * N), (h n : ℂ) * (z : ℂ) ^ n = 0 ↔ z = -1 := by
  have hre : (z : ℂ).re ≤ 1 := (Complex.re_le_norm _).trans (Circle.norm_coe z).le
  have hP := one_le_eval_daubechiesPolynomial (R := ℝ) hh.pos
    (div_nonneg (sub_nonneg.2 hre) zero_le_two)
  have hz : z = -1 ↔ 2 * (1 + (z : ℂ).re) = 0 := by
    rw [← Circle.norm_coe_add_one_sq, sq_eq_zero_iff, norm_eq_zero, add_eq_zero_iff_eq_neg,
      ← Circle.coe_one, ← Circle.coe_neg, Circle.coe_inj]
  rw [hz, ← norm_eq_zero, ← sq_eq_zero_iff, hh.norm_sum_mul_pow_sq,
    mul_eq_zero_iff_right (by positivity), mul_eq_zero_iff_left four_ne_zero,
    pow_eq_zero_iff hh.pos.ne']
  constructor <;> intro H <;> linarith

/-- **The quadrature identity** for the refinement symbol `m` of a Daubechies mask:
`‖m(ξ)‖² + ‖m(ξ + 1/2)‖² = 1`. -/
theorem norm_refinementSymbol_sq_add_norm_refinementSymbol_add_half_sq
    (hh : IsDaubechiesMask N h) (ξ : ℝ) :
    ‖refinementSymbol (Icc 0 (2 * N - 1)) (fun n ↦ (h n : ℂ)) ξ‖ ^ 2 +
      ‖refinementSymbol (Icc 0 (2 * N - 1)) (fun n ↦ (h n : ℂ)) (ξ + 1 / 2)‖ ^ 2 = 1 := by
  have hhalf : (𝐞 (-(ξ + 1 / 2)) : ℂ) = -𝐞 (-ξ) := by
    rw [Real.fourierChar_apply', Real.fourierChar_apply',
      show 2 * π * -(ξ + 1 / 2) = 2 * π * -ξ - π by ring, Circle.coe_exp, Circle.coe_exp,
      Complex.ofReal_sub, sub_mul, Complex.exp_sub_pi_mul_I]
  rw [refinementSymbol_Icc_eq_sum_range, refinementSymbol_Icc_eq_sum_range, hhalf, norm_div,
    norm_div, Complex.norm_two]
  linear_combination hh.norm_sum_mul_pow_sq_add_norm_sum_mul_neg_pow_sq (𝐞 (-ξ)) / 4

/-- The refinement symbol `m` of a Daubechies mask of order `N` satisfies
`‖m(ξ)‖² = cos²ᴺ(πξ) P_N(sin²(πξ))`. -/
theorem norm_refinementSymbol_sq (hh : IsDaubechiesMask N h) (ξ : ℝ) :
    ‖refinementSymbol (Icc 0 (2 * N - 1)) (fun n ↦ (h n : ℂ)) ξ‖ ^ 2 =
      Real.cos (π * ξ) ^ (2 * N) * (daubechiesPolynomial ℝ N).eval (Real.sin (π * ξ) ^ 2) := by
  have hre : (𝐞 (-ξ) : ℂ).re = Real.cos (2 * (π * ξ)) := by
    rw [Real.fourierChar_apply', Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    ring_nf
  have hcos : (1 + Real.cos (2 * (π * ξ))) / 2 = Real.cos (π * ξ) ^ 2 := by
    rw [Real.cos_two_mul]
    ring
  have hsin : (1 - Real.cos (2 * (π * ξ))) / 2 = Real.sin (π * ξ) ^ 2 := by
    rw [Real.cos_two_mul_eq_one_sub]
    ring
  rw [refinementSymbol_Icc_eq_sum_range, norm_div, div_pow, hh.norm_sum_mul_pow_sq, hre, hcos,
    hsin, Complex.norm_two, pow_mul]
  ring

/-- The refinement symbol of a Daubechies mask vanishes exactly at the half-integers
`k + 1/2`, `k ∈ ℤ`. -/
theorem refinementSymbol_eq_zero_iff (hh : IsDaubechiesMask N h) (ξ : ℝ) :
    refinementSymbol (Icc 0 (2 * N - 1)) (fun n ↦ (h n : ℂ)) ξ = 0 ↔ ∃ k : ℤ, ξ = k + 1 / 2 := by
  have hP := one_le_eval_daubechiesPolynomial (R := ℝ) hh.pos (sq_nonneg (Real.sin (π * ξ)))
  rw [← norm_eq_zero, ← sq_eq_zero_iff, hh.norm_refinementSymbol_sq,
    mul_eq_zero_iff_right (by positivity), pow_eq_zero_iff (by have := hh.pos; omega),
    Real.cos_eq_zero_iff]
  refine exists_congr fun k ↦ ?_
  rw [show (2 * (k : ℝ) + 1) * π / 2 = π * (k + 1 / 2) by ring, mul_right_inj' Real.pi_ne_zero]

end IsDaubechiesMask

/-- The mask with symbol `2 ((X + 1) / 2)ᴺ q` is a Daubechies mask if `q` is a real polynomial of
degree less than `N` with `q(1) = 1` and `‖q(z)‖² = P_N((1 - Re z) / 2)` on the circle. -/
private lemma isDaubechiesMask_of_norm_aeval_sq {q : ℝ[X]} (hq : q.natDegree < N)
    (h1 : q.eval 1 = 1) (hqP : ∀ z : Circle, ‖aeval (z : ℂ) q‖ ^ 2 =
      (daubechiesPolynomial ℝ N).eval ((1 - (z : ℂ).re) / 2)) :
    IsDaubechiesMask N fun n ↦
      if 0 ≤ n then (C (2 / 2 ^ N) * ((X + 1) ^ N * q)).coeff n.toNat else 0 := by
  set p : ℝ[X] := C (2 / 2 ^ N) * ((X + 1) ^ N * q) with hp
  set h : ℤ → ℝ := fun n ↦ if 0 ≤ n then p.coeff n.toNat else 0 with hh
  have hpdeg : p.natDegree < 2 * N := by
    refine (natDegree_C_mul_le _ _).trans_lt (natDegree_mul_le.trans_lt ?_)
    have : ((X + 1 : ℝ[X]) ^ N).natDegree ≤ N := by compute_degree
    omega
  have hs (n : ℤ) (hn : h n ≠ 0) : 0 ≤ n ∧ n ≤ 2 * N - 1 := by
    simp only [hh, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
    have := le_natDegree_of_ne_zero hn.2
    omega
  have hsymb : symbol N h = p := by
    rw [symbol, p.as_sum_range_C_mul_X_pow' hpdeg]
    simp [hh]
  have hnorm (z : Circle) : ‖aeval (z : ℂ) p‖ ^ 2 = 4 * (((1 + (z : ℂ).re) / 2) ^ N *
      (daubechiesPolynomial ℝ N).eval ((1 - (z : ℂ).re) / 2)) := by
    rw [hp, norm_aeval_C_mul_sq, norm_aeval_X_add_one_pow_mul_sq, hqP, mul_pow, div_pow, div_pow]
    field_simp
    ring
  refine ⟨hs, ?_, (orthogonal_iff hs).2 fun z ↦ ?_, ?_⟩
  · have : ∑ n ∈ Icc (0 : ℤ) (2 * N - 1), h n = (symbol N h).eval 1 := by
      rw [sum_Icc_eq_sum_range]
      simp [symbol, eval_finsetSum]
    rw [this, hsymb, hp]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one, h1]
    norm_num
  · -- the orthogonality relations are Bezout's equation at `(1 - Re z) / 2`
    have hB := congrArg (eval ((1 - (z : ℂ).re) / 2))
      (one_sub_X_pow_mul_daubechiesPolynomial_add (R := ℝ) (Nat.zero_lt_of_lt hq))
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_comp] at hB
    rw [hsymb, ← Circle.coe_neg, hnorm, hnorm, Circle.coe_neg, Complex.neg_re, sub_neg_eq_add,
      ← sub_eq_add_neg]
    rw [show 1 - (1 - (z : ℂ).re) / 2 = (1 + (z : ℂ).re) / 2 by ring] at hB
    linear_combination 4 * hB
  · rw [← symbol, hsymb, hp]
    exact (dvd_mul_right _ _).mul_left _

/-- **Existence of Daubechies masks.** There is a Daubechies mask of every order `N ≥ 1`. -/
theorem exists_isDaubechiesMask (hN : 1 ≤ N) : ∃ h, IsDaubechiesMask N h := by
  set S : ℝ[X] := (daubechiesPolynomial ℝ N).comp (C (1 / 2) * (1 - X)) with hS
  have hSeval (x : ℝ) : S.eval x = (daubechiesPolynomial ℝ N).eval ((1 - x) / 2) := by
    rw [hS, eval_comp]
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]
    ring_nf
  have hP0 : daubechiesPolynomial ℝ N ≠ 0 := fun h0 ↦ by
    simpa [h0] using eval_zero_daubechiesPolynomial (R := ℝ) hN
  have hSdeg : S.natDegree < N :=
    (natDegree_comp_le_of_natDegree_le_one (by compute_degree)).trans_lt
      ((natDegree_lt_iff_degree_lt hP0).2 (degree_daubechiesPolynomial_lt ℝ N))
  obtain ⟨q, hq, hqS⟩ := exists_norm_aeval_sq_eq_eval_re (S := S) fun x hx ↦ by
    rw [hSeval]
    exact zero_le_one.trans
      (one_le_eval_daubechiesPolynomial hN (div_nonneg (sub_nonneg.2 hx.2) zero_le_two))
  -- `q(1) = ± 1`, and the sign can be normalized
  have h1 : q.eval 1 * q.eval 1 = 1 := by
    have h : aeval (1 : ℂ) q = ((q.eval 1 : ℝ) : ℂ) := by simpa using aeval_ofReal (K := ℂ) q 1
    simpa [h, hSeval, eval_zero_daubechiesPolynomial hN, sq] using hqS 1
  refine ⟨_, isDaubechiesMask_of_norm_aeval_sq (q := C (q.eval 1) * q)
    ((natDegree_C_mul_le _ _).trans_lt (hq.trans_lt hSdeg)) (by simpa using h1) fun z ↦ ?_⟩
  rw [norm_aeval_C_mul_sq, sq (q.eval 1), h1, one_mul, hqS, hSeval]

/-- The only Daubechies mask of order `1` is the Haar mask `h₀ = h₁ = 1`. -/
theorem isDaubechiesMask_one_iff (h : ℤ → ℝ) :
    IsDaubechiesMask 1 h ↔ h = fun n ↦ if n = 0 ∨ n = 1 then 1 else 0 := by
  have key {h : ℤ → ℝ} (hh : IsDaubechiesMask 1 h) :
      h = fun n ↦ if n = 0 ∨ n = 1 then 1 else 0 := by
    have hsum := hh.sum_eq
    have hsq := hh.orthogonal 0
    rw [sum_Icc_eq_sum_range] at hsum
    rw [sum_Icc_eq_sum_range 1 fun n ↦ h n * h (n + 2 * 0)] at hsq
    simp only [mul_one, sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add,
      mul_zero, add_zero, ite_true] at hsum hsq
    -- `(h₀ - h₁)² = 2 (h₀² + h₁²) - (h₀ + h₁)² = 0`
    have h01 : h 0 = h 1 := by
      have : (h 0 - h 1) ^ 2 = 0 := by linear_combination 2 * hsq - (h 0 + h 1 + 2) * hsum
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    funext n
    split_ifs with hn
    · rcases hn with rfl | rfl <;> linarith
    · by_contra h0
      have := hh.support n h0
      omega
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨h, hh⟩ := exists_isDaubechiesMask le_rfl
  exact key hh ▸ hh

end TauCeti
