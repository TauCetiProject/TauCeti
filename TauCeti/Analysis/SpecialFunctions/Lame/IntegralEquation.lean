/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.ShiftedLegendre
public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Jacobi.Legendre
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.Polynomial.Jacobi.Derivative

/-!
# Whittaker's integral equation for the Lamé polynomials

For `0 < |k| < 1` let `E = sn^s P(sn²)` be a Lamé polynomial of order `n` of type `u`
(`s = false`, `n` even) or `s` (`s = true`, `n` odd), a solution of Lamé's equation
`E'' + (h − n(n + 1) k² sn²) E = 0`. **Whittaker's integral equation**
(`TauCeti.lame_integral_equation`) states that there is `c ≠ 0` with

`c E(α) = ∫_{−2K}^{2K} Pₙ(k sn α sn θ) E(θ) dθ`  for all real `α`,

where `Pₙ(y) = P*ₙ((1 − y)/2)` is the Legendre polynomial and `K = legendreK k`.

## Proof

Everything is a polynomial in `sn`. Write `E = R(sn)` with `R = X^s P(X²)`, and let
`L A = (1 − x²)(1 − k²x²) A'' − x(1 + k² − 2k²x²) A' − n(n + 1) k² x² A` be Lamé's operator in the
variable `x = sn`, so that `(A(sn))'' − n(n + 1) k² sn² A(sn) = (L A)(sn)` and `L R = −h R`.
* Two integrations by parts over the period `[−2K, 2K]` show that `L` is symmetric:
  `∫ (L A)(sn) B(sn) = ∫ A(sn) (L B)(sn)`. Hence the moments `μⱼ = ∫ snʲ E` satisfy the
  three-term recurrence
  `j(j − 1) μ_{j−2} − (1 + k²) j² μⱼ + k²(j(j + 1) − n(n + 1)) μ_{j+2} = −h μⱼ`.
* Expanding `Pₙ = ∑ pⱼ yʲ`, the integral is `Q(sn α)` with `Q = ∑ pⱼ kʲ μⱼ Xʲ`. Legendre's
  equation gives `(j + 2)(j + 1) p_{j+2} = (j(j + 1) − n(n + 1)) pⱼ`, and with the moment
  recurrence this gives `L Q = −h Q`: the integral solves Lamé's equation with the same `h`.
* Both `E` and the integral have the parity of `n`, so their Wronskian at `0` vanishes, and by
  uniqueness for Hill's equation the integral is a multiple `c E`.
* `c ≠ 0`: the coefficient `pⱼ` is nonzero for every `j ≤ n` with `n − j` even, and
  `∫ E² = ∑ⱼ rⱼ μⱼ > 0` with `rⱼ` the coefficients of `R`, so some `pⱼ kʲ μⱼ ≠ 0` and `Q ≠ 0`.

Working with polynomials in `sn` throughout avoids differentiating under the integral sign;
Whittaker's partial differential equation for the kernel `Pₙ(k sn α sn θ)` appears here as the
recurrence of the Legendre coefficients. The proof is written for this file.

## References

* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., Cambridge University
  Press, 1927, §23.6, pp. 564–566.
* NIST *Digital Library of Mathematical Functions*, §29.8, <https://dlmf.nist.gov/29.8>.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiDn legendreK)

/-! ### Lamé's operator in the variable `sn` -/

/-- Lamé's operator `w ↦ w'' − n(n + 1) k² sn² w` on functions `A(sn z)`, written in the variable
`x = sn z`: `(1 − x²)(1 − k²x²) A'' − x(1 + k² − 2k²x²) A' − n(n + 1) k² x² A`. -/
private def lameSnOperator (n : ℕ) (k : ℝ) (A : ℝ[X]) : ℝ[X] :=
  derivative (derivative A) - C (1 + k ^ 2) * (X ^ 2 * derivative (derivative A)) +
    C (k ^ 2) * (X ^ 2 * (X ^ 2 * derivative (derivative A))) -
    C (1 + k ^ 2) * (X * derivative A) + C (2 * k ^ 2) * (X ^ 2 * (X * derivative A)) -
    C (n * (n + 1) * k ^ 2) * (X ^ 2 * A)

section Helpers

variable {k : ℝ}

/-- The derivative of `A(sn z)` is `A'(sn z) cn z dn z`. -/
private lemma hasDerivAt_eval_jacobiSn (hk : k ^ 2 < 1) (A : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x ↦ A.eval (jacobiSn k x))
      ((derivative A).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x)) x :=
  (A.hasDerivAt _).comp x (Real.hasDerivAt_jacobiSn hk x)

/-- The second derivative of `A(sn z)` is `(L A)(sn z) + n(n + 1) k² sn² z A(sn z)`, with `L`
Lamé's operator in the variable `sn`. -/
private lemma hasDerivAt_eval_jacobiSn_deriv (hk : k ^ 2 < 1) (n : ℕ) (A : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun x ↦ (derivative A).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x))
      ((lameSnOperator n k A).eval (jacobiSn k x) +
        n * (n + 1) * k ^ 2 * jacobiSn k x ^ 2 * A.eval (jacobiSn k x)) x := by
  convert (hasDerivAt_eval_jacobiSn hk (derivative A) x).mul
    (Real.hasDerivAt_jacobiCn_mul_jacobiDn hk x) using 1
  simp only [lameSnOperator, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination (-(eval (jacobiSn k x) (derivative (derivative A)))) *
    (jacobiDn k x ^ 2 * Real.jacobiSn_sq_add_jacobiCn_sq k x +
      (1 - jacobiSn k x ^ 2) * Real.jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le x)

/-- A polynomial `A` with `A(sn z) = 0` for `z ∈ (0, K)` is zero. -/
private lemma eq_zero_of_eval_jacobiSn (hk : k ^ 2 < 1) {A : ℝ[X]}
    (hA : ∀ x ∈ Ioo 0 (legendreK k), A.eval (jacobiSn k x) = 0) : A = 0 :=
  eq_zero_of_infinite_isRoot A (infinite_of_injOn_mapsTo
    ((Real.strictMonoOn_jacobiSn hk).injOn.mono
      (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith [Real.legendreK_pos hk]))))
    hA (Ioo_infinite (Real.legendreK_pos hk)))

/-- The function `A(sn z)` is continuous. -/
private lemma continuous_eval_jacobiSn (k : ℝ) (A : ℝ[X]) :
    Continuous fun x ↦ A.eval (jacobiSn k x) :=
  A.continuous.comp (Real.continuous_jacobiSn k)

/-- `sn(±2K) = 0`. -/
private lemma jacobiSn_two_mul_legendreK (hk : k ^ 2 < 1) : jacobiSn k (2 * legendreK k) = 0 := by
  simpa using Real.jacobiSn_antiperiodic hk 0

/-- **Lamé's operator is symmetric** over the period `[−2K, 2K]`: two integrations by parts give
`∫ (L A)(sn) B(sn) = ∫ A(sn) (L B)(sn)`. -/
private lemma integral_lameSnOperator_mul (hk : k ^ 2 < 1) (n : ℕ) (A B : ℝ[X]) :
    ∫ θ in (-2 * legendreK k)..(2 * legendreK k),
        (lameSnOperator n k A).eval (jacobiSn k θ) * B.eval (jacobiSn k θ) =
      ∫ θ in (-2 * legendreK k)..(2 * legendreK k),
        A.eval (jacobiSn k θ) * (lameSnOperator n k B).eval (jacobiSn k θ) := by
  have hc (A : ℝ[X]) := continuous_eval_jacobiSn k A
  have hW := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -2 * legendreK k)
    (b := 2 * legendreK k)
    (f := fun x ↦ (derivative A).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x) *
      B.eval (jacobiSn k x) - A.eval (jacobiSn k x) *
        ((derivative B).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x)))
    (f' := fun x ↦ (lameSnOperator n k A).eval (jacobiSn k x) * B.eval (jacobiSn k x) -
      A.eval (jacobiSn k x) * (lameSnOperator n k B).eval (jacobiSn k x))
    (fun x _ ↦ by
      convert ((hasDerivAt_eval_jacobiSn_deriv hk n A x).mul
        (hasDerivAt_eval_jacobiSn hk B x)).sub ((hasDerivAt_eval_jacobiSn hk A x).mul
          (hasDerivAt_eval_jacobiSn_deriv hk n B x)) using 1
      ring)
    ((((hc _).mul (hc B)).sub ((hc A).mul (hc _))).intervalIntegrable _ _)
  -- the boundary terms agree, since `sn(±2K) = 0` and `cn`, `dn` are even
  rw [neg_mul] at hW ⊢
  rw [Real.jacobiSn_neg, Real.jacobiCn_neg, Real.jacobiDn_neg, jacobiSn_two_mul_legendreK hk,
    neg_zero, sub_self] at hW
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub]
  · exact hW
  · exact ((hc _).mul (hc B)).intervalIntegrable _ _
  · exact ((hc A).mul (hc _)).intervalIntegrable _ _

/-! ### Coefficients -/

/-- The coefficients of `A''`. -/
private lemma coeff_derivative_derivative (A : ℝ[X]) (i : ℕ) :
    (derivative (derivative A)).coeff i = ((i : ℝ) + 2) * (i + 1) * A.coeff (i + 2) := by
  rw [coeff_derivative, coeff_derivative]
  push_cast
  ring

/-- The coefficients of `X A'`. -/
private lemma coeff_X_mul_derivative (A : ℝ[X]) (i : ℕ) :
    (X * derivative A).coeff i = i * A.coeff i := by
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

/-- The coefficients of `X² A''`. -/
private lemma coeff_X_sq_mul_derivative_derivative (A : ℝ[X]) (i : ℕ) :
    (X ^ 2 * derivative (derivative A)).coeff i = i * (i - 1) * A.coeff i := by
  match i with
  | 0 => simp
  | 1 => simp [coeff_X_pow_mul']
  | i + 2 =>
    rw [coeff_X_pow_mul, coeff_derivative_derivative]
    push_cast
    ring

/-- The coefficients of `X² B` below `2` vanish. -/
private lemma coeff_X_sq_mul_of_lt (B : ℝ[X]) {i : ℕ} (hi : i < 2) : (X ^ 2 * B).coeff i = 0 := by
  simp [coeff_X_pow_mul', show ¬2 ≤ i by omega]

/-! ### The Legendre polynomial -/

/-- The Legendre polynomial `Pₙ(y) = P*ₙ((1 − y)/2)` is the Jacobi polynomial `Pₙ^{(0,0)}`. -/
private lemma aeval_shiftedLegendre (n : ℕ) (y : ℝ) :
    aeval ((1 - y) / 2) (shiftedLegendre n) = (jacobi (0 : ℝ) 0 n).eval y := by
  rw [jacobi_zero_zero_eq_shiftedLegendre_comp, eval_comp, aeval_def, eval₂_eq_eval_map]
  congr 1
  simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X]
  ring

/-- The recurrence `(i + 2)(i + 1) p_{i+2} = (i(i + 1) − n(n + 1)) p_i` for the coefficients of
the Legendre polynomial, from Legendre's equation. -/
private lemma coeff_jacobi_zero_zero_add_two (n i : ℕ) :
    ((i : ℝ) + 2) * (i + 1) * (jacobi (0 : ℝ) 0 n).coeff (i + 2) =
      ((i : ℝ) * (i + 1) - n * (n + 1)) * (jacobi (0 : ℝ) 0 n).coeff i := by
  have h := congrArg (fun p : ℝ[X] ↦ p.coeff i)
    (one_sub_X_sq_mul_derivative_derivative_jacobi (0 : ℝ) 0 n)
  simp only [sub_self, map_zero, zero_add, add_zero, zero_sub, neg_mul, sub_mul, one_mul,
    coeff_add, coeff_sub, coeff_neg, coeff_zero, coeff_C_mul, mul_assoc,
    coeff_X_sq_mul_derivative_derivative, coeff_X_mul_derivative,
    coeff_derivative_derivative] at h
  linear_combination h

/-- The coefficient of `yʲ`, `j ≤ n`, in the Legendre polynomial `Pₙ(y)` is nonzero exactly when
`n − j` is even. -/
private lemma coeff_jacobi_zero_zero_ne_zero_iff {n j : ℕ} (hj : j ≤ n) :
    (jacobi (0 : ℝ) 0 n).coeff j ≠ 0 ↔ Even (n - j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left]
  induction d using Nat.strong_induction_on generalizing j with
  | _ d ih =>
    match d with
    | 0 =>
      simpa using coeff_jacobi_self_ne_zero (ascPochhammer_smeval_ne_zero_of_neg_two_lt_add
        (by norm_num : (-2 : ℝ) < 0 + 0) j)
    | 1 =>
      have h := coeff_jacobi_zero_zero_add_two (j + 1) j
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_jacobi_le _ _ _).trans_lt (by omega)),
        mul_zero] at h
      have hne : (j : ℝ) * (j + 1) - ((j + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) + 1) ≠ 0 := by
        push_cast
        nlinarith
      simp [(mul_eq_zero.1 h.symm).resolve_left hne]
    | d + 2 =>
      have h := coeff_jacobi_zero_zero_add_two (j + (d + 2)) j
      have h1 : ((j : ℝ) + 2) * (j + 1) ≠ 0 := by positivity
      have h2 : (j : ℝ) * (j + 1) - ((j + (d + 2) : ℕ) : ℝ) * ((j + (d + 2) : ℕ) + 1) ≠ 0 := by
        push_cast
        nlinarith
      have hd := ih d (by omega) (j := j + 2) (by omega)
      rw [show j + 2 + d = j + (d + 2) by ring] at hd
      rw [show Even (d + 2) ↔ Even d by simp [Nat.even_add], ← hd]
      constructor
      · intro hj0 hj2
        rw [hj2, mul_zero] at h
        exact hj0 ((mul_eq_zero.1 h.symm).resolve_left h2)
      · intro hj2 hj0
        rw [hj0, mul_zero] at h
        exact hj2 ((mul_eq_zero.1 h).resolve_left h1)

/-- The coefficient of `yʲ` in `Pₙ(y)` vanishes when `n + j` is odd. -/
private lemma coeff_jacobi_zero_zero_eq_zero {n j : ℕ} (h : Odd (n + j)) :
    (jacobi (0 : ℝ) 0 n).coeff j = 0 := by
  by_cases hj : j ≤ n
  · by_contra hne
    have := (coeff_jacobi_zero_zero_ne_zero_iff hj).1 hne
    rw [Nat.even_iff] at this
    rw [Nat.odd_iff] at h
    omega
  · exact coeff_eq_zero_of_natDegree_lt ((natDegree_jacobi_le _ _ _).trans_lt (by omega))

/-! ### Lamé polynomials of types `u` and `s` as polynomials in `sn` -/

/-- The polynomial `X^s P(X²)`, so that `sn^s P(sn²)` is its value at `sn`. -/
private def lameSnPoly (s : Bool) (P : ℝ[X]) : ℝ[X] :=
  X ^ s.toNat * expand ℝ 2 P

/-- `sn^s P(sn²) = (X^s P(X²))(sn)`. -/
private lemma lameTypeFactor_mul_eval_eq (k : ℝ) (s : Bool) (P : ℝ[X]) (z : ℝ) :
    lameTypeFactor k s false false z * P.eval (jacobiSn k z ^ 2) =
      (lameSnPoly s P).eval (jacobiSn k z) := by
  cases s <;> simp [lameTypeFactor_def, lameSnPoly, expand_eval]

/-- A nonzero coefficient of `X^s P(X²)` has an index `j ≤ 2 deg P + s` of the parity of `s`. -/
private lemma le_and_even_of_coeff_lameSnPoly_ne_zero {s : Bool} {P : ℝ[X]} {j : ℕ}
    (hj : (lameSnPoly s P).coeff j ≠ 0) :
    j ≤ 2 * P.natDegree + s.toNat ∧ Even (2 * P.natDegree + s.toNat - j) := by
  have hle : j ≤ 2 * P.natDegree + s.toNat := by
    refine (le_natDegree_of_ne_zero hj).trans (natDegree_mul_le.trans ?_)
    rw [natDegree_X_pow, natDegree_expand]
    omega
  refine ⟨hle, ?_⟩
  rw [lameSnPoly, coeff_X_pow_mul', coeff_expand two_pos] at hj
  split_ifs at hj with h1 h2
  · rw [Nat.even_iff]
    omega
  · exact absurd rfl hj
  · exact absurd rfl hj

/-! ### Solutions of Lamé's equation that are polynomials in `sn` -/

variable {n : ℕ} {h : ℝ}

/-- If `A(sn)` solves Lamé's equation with eigenvalue `h`, then `L A = −h A`. -/
private lemma lameSnOperator_eq_of_isHillSolution (hk : k ^ 2 < 1) {A : ℝ[X]}
    (hA : IsHillSolution (lamePotential n k) h (fun z ↦ ((A.eval (jacobiSn k z) : ℝ) : ℂ))) :
    lameSnOperator n k A = -(C h * A) := by
  have heq := ((isHillSolution_ofReal_iff h fun z ↦ A.eval (jacobiSn k z)).1 hA).2
  have hd : deriv (fun x ↦ A.eval (jacobiSn k x)) =
      fun x ↦ (derivative A).eval (jacobiSn k x) * (jacobiCn k x * jacobiDn k x) :=
    funext fun x ↦ (hasDerivAt_eval_jacobiSn hk A x).deriv
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_eval_jacobiSn hk fun x _ ↦ ?_)
  have hx := heq x
  rw [hd, (hasDerivAt_eval_jacobiSn_deriv hk n A x).deriv, lamePotential_def] at hx
  simp only [eval_add, eval_mul, eval_C]
  linear_combination hx

/-- If `L A = −h A`, then `A(sn)` solves Lamé's equation with eigenvalue `h`. -/
private lemma isHillSolution_of_lameSnOperator_eq (hk : k ^ 2 < 1) {A : ℝ[X]}
    (hA : lameSnOperator n k A = -(C h * A)) :
    IsHillSolution (lamePotential n k) h (fun z ↦ ((A.eval (jacobiSn k z) : ℝ) : ℂ)) :=
  isHillSolution_of_hasDerivAt (continuous_lamePotential n k)
    (fun x ↦ (hasDerivAt_eval_jacobiSn hk A x).ofReal_comp)
    (fun x ↦ by
      convert (hasDerivAt_eval_jacobiSn_deriv hk n A x).ofReal_comp using 1
      rw [hA, lamePotential_def]
      simp only [eval_neg, eval_mul, eval_C]
      push_cast
      ring)

/-- The value of `A(sn)` at `0` is the constant coefficient of `A`. -/
private lemma eval_jacobiSn_zero (k : ℝ) (A : ℝ[X]) : A.eval (jacobiSn k 0) = A.coeff 0 := by
  rw [Real.jacobiSn_zero, coeff_zero_eq_eval_zero]

/-- The derivative of `A(sn)` at `0` is the linear coefficient of `A`. -/
private lemma deriv_eval_jacobiSn_zero (hk : k ^ 2 < 1) (A : ℝ[X]) :
    deriv (fun z ↦ ((A.eval (jacobiSn k z) : ℝ) : ℂ)) 0 = A.coeff 1 := by
  rw [(hasDerivAt_eval_jacobiSn hk A 0).ofReal_comp.deriv, Real.jacobiSn_zero, Real.jacobiCn_zero,
    Real.jacobiDn_zero, ← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

/-! ### The moments and the integral -/

/-- The moment `∫_{−2K}^{2K} sn^j(θ) R(sn θ) dθ`. -/
private def lameMoment (k : ℝ) (R : ℝ[X]) (j : ℕ) : ℝ :=
  ∫ θ in (-2 * legendreK k)..(2 * legendreK k), jacobiSn k θ ^ j * R.eval (jacobiSn k θ)

/-- The moments are interval integrable. -/
private lemma intervalIntegrable_pow_mul_eval (k : ℝ) (R : ℝ[X]) (j : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ jacobiSn k θ ^ j * R.eval (jacobiSn k θ))
      MeasureTheory.volume a b :=
  (((Real.continuous_jacobiSn k).pow j).mul (continuous_eval_jacobiSn k R)).intervalIntegrable _ _

/-- `∫ A(sn) R(sn)` is the combination `∑ᵢ aᵢ μᵢ` of the moments. -/
private lemma integral_eval_mul_eq_sum (k : ℝ) (A R : ℝ[X]) {N : ℕ} (hN : A.natDegree < N) :
    ∫ θ in (-2 * legendreK k)..(2 * legendreK k), A.eval (jacobiSn k θ) * R.eval (jacobiSn k θ) =
      ∑ i ∈ Finset.range N, A.coeff i * lameMoment k R i := by
  simp_rw [eval_eq_sum_range' hN, Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (intervalIntegrable_pow_mul_eval k R i _ _).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul, lameMoment]

/-- The image of `Xʲ` under Lamé's operator. -/
private lemma eval_lameSnOperator_X_pow (n : ℕ) (k : ℝ) (j : ℕ) (y : ℝ) :
    (lameSnOperator n k (X ^ j)).eval y =
      j * (j - 1) * y ^ (j - 2) - (1 + k ^ 2) * j ^ 2 * y ^ j +
        k ^ 2 * (j * (j + 1) - n * (n + 1)) * y ^ (j + 2) := by
  match j with
  | 0 =>
    simp only [lameSnOperator, pow_zero, derivative_one, derivative_zero, mul_zero,
      sub_zero, add_zero, mul_one, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    push_cast
    ring
  | 1 =>
    simp only [lameSnOperator, pow_one, derivative_X, derivative_one, mul_zero, mul_one,
      eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero]
    push_cast
    ring
  | j + 2 =>
    simp [lameSnOperator]
    ring

/-- The **moment recurrence**: since `L` is symmetric and `L R = −h R`,
`j(j − 1) μ_{j−2} − (1 + k²) j² μ_j + k² (j(j + 1) − n(n + 1)) μ_{j+2} = −h μ_j`. -/
private lemma lameMoment_rec (hk : k ^ 2 < 1) {R : ℝ[X]} (hR : lameSnOperator n k R = -(C h * R))
    (j : ℕ) :
    j * (j - 1) * lameMoment k R (j - 2) - (1 + k ^ 2) * j ^ 2 * lameMoment k R j +
        k ^ 2 * (j * (j + 1) - n * (n + 1)) * lameMoment k R (j + 2) =
      -h * lameMoment k R j := by
  have h1 := integral_lameSnOperator_mul hk n (X ^ j) R
  simp_rw [eval_lameSnOperator_X_pow, hR, eval_neg, eval_mul, eval_C, eval_pow, eval_X] at h1
  have hi (j) := intervalIntegrable_pow_mul_eval k R j (-2 * legendreK k) (2 * legendreK k)
  have e1 : ∀ θ, ((j : ℝ) * (j - 1) * jacobiSn k θ ^ (j - 2) -
      (1 + k ^ 2) * j ^ 2 * jacobiSn k θ ^ j +
        k ^ 2 * (j * (j + 1) - n * (n + 1)) * jacobiSn k θ ^ (j + 2)) * R.eval (jacobiSn k θ) =
      j * (j - 1) * (jacobiSn k θ ^ (j - 2) * R.eval (jacobiSn k θ)) -
        (1 + k ^ 2) * j ^ 2 * (jacobiSn k θ ^ j * R.eval (jacobiSn k θ)) +
        k ^ 2 * (j * (j + 1) - n * (n + 1)) * (jacobiSn k θ ^ (j + 2) * R.eval (jacobiSn k θ)) :=
    fun θ ↦ by ring
  have e2 : ∀ θ, jacobiSn k θ ^ j * -(h * R.eval (jacobiSn k θ)) =
      -h * (jacobiSn k θ ^ j * R.eval (jacobiSn k θ)) := fun θ ↦ by ring
  simp_rw [e1, e2] at h1
  rw [intervalIntegral.integral_add (((hi _).const_mul _).sub ((hi _).const_mul _))
      ((hi _).const_mul _), intervalIntegral.integral_sub ((hi _).const_mul _)
      ((hi _).const_mul _)] at h1
  simpa only [intervalIntegral.integral_const_mul, lameMoment] using h1

/-! ### The integral as a polynomial in `sn α` -/

/-- The polynomial `∑ⱼ pⱼ kʲ μⱼ Xʲ`, with `pⱼ` the coefficients of `Pₙ` and `μⱼ` the moments, whose
value at `sn α` is `∫ Pₙ(k sn α sn θ) R(sn θ) dθ`. -/
private def lameKernelPoly (n : ℕ) (k : ℝ) (R : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j ((jacobi (0 : ℝ) 0 n).coeff j * k ^ j * lameMoment k R j)

/-- The coefficients of `lameKernelPoly`. -/
private lemma coeff_lameKernelPoly (n : ℕ) (k : ℝ) (R : ℝ[X]) (i : ℕ) :
    (lameKernelPoly n k R).coeff i = (jacobi (0 : ℝ) 0 n).coeff i * k ^ i * lameMoment k R i := by
  rw [lameKernelPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_jacobi_le _ _ _).trans_lt (by omega)),
      zero_mul, zero_mul]

/-- The integral `∫_{−2K}^{2K} Pₙ(k sn α sn θ) R(sn θ) dθ` is the value of `lameKernelPoly` at
`sn α`. -/
private lemma integral_aeval_shiftedLegendre_mul (n : ℕ) (k : ℝ) (R : ℝ[X]) (α : ℝ) :
    ∫ θ in (-2 * legendreK k)..(2 * legendreK k),
        aeval ((1 - k * jacobiSn k α * jacobiSn k θ) / 2) (shiftedLegendre n) *
          R.eval (jacobiSn k θ) =
      (lameKernelPoly n k R).eval (jacobiSn k α) := by
  simp_rw [aeval_shiftedLegendre,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_jacobi_le _ _ n)), Finset.sum_mul]
  have := Real.continuous_jacobiSn k
  have := continuous_eval_jacobiSn k R
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _,
    lameKernelPoly, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_monomial, lameMoment, mul_right_comm, ← intervalIntegral.integral_const_mul]
  congr 1 with θ
  ring

/-- The integral solves Lamé's equation: `L Q = −h Q` for `Q = lameKernelPoly n k R`, from the
recurrences of the Legendre coefficients and of the moments. -/
private lemma lameSnOperator_lameKernelPoly (hk : k ^ 2 < 1) {R : ℝ[X]}
    (hR : lameSnOperator n k R = -(C h * R)) :
    lameSnOperator n k (lameKernelPoly n k R) = -(C h * lameKernelPoly n k R) := by
  have hμ := lameMoment_rec hk hR
  have hL := coeff_jacobi_zero_zero_add_two n
  ext i
  simp only [lameSnOperator, coeff_add, coeff_sub, coeff_neg, coeff_C_mul,
    coeff_derivative_derivative, coeff_X_mul_derivative, coeff_X_sq_mul_derivative_derivative]
  match i with
  | 0 =>
    simp only [coeff_X_sq_mul_of_lt _ (by norm_num : 0 < 2), coeff_lameKernelPoly]
    have h0 := hμ 0
    have l0 := hL 0
    push_cast at h0 l0 ⊢
    linear_combination k ^ 2 * lameMoment k R 2 * l0 + (jacobi (0 : ℝ) 0 n).coeff 0 * h0
  | 1 =>
    simp only [coeff_X_sq_mul_of_lt _ (by norm_num : 1 < 2), coeff_lameKernelPoly]
    have h1 := hμ 1
    have l1 := hL 1
    push_cast at h1 l1 ⊢
    linear_combination k ^ 3 * lameMoment k R 3 * l1 + k * (jacobi (0 : ℝ) 0 n).coeff 1 * h1
  | m + 2 =>
    simp only [coeff_X_pow_mul, coeff_X_sq_mul_derivative_derivative, coeff_X_mul_derivative,
      coeff_lameKernelPoly]
    have hm := hμ (m + 2)
    have lm := hL m
    have lm2 := hL (m + 2)
    simp only [Nat.add_sub_cancel] at hm
    push_cast at hm lm lm2 ⊢
    linear_combination k ^ (m + 4) * lameMoment k R (m + 4) * lm2 -
      k ^ (m + 2) * lameMoment k R m * lm + k ^ (m + 2) * (jacobi (0 : ℝ) 0 n).coeff (m + 2) * hm

/-- `Q ≠ 0`: the moment `∫ E²` is positive and is a combination of moments `μⱼ` whose Legendre
coefficients `pⱼ` do not vanish. -/
private lemma lameKernelPoly_ne_zero {n : ℕ} {s : Bool} {P : ℝ[X]} (hk0 : k ≠ 0) (hk : k ^ 2 < 1)
    (hn : 2 * P.natDegree + s.toNat = n) (hR0 : lameSnPoly s P ≠ 0) :
    lameKernelPoly n k (lameSnPoly s P) ≠ 0 := by
  set R := lameSnPoly s P
  obtain ⟨x, hx, hRx⟩ : ∃ x ∈ Ioo 0 (legendreK k), R.eval (jacobiSn k x) ≠ 0 := by
    by_contra! H
    exact hR0 (eq_zero_of_eval_jacobiSn hk H)
  have hK := Real.legendreK_pos hk
  have hpos : 0 < ∫ θ in (-2 * legendreK k)..(2 * legendreK k),
      R.eval (jacobiSn k θ) * R.eval (jacobiSn k θ) :=
    intervalIntegral.integral_pos (by linarith)
      ((continuous_eval_jacobiSn k R).mul (continuous_eval_jacobiSn k R)).continuousOn
      (fun _ _ ↦ mul_self_nonneg _)
      ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, mul_self_pos.2 hRx⟩
  rw [integral_eval_mul_eq_sum k R R (Nat.lt_succ_self _)] at hpos
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  obtain ⟨hjn, hev⟩ := le_and_even_of_coeff_lameSnPoly_ne_zero (left_ne_zero_of_mul hj)
  rw [hn] at hjn hev
  intro hQ
  have hc := coeff_lameKernelPoly n k R j
  rw [hQ, coeff_zero] at hc
  exact mul_ne_zero (mul_ne_zero ((coeff_jacobi_zero_zero_ne_zero_iff hjn).2 hev)
    (pow_ne_zero _ hk0)) (right_ne_zero_of_mul hj) hc.symm

/-- The polynomials `X^s P(X²)` and `lameKernelPoly` have the parity of `n = 2 deg P + s`, so the
Wronskian `R(0) Q'(0) − R'(0) Q(0)` of their values at `sn` vanishes at `0`. -/
private lemma coeff_lameSnPoly_mul_coeff_lameKernelPoly_sub {n : ℕ} {s : Bool} {P : ℝ[X]}
    (hn : 2 * P.natDegree + s.toNat = n) :
    (lameSnPoly s P).coeff 0 * (lameKernelPoly n k (lameSnPoly s P)).coeff 1 -
      (lameSnPoly s P).coeff 1 * (lameKernelPoly n k (lameSnPoly s P)).coeff 0 = 0 := by
  have hR (j : ℕ) (hj : Odd (s.toNat + j)) : (lameSnPoly s P).coeff j = 0 := by
    by_contra hne
    obtain ⟨hjn, hev⟩ := le_and_even_of_coeff_lameSnPoly_ne_zero hne
    rw [Nat.even_iff] at hev
    rw [Nat.odd_iff] at hj
    omega
  have hQ (j : ℕ) (hj : Odd (s.toNat + j)) :
      (lameKernelPoly n k (lameSnPoly s P)).coeff j = 0 := by
    rw [coeff_lameKernelPoly, coeff_jacobi_zero_zero_eq_zero (by
      rw [Nat.odd_iff] at hj ⊢
      omega), zero_mul, zero_mul]
  cases s
  · rw [hR 1 (by decide), hQ 1 (by decide)]
    ring
  · rw [hR 0 (by decide), hQ 0 (by decide)]
    ring

end Helpers

/-! ### Whittaker's integral equation -/

/-- **Whittaker's integral equation** (Whittaker–Watson §23.6, pp. 564–566; DLMF §29.8): for
`0 < |k| < 1` and a Lamé polynomial `E = sn^s P(sn²)` of order `n` of type `u` (`s = false`, `n`
even) or `s` (`s = true`, `n` odd), there is `c ≠ 0` with
`c E(α) = ∫_{−2K}^{2K} Pₙ(k sn α sn θ) E(θ) dθ` for all real `α`, where
`Pₙ(y) = P*ₙ((1 − y)/2)` is the Legendre polynomial. -/
theorem lame_integral_equation {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {n : ℕ} {h : ℝ} {s : Bool}
    {P : ℝ[X]} (hP : IsLamePolynomial n k h s false false P) :
    let E : ℝ → ℝ := fun z ↦ lameTypeFactor k s false false z * P.eval (jacobiSn k z ^ 2)
    ∃ c : ℝ, c ≠ 0 ∧ ∀ α : ℝ, c * E α =
      ∫ θ in (-2 * legendreK k)..(2 * legendreK k),
        aeval ((1 - k * jacobiSn k α * jacobiSn k θ) / 2) (shiftedLegendre n) * E θ := by
  intro E
  set R := lameSnPoly s P
  set Q := lameKernelPoly n k R
  have hE (z : ℝ) : E z = R.eval (jacobiSn k z) := lameTypeFactor_mul_eval_eq k s P z
  have hn : 2 * P.natDegree + s.toNat = n := by
    simpa [lameTypeDegree_def] using hP.two_mul_natDegree_add_lameTypeDegree
  have hEsol : IsHillSolution (lamePotential n k) h
      (fun z ↦ ((R.eval (jacobiSn k z) : ℝ) : ℂ)) := by
    simpa only [lameTypeFactor_mul_eval_eq] using hP.isHillSolution
  have hMR := lameSnOperator_eq_of_isHillSolution hk hEsol
  have hF := isHillSolution_of_lameSnOperator_eq hk (lameSnOperator_lameKernelPoly hk hMR)
  have hR0 : R ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero)
    ((expand_eq_zero two_pos).not.2 hP.ne_zero)
  have hQ0 : Q ≠ 0 := lameKernelPoly_ne_zero hk0 hk hn hR0
  have hEne : (fun z ↦ ((R.eval (jacobiSn k z) : ℝ) : ℂ)) ≠ 0 := fun h0 ↦
    hR0 (eq_zero_of_eval_jacobiSn hk fun x _ ↦ by
      simpa using congrFun h0 x)
  -- the Wronskian at `0` vanishes, since `E` and the integral have the parity of `n`
  have hW : ((R.eval (jacobiSn k 0) : ℝ) : ℂ) *
      deriv (fun z ↦ ((Q.eval (jacobiSn k z) : ℝ) : ℂ)) 0 -
        deriv (fun z ↦ ((R.eval (jacobiSn k z) : ℝ) : ℂ)) 0 * ((Q.eval (jacobiSn k 0) : ℝ) : ℂ) =
          0 := by
    rw [deriv_eval_jacobiSn_zero hk, deriv_eval_jacobiSn_zero hk, eval_jacobiSn_zero,
      eval_jacobiSn_zero]
    exact_mod_cast coeff_lameSnPoly_mul_coeff_lameKernelPoly_sub hn
  obtain ⟨c, hc⟩ := hEsol.exists_eq_smul_of_wronskian_eq_zero (continuous_lamePotential n k) hF
    hEne hW
  have hFα (α : ℝ) : Q.eval (jacobiSn k α) = c.re * R.eval (jacobiSn k α) := by
    simpa using congrArg Complex.re (congrFun hc α)
  refine ⟨c.re, fun h0 ↦ hQ0 (eq_zero_of_eval_jacobiSn hk fun x _ ↦ by rw [hFα, h0, zero_mul]),
    fun α ↦ ?_⟩
  simp_rw [hE]
  rw [integral_aeval_shiftedLegendre_mul, hFα]

end TauCeti
