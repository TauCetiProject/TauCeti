/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import TauCeti.Algebra.Polynomial.Sequence
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.RingTheory.Polynomial.Chebyshev.HalfAngle
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.LinearMap
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# The tridiagonal matrices of the Lamé polynomials of types `s` and `c`

For real `ν` and modulus `k`, let (DLMF 29.3.13–29.3.16)

* `α_p = ½(ν − 2p − 2)(ν + 2p + 3)k²`,
* `β₀ = 2 − k² ± ½ν(ν + 1)k²` and `β_p = (2p + 1)²(2 − k²)` for `p ≥ 1`,
* `γ_p = ½(ν − 2p + 1)(ν + 2p)k²`,

with the sign `+` for type `s` and `−` for type `c`, and let `M` be the `(n + 1) × (n + 1)`
tridiagonal matrix with diagonal `β₀, …, β_n`, entries `α₀, …, α_{n−1}` above it and
`γ₁, …, γ_n` below it. These are the coefficients of the three-term recurrences of the Fourier
coefficients of the Lamé functions `Ec^{2m+1}_ν` and `Es^{2m+1}_ν` in the angle
`φ = π/2 − am z`, with the spectral parameter `H = 2h − ν(ν + 1)k²` (DLMF 29.3.9, 29.6.2).

For `ν = 2n + 1` the entry `γ_{n+1}` vanishes, the recurrence terminates, and `M` is the matrix of
the eigenvalue problem of the Lamé polynomials of order `2n + 1` and type `s`, `sn P(sn²)`, or
type `c`, `cn P(sn²)` (DLMF §29.15(i), 29.15.8–29.15.17). Concretely, for `k ≠ 0` and `k² < 1`:

* the eigenvalues of `M` are the `n + 1` simple real numbers `2h − (2n + 1)(2n + 2)k²`, where `h`
  runs over the eigenvalues of the Lamé polynomials of the type and order `2n + 1` (DLMF 29.15.12,
  29.15.17);
* an eigenvector `(A₁, A₃, …, A_{2n+1})` of `M` gives the Lamé polynomial
  `sn P(sn²) = Σ_{p=0}^{n} A_{2p+1} T_{2p+1}(sn z) = Σ_{p=0}^{n} A_{2p+1} cos (2p + 1)φ` of type
  `s`, or `cn P(sn²) = cn z Σ_{p=0}^{n} A_{2p+1} U_{2p}(sn z) = Σ_{p=0}^{n} A_{2p+1} sin (2p + 1)φ`
  of type `c` (DLMF 29.15.8, 29.15.13, 29.15.44, 29.15.45).

The type is encoded by a boolean `c`: `c = false` is type `s` and `c = true` is type `c`, so that
the Lamé polynomial has the type factor `sn^{1-c} cn^c`.

## Main definitions

* `TauCeti.lameOddAlpha`, `TauCeti.lameOddBeta`, `TauCeti.lameOddGamma`: the coefficients `α_p`,
  `β_p`, `γ_p` of DLMF 29.3.13–29.3.16.
* `TauCeti.lameOddMatrix ν k c n`: the tridiagonal matrix `M` of type `s` (`c = false`) or `c`
  (`c = true`).

## Main results

* `TauCeti.lamePolynomialOperator_chebyshevU_comp`: in the variable `ξ = sn²`, the operator
  `2L − ν(ν + 1)k²` of type `s` or `c` acts on `(U_q ∓ U_{q−1})(2ξ − 1)`, which is
  `cos (2q + 1)φ / cos φ` or `sin (2q + 1)φ / sin φ`, by the three-term rule with the coefficients
  `α`, `β`, `γ`.
* `TauCeti.exists_isLamePolynomial_of_lameOddMatrix_mulVec_eq_smul`: an eigenvector of
  `lameOddMatrix (2n + 1) k c n` with eigenvalue `H` gives a Lamé polynomial of type `s` or `c` and
  order `2n + 1` with eigenvalue `(H + (2n + 1)(2n + 2)k²)/2`, in Chebyshev and in Fourier form.
* `TauCeti.exists_lameOddMatrix_mulVec_eq_smul_of_isLamePolynomial`: conversely, the Fourier
  coefficients of a Lamé polynomial of type `s` or `c` and order `2n + 1` with eigenvalue `h` form
  an eigenvector with eigenvalue `2h − (2n + 1)(2n + 2)k²`.
* `TauCeti.eval_charpoly_lameOddMatrix_eq_zero_iff`: the real roots of the characteristic
  polynomial of `lameOddMatrix (2n + 1) k c n` are exactly the `2h − (2n + 1)(2n + 2)k²` for the
  eigenvalues `h` of the type.
* `TauCeti.exists_strictMono_charpoly_lameOddMatrix_eq_prod`: this characteristic polynomial is
  `∏_{m=0}^{n} (X − (2e_m − (2n + 1)(2n + 2)k²))` for the increasing enumeration `e₀ < ⋯ < e_n` of
  these eigenvalues, so its roots are real and simple.

## Implementation notes

With `y = 2ξ − 1 = cos 2φ`, the Lamé polynomials of type `s` and `c` of order `2n + 1` are
`P(ξ) = Σ A_{2p+1} V_p(y)` and `P(ξ) = Σ A_{2p+1} W_p(y)` with the Chebyshev polynomials
`V_p = U_p − U_{p−1}` and `W_p = U_p + U_{p−1}` of the third and fourth kind, since
`cos (2p + 1)φ = cos φ V_p(cos 2φ)` and `sin (2p + 1)φ = sin φ W_p(cos 2φ)`. The differential
equation of `U_p`, the formula for `(1 − y²)U_p'` and the recurrence of the `U_p` turn the action of
the operator on `V_p` and `W_p` into the three-term rule, after multiplication by `1 − y` and
`1 + y` respectively. Since `V_{−1} = V_0` and `W_{−1} = −W_0`, the coefficient `α_{−1}` moves into
`β₀` with the sign of the type. The polynomials `V_p(2ξ − 1)` (or `W_p(2ξ − 1)`) have degrees
`p = 0, 1, 2, …`, so they form a basis of the polynomials of degree at most `n`
(`Polynomial.Sequence`), and the three-term rule says that `M` is the matrix of the operator in
this basis when `γ_{n+1} = 0` (`TauCeti.map_sum_smul_eq_sum_jacobiMatrix_mulVec_smul`).

## References

* NIST *Digital Library of Mathematical Functions*, §29.3(iii), 29.3.9 and 29.3.13–29.3.16, and
  §29.15(i), 29.15.8–29.15.17, 29.15.44–29.15.45, <https://dlmf.nist.gov/29.15>.
* E. T. Whittaker and G. N. Watson, *A Course of Modern Analysis*, 4th ed., §23.41.
* The coefficient formulas follow B. Braams, `lean-DLMF`, `DLMF/Lame/Basic/RecurrenceData.lean`
  (`LameRecurrence.A1`, `LameRecurrence.B1`), <https://github.com/bjbraams/lean-DLMF>.
-/

public section

noncomputable section

open Polynomial
open Polynomial.Chebyshev (T U)
open scoped Matrix Real

namespace TauCeti

open TauCeti.Real (jacobiSn jacobiCn jacobiAm)

/-! ### The coefficients and the matrix -/

/-- The coefficient `α_p = ½(ν − 2p − 2)(ν + 2p + 3)k²` of DLMF 29.3.14 and 29.3.16, for the Lamé
functions of types `s` and `c`. -/
def lameOddAlpha (ν k : ℝ) (p : ℕ) : ℝ :=
  (ν - 2 * p - 2) * (ν + 2 * p + 3) * k ^ 2 / 2

/-- The coefficient `β_p` of DLMF 29.3.13 (type `s`, `c = false`) and 29.3.15 (type `c`,
`c = true`): `2 − k² + ½ν(ν + 1)k²` for type `s` and `2 − k² − ½ν(ν + 1)k²` for type `c` when
`p = 0`, and `(2p + 1)²(2 − k²)` for `p ≥ 1`. -/
def lameOddBeta (ν k : ℝ) (c : Bool) (p : ℕ) : ℝ :=
  if p = 0 then 2 - k ^ 2 - (if c then 1 else -1) * (ν * (ν + 1) * k ^ 2 / 2)
  else (2 * p + 1) ^ 2 * (2 - k ^ 2)

/-- The coefficient `γ_p = ½(ν − 2p + 1)(ν + 2p)k²` of DLMF 29.3.14 and 29.3.16, for the Lamé
functions of types `s` and `c`. -/
def lameOddGamma (ν k : ℝ) (p : ℕ) : ℝ :=
  (ν - 2 * p + 1) * (ν + 2 * p) * k ^ 2 / 2

/-- The `(n + 1) × (n + 1)` tridiagonal matrix of the Lamé functions of type `s` (`c = false`) or
`c` (`c = true`), with diagonal `β₀, …, β_n`, entries `α₀, …, α_{n−1}` above the diagonal and
`γ₁, …, γ_n` below it (DLMF §29.15(i)). -/
def lameOddMatrix (ν k : ℝ) (c : Bool) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  jacobiMatrix (lameOddAlpha ν k) (lameOddBeta ν k c) (lameOddGamma ν k) (n + 1)

theorem lameOddAlpha_def (ν k : ℝ) (p : ℕ) :
    lameOddAlpha ν k p = (ν - 2 * p - 2) * (ν + 2 * p + 3) * k ^ 2 / 2 := (rfl)

theorem lameOddGamma_def (ν k : ℝ) (p : ℕ) :
    lameOddGamma ν k p = (ν - 2 * p + 1) * (ν + 2 * p) * k ^ 2 / 2 := (rfl)

theorem lameOddMatrix_def (ν k : ℝ) (c : Bool) (n : ℕ) :
    lameOddMatrix ν k c n =
      jacobiMatrix (lameOddAlpha ν k) (lameOddBeta ν k c) (lameOddGamma ν k) (n + 1) := (rfl)

/-- The first diagonal entry `β₀ = 2 − k² + ½ν(ν + 1)k²` of type `s` (DLMF 29.3.13). -/
@[simp]
theorem lameOddBeta_false_zero (ν k : ℝ) :
    lameOddBeta ν k false 0 = 2 - k ^ 2 + ν * (ν + 1) * k ^ 2 / 2 := by
  simp only [lameOddBeta, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The first diagonal entry `β₀ = 2 − k² − ½ν(ν + 1)k²` of type `c` (DLMF 29.3.15). -/
@[simp]
theorem lameOddBeta_true_zero (ν k : ℝ) :
    lameOddBeta ν k true 0 = 2 - k ^ 2 - ν * (ν + 1) * k ^ 2 / 2 := by
  simp only [lameOddBeta, ite_true]
  ring

/-- The diagonal entries `β_p = (2p + 1)²(2 − k²)`, `p ≥ 1`, of types `s` and `c`. -/
theorem lameOddBeta_of_ne_zero (ν k : ℝ) (c : Bool) {p : ℕ} (hp : p ≠ 0) :
    lameOddBeta ν k c p = (2 * p + 1) ^ 2 * (2 - k ^ 2) := by
  simp [lameOddBeta, hp]

/-- For `ν = 2n + 1` the coefficient `γ_{n+1}` vanishes, so the recurrence of the Fourier
coefficients of types `s` and `c` terminates at `p = n`. -/
@[simp]
theorem lameOddGamma_two_mul_add_one (k : ℝ) (n : ℕ) :
    lameOddGamma (2 * n + 1) k (n + 1) = 0 := by
  rw [lameOddGamma_def]
  push_cast
  ring

/-- The matrix of type `s` for `ν = 3` and `n = 1`. For example, at `k² = ½` it is
`[[9/2, 3/2], [5/2, 27/2]]`, with characteristic polynomial `H² − 18H + 57` and roots `9 ∓ 2√6`,
so that `h = (H + 6)/2 = 15/2 ∓ √6`. -/
theorem lameOddMatrix_three_false_one (k : ℝ) :
    lameOddMatrix 3 k false 1 = !![2 + 5 * k ^ 2, 3 * k ^ 2; 5 * k ^ 2, 9 * (2 - k ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lameOddMatrix_def, jacobiMatrix_apply, lameOddAlpha_def, lameOddGamma_def,
      lameOddBeta_of_ne_zero] <;>
    ring

/-- The matrix of type `c` for `ν = 3` and `n = 1`. For example, at `k² = ½` it is
`[[-3/2, 3/2], [5/2, 27/2]]`, with characteristic polynomial `H² − 12H − 24` and roots
`6 ∓ 2√15`, so that `h = (H + 6)/2 = 6 ∓ √15`. -/
theorem lameOddMatrix_three_true_one (k : ℝ) :
    lameOddMatrix 3 k true 1 = !![2 - 7 * k ^ 2, 3 * k ^ 2; 5 * k ^ 2, 9 * (2 - k ^ 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lameOddMatrix_def, jacobiMatrix_apply, lameOddAlpha_def, lameOddGamma_def,
      lameOddBeta_of_ne_zero] <;>
    ring

/-! ### The operator on the Chebyshev polynomials of the third and fourth kind -/

/-- The polynomial `(U_m ∓ U_{m−1})(2ξ − 1)`, with `−` for type `s` and `+` for type `c`; at
`ξ = sn²(z)` it is `cos (2m + 1)φ / cos φ` or `sin (2m + 1)φ / sin φ` with `φ = π/2 − am z`. -/
private def lameOddBasis (c : Bool) (m : ℤ) : ℝ[X] :=
  (U ℝ m + (if c then 1 else -1 : ℝ) • U ℝ (m - 1)).comp (2 * X - 1)

private theorem lameOddBasis_def (c : Bool) (m : ℤ) :
    lameOddBasis c m = (U ℝ m + (if c then 1 else -1 : ℝ) • U ℝ (m - 1)).comp (2 * X - 1) :=
  (rfl)

/-- The operator `2L − ν(ν + 1)k²` of type `s` (`c = false`) or `c` (`c = true`), whose eigenvalue
for the Lamé polynomial of eigenvalue `h` is `H = 2h − ν(ν + 1)k²`. -/
private def lameOddOperator (ν k : ℝ) (c : Bool) : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (2 : ℝ) • lamePolynomialOperator ν k (!c) c false - (ν * (ν + 1) * k ^ 2) • LinearMap.id

/-- The three-term rule of `lameOddOperator`, multiplied by `1 − y` (type `s`) or `1 + y`
(type `c`), where `y = 2ξ − 1`, and by `2`. -/
private theorem mul_lameOddOperator_lameOddBasis (ν k : ℝ) (c : Bool) (q : ℤ) :
    (X - C (if c then 0 else 1 : ℝ)) * ((2 : ℝ) • lameOddOperator ν k c (lameOddBasis c q)) =
      (X - C (if c then 0 else 1 : ℝ)) *
        (((ν - 2 * q - 1) * (ν + 2 * q + 2) * k ^ 2) • lameOddBasis c (q + 1) +
          (2 * (2 * q + 1) ^ 2 * (2 - k ^ 2)) • lameOddBasis c q +
          ((ν - 2 * q) * (ν + 2 * q + 1) * k ^ 2) • lameOddBasis c (q - 1)) := by
  -- The differential equation of `U_q` and `U_{q-1}`, the formulas for `(1 - y²) U_q'` and
  -- `(1 - y²) U_{q-1}'`, and the recurrence, all at `y = 2ξ - 1`.
  have h1 := congr(($(Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ)
    q)).comp (2 * X - 1))
  have h2 := congr(($(Chebyshev.one_sub_X_sq_mul_derivative_derivative_U_eq_poly_in_U (R := ℝ)
    (q - 1))).comp (2 * X - 1))
  have h3 := congr(($(Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) q)).comp (2 * X - 1))
  have h3T := congr(($(Chebyshev.two_mul_T_eq_U_sub_U (R := ℝ) (q - 1))).comp (2 * X - 1))
  have h4 := congr(($(Chebyshev.add_one_mul_T_eq_poly_in_U (R := ℝ) (q - 1))).comp (2 * X - 1))
  have h4T := congr(($(Chebyshev.two_mul_T_eq_U_sub_U (R := ℝ) (q - 2))).comp (2 * X - 1))
  have h5 := congr(($(Chebyshev.U_add_one ℝ q)).comp (2 * X - 1))
  have h6 := congr(($(Chebyshev.U_eq ℝ q)).comp (2 * X - 1))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id,
    mul_comp, sub_comp, one_comp, pow_comp, X_comp, intCast_comp, ofNat_comp, add_comp,
    sub_add_cancel, show q - 1 + 2 = q + 1 by ring, show q - 2 + 2 = q by ring]
    at h1 h2 h3 h3T h4 h4T h5 h6
  simp only [lameOddOperator, lameOddBasis_def, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, lamePolynomialOperator_apply, add_sub_cancel_right,
    show q - 1 - 1 = q - 2 by ring]
  push_cast [C_0] at h1 h2 h3 h3T h4 h4T h5 h6 ⊢
  cases c <;>
  simp only [Bool.false_eq_true, ite_true, ite_false, one_smul, neg_smul, Bool.not_false,
    Bool.not_true, map_zero, map_one] <;>
  simp only [smul_eq_C_mul, derivative_comp, derivative_mul, derivative_ofNat, derivative_X,
    derivative_one, add_comp, neg_comp, Bool.toNat_true, Bool.toNat_false, Nat.cast_zero,
    Nat.cast_one, lameTypeDegree_def, map_sub, map_add, map_mul, map_ofNat, map_pow, map_intCast,
    map_one, map_zero, map_neg] at h1 h2 h3 h3T h4 h4T h5 h6 ⊢ <;>
  push_cast [C_1] at h1 h2 h3 h3T h4 h4T h5 h6 ⊢
  · linear_combination
      16 * (X - 1) * (X * C k ^ 2 - 1) * h1 - 16 * (X - 1) * (X * C k ^ 2 - 1) * h2 -
        4 * (X * C k ^ 2 + C k ^ 2 - 2) * h3 + 2 * (q + 1) * (X * C k ^ 2 + C k ^ 2 - 2) * h3T +
        4 * (X * C k ^ 2 + C k ^ 2 - 2) * h4 - 2 * q * (X * C k ^ 2 + C k ^ 2 - 2) * h4T +
        (-X * C k ^ 2 * C ν ^ 2 - X * C k ^ 2 * C ν + 4 * X * C k ^ 2 * q ^ 2 +
          8 * X * C k ^ 2 * q + 4 * X * C k ^ 2 + C k ^ 2 * C ν ^ 2 + C k ^ 2 * C ν -
          4 * C k ^ 2 * q ^ 2 - 4 * C k ^ 2 * q - 4 * q - 4) * h5 -
        (-X * C k ^ 2 * C ν ^ 2 - X * C k ^ 2 * C ν + 4 * X * C k ^ 2 * q ^ 2 +
          C k ^ 2 * C ν ^ 2 + C k ^ 2 * C ν - 4 * C k ^ 2 * q ^ 2 - 4 * C k ^ 2 * q + 4 * q) * h6
  · linear_combination
      16 * X * (X * C k ^ 2 - 1) * h1 + 16 * X * (X * C k ^ 2 - 1) * h2 +
        4 * (2 - X * C k ^ 2) * h3 + 2 * (q + 1) * (X * C k ^ 2 - 2) * h3T +
        4 * (2 - X * C k ^ 2) * h4 + 2 * q * (X * C k ^ 2 - 2) * h4T +
        (-X * C k ^ 2 * C ν ^ 2 - X * C k ^ 2 * C ν + 4 * X * C k ^ 2 * q ^ 2 +
          8 * X * C k ^ 2 * q + 4 * X * C k ^ 2 - 4 * q - 4) * h5 +
        (-X * C k ^ 2 * C ν ^ 2 - X * C k ^ 2 * C ν + 4 * X * C k ^ 2 * q ^ 2 + 4 * q) * h6

/-- `mul_lameOddOperator_lameOddBasis` without the factors `1 ∓ y` and `2`. -/
private theorem lameOddOperator_lameOddBasis_intCast (ν k : ℝ) (c : Bool) (q : ℤ) :
    lameOddOperator ν k c (lameOddBasis c q) =
      ((ν - 2 * q - 1) * (ν + 2 * q + 2) * k ^ 2 / 2) • lameOddBasis c (q + 1) +
        ((2 * q + 1) ^ 2 * (2 - k ^ 2)) • lameOddBasis c q +
        ((ν - 2 * q) * (ν + 2 * q + 1) * k ^ 2 / 2) • lameOddBasis c (q - 1) := by
  refine smul_right_injective ℝ[X] (two_ne_zero (α := ℝ)) ?_
  simp only [mul_left_cancel₀ (X_sub_C_ne_zero _) (mul_lameOddOperator_lameOddBasis ν k c q)]
  module

/-- **The operator of type `s` or `c` on the Chebyshev polynomials of the third and fourth kind.**
In the variable `ξ = sn²`, with `σ = −1` for type `s` (`c = false`) and `σ = 1` for type `c`
(`c = true`), the operator `2L − ν(ν + 1)k²`, `L = lamePolynomialOperator ν k (!c) c false`, sends
`(U_q + σU_{q−1})(2ξ − 1)` to `½(ν − 2q − 1)(ν + 2q + 2)k² (U_{q+1} + σU_q)(2ξ − 1) +
(2q + 1)²(2 − k²) (U_q + σU_{q−1})(2ξ − 1) + ½(ν − 2q)(ν + 2q + 1)k² (U_{q−1} + σU_{q−2})(2ξ − 1)`.
At `ξ = sn²(z)`, `φ = π/2 − am z`, the polynomial `(U_q − U_{q−1})(2ξ − 1)` is
`cos (2q + 1)φ / cos φ` and `(U_q + U_{q−1})(2ξ − 1)` is `sin (2q + 1)φ / sin φ`, so this is the
three-term recurrence of the Fourier coefficients of Lamé's equation of these types (DLMF 29.3.13–
29.3.16). -/
theorem lamePolynomialOperator_chebyshevU_comp (ν k : ℝ) (c : Bool) (q : ℤ) :
    (2 : ℝ) • lamePolynomialOperator ν k (!c) c false
        ((U ℝ q + (if c then 1 else -1 : ℝ) • U ℝ (q - 1)).comp (2 * X - 1)) -
        (ν * (ν + 1) * k ^ 2) • (U ℝ q + (if c then 1 else -1 : ℝ) • U ℝ (q - 1)).comp (2 * X - 1) =
      ((ν - 2 * q - 1) * (ν + 2 * q + 2) * k ^ 2 / 2) •
          (U ℝ (q + 1) + (if c then 1 else -1 : ℝ) • U ℝ q).comp (2 * X - 1) +
        ((2 * q + 1) ^ 2 * (2 - k ^ 2)) •
          (U ℝ q + (if c then 1 else -1 : ℝ) • U ℝ (q - 1)).comp (2 * X - 1) +
        ((ν - 2 * q) * (ν + 2 * q + 1) * k ^ 2 / 2) •
          (U ℝ (q - 1) + (if c then 1 else -1 : ℝ) • U ℝ (q - 2)).comp (2 * X - 1) := by
  simpa only [lameOddOperator, lameOddBasis_def, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, add_sub_cancel_right, show q - 1 - 1 = q - 2 by ring]
    using lameOddOperator_lameOddBasis_intCast ν k c q

/-! ### The basis of the polynomials of degree at most `n` -/

/-- The three-term rule of `lameOddOperator` on `lameOddBasis`: the column `q` of `M`. -/
private theorem lameOddOperator_lameOddBasis (ν k : ℝ) (c : Bool) (q : ℕ) :
    lameOddOperator ν k c (lameOddBasis c q) =
      lameOddGamma ν k (q + 1) • lameOddBasis c ((q + 1 : ℕ) : ℤ) +
        lameOddBeta ν k c q • lameOddBasis c q +
        if q = 0 then 0 else lameOddAlpha ν k (q - 1) • lameOddBasis c ((q - 1 : ℕ) : ℤ) := by
  rw [lameOddOperator_lameOddBasis_intCast, lameOddGamma_def]
  rcases q with _ | q
  · -- `U_{-1} + σ U_{-2} = -σ (U_0 + σ U_{-1})`: the coefficient `α_{-1}` moves into `β₀`.
    have hB : lameOddBasis c (-1) = (-(if c then 1 else -1) : ℝ) • lameOddBasis c 0 := by
      cases c <;> simp [lameOddBasis_def, Chebyshev.U_neg_two]
    simp only [Nat.cast_zero, Int.cast_zero, zero_sub, hB, lameOddBeta, ite_true, add_zero,
      zero_add]
    module
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel,
      lameOddBeta_of_ne_zero _ _ _ (Nat.succ_ne_zero q), lameOddAlpha_def]
    push_cast
    rw [add_sub_cancel_right]
    module

/-- The polynomials `lameOddBasis c q`, of degrees `0, 1, 2, …`, as a polynomial sequence. -/
private def lameOddSeq (c : Bool) : Polynomial.Sequence ℝ where
  elems' q := lameOddBasis c q
  degree_eq' q := by
    have h : (2 * X - 1 : ℝ[X]).degree = 1 := by compute_degree!
    rw [lameOddBasis_def, degree_comp (by rw [h]; exact zero_lt_one),
      Chebyshev.degree_U_add_smul_U_sub_one, h, mul_one]

private theorem lameOddSeq_apply (c : Bool) (q : ℕ) : lameOddSeq c q = lameOddBasis c q := (rfl)

/-- A vector `A` is determined by the polynomial `Σ_{p ≤ n} A_p (U_p + σU_{p−1})(2ξ − 1)`. -/
private theorem injective_sum_smul_lameOddBasis (c : Bool) (n : ℕ) :
    Function.Injective fun A : Fin (n + 1) → ℝ ↦ ∑ i, A i • lameOddBasis c i := by
  simpa only [lameOddSeq_apply] using (lameOddSeq c).injective_sum_fin_smul
    (fun i ↦ (IsRegular.of_ne_zero (leadingCoeff_ne_zero.2 ((lameOddSeq c).ne_zero i))).right)
    (n + 1)

/-- Every polynomial of degree at most `n` is `Σ_{p ≤ n} A_p (U_p + σU_{p−1})(2ξ − 1)`. -/
private theorem exists_sum_smul_lameOddBasis_eq (c : Bool) {n : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ n) : ∃ A : Fin (n + 1) → ℝ, ∑ i, A i • lameOddBasis c i = P := by
  simpa only [lameOddSeq_apply] using (lameOddSeq c).exists_sum_fin_smul_eq
    (fun i _ ↦ isUnit_iff_ne_zero.2 (leadingCoeff_ne_zero.2 ((lameOddSeq c).ne_zero i)))
    (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP))

/-- **`M` is the matrix of `2L − ν(ν + 1)k²` in the basis `(U_p + σU_{p−1})(2ξ − 1)`**, provided
`γ_{n+1} = 0`. -/
private theorem lameOddOperator_sum_smul_lameOddBasis {ν k : ℝ} (c : Bool) {n : ℕ}
    (hγ : lameOddGamma ν k (n + 1) = 0) (A : Fin (n + 1) → ℝ) :
    lameOddOperator ν k c (∑ i, A i • lameOddBasis c i) =
      ∑ i, (lameOddMatrix ν k c n *ᵥ A) i • lameOddBasis c i := by
  rw [lameOddMatrix_def]
  exact map_sum_smul_eq_sum_jacobiMatrix_mulVec_smul _ _ _
    (v := fun j : ℕ ↦ lameOddBasis c j) (lameOddOperator_lameOddBasis ν k c) hγ A

/-! ### Chebyshev and Fourier forms -/

/-- The type factor times `(U_q + σU_{q−1})(sn²)`, in Chebyshev form and in Fourier form in
`φ = π/2 − am z` (DLMF 29.15.44–29.15.45). -/
private theorem lameTypeFactor_mul_eval_lameOddBasis (k : ℝ) (c : Bool) (q : ℕ) (z : ℝ) :
    lameTypeFactor k (!c) c false z * (lameOddBasis c q).eval (jacobiSn k z ^ 2) =
        (if c then jacobiCn k z * (U ℝ (2 * q)).eval (jacobiSn k z)
          else (T ℝ (2 * q + 1)).eval (jacobiSn k z)) ∧
      lameTypeFactor k (!c) c false z * (lameOddBasis c q).eval (jacobiSn k z ^ 2) =
        (if c then Real.sin else Real.cos) ((2 * q + 1) * (π / 2 - jacobiAm k z)) := by
  have hsn : jacobiSn k z = Real.cos (π / 2 - jacobiAm k z) := by
    rw [Real.jacobiSn_def, Real.cos_pi_div_two_sub]
  have hcn : jacobiCn k z = Real.sin (π / 2 - jacobiAm k z) := by
    rw [Real.jacobiCn_def, Real.sin_pi_div_two_sub]
  have hξ : (2 * X - 1 : ℝ[X]).eval (jacobiSn k z ^ 2) = (T ℝ 2).eval (jacobiSn k z) := by
    simp [Chebyshev.T_two]
  cases c
  · have h := congr(($(Chebyshev.T_two_mul_add_one_eq_X_mul_comp ℝ q)).eval (jacobiSn k z))
    simp only [eval_mul, eval_X, eval_comp] at h
    simp only [lameTypeFactor_def, lameOddBasis_def, Bool.not_false, ite_true, ite_false,
      Bool.false_eq_true, mul_one, eval_comp, neg_smul, one_smul, ← sub_eq_add_neg]
    rw [hξ, ← h]
    refine ⟨rfl, ?_⟩
    rw [hsn, Chebyshev.T_real_cos]
    push_cast
    ring_nf
  · have h := congr(($(Chebyshev.U_two_mul_eq_comp ℝ q)).eval (jacobiSn k z))
    simp only [eval_comp] at h
    simp only [lameTypeFactor_def, lameOddBasis_def, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true, one_mul, mul_one, eval_comp, one_smul]
    rw [hξ, ← h]
    refine ⟨rfl, ?_⟩
    rw [hsn, hcn, mul_comm, Chebyshev.U_real_cos]
    push_cast
    ring_nf

/-- The type factor times `Σ_{p ≤ n} A_p (U_p + σU_{p−1})(sn²)`, in Chebyshev form and in Fourier
form (DLMF 29.15.8, 29.15.13, 29.15.44–29.15.45). -/
private theorem lameTypeFactor_mul_eval_sum_smul_lameOddBasis (k : ℝ) (c : Bool) {n : ℕ}
    (A : Fin (n + 1) → ℝ) (z : ℝ) :
    lameTypeFactor k (!c) c false z * (∑ i, A i • lameOddBasis c i).eval (jacobiSn k z ^ 2) =
        ∑ p : Fin (n + 1), A p * (if c then jacobiCn k z * (U ℝ (2 * (p : ℕ))).eval (jacobiSn k z)
          else (T ℝ (2 * (p : ℕ) + 1)).eval (jacobiSn k z)) ∧
      lameTypeFactor k (!c) c false z * (∑ i, A i • lameOddBasis c i).eval (jacobiSn k z ^ 2) =
        ∑ p : Fin (n + 1), A p *
          (if c then Real.sin else Real.cos) ((2 * (p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (A _)]
  exact ⟨Finset.sum_congr rfl fun p _ ↦ by rw [(lameTypeFactor_mul_eval_lameOddBasis k c p z).1],
    Finset.sum_congr rfl fun p _ ↦ by rw [(lameTypeFactor_mul_eval_lameOddBasis k c p z).2]⟩

/-! ### Eigenvectors and eigenvalues of `M` -/

variable {k : ℝ}

/-- The type `(1 − c, c, 0)` has one factor. -/
private theorem lameTypeDegree_not_self_false (c : Bool) : lameTypeDegree (!c) c false = 1 := by
  cases c <;> simp [lameTypeDegree_def]

/-- **An eigenvector of `M` gives a Lamé polynomial of type `s` or `c`** (DLMF 29.15.8–29.15.17,
29.15.44–29.15.45). Let `k ≠ 0`, `k² < 1`, and let `(A₁, A₃, …, A_{2n+1})`, here
`A p = A_{2p+1}`, be a nonzero vector with `M A = H A` for `M = lameOddMatrix (2n + 1) k c n`.
Then there is a Lamé polynomial `sn^{1−c} cn^c P(sn²)` of order `2n + 1` with eigenvalue
`h = (H + (2n + 1)(2n + 2)k²)/2`, and with `φ = π/2 − am z` it is
`Σ_{p=0}^{n} A_{2p+1} T_{2p+1}(sn z) = Σ_{p=0}^{n} A_{2p+1} cos (2p + 1)φ` for type `s`
(`c = false`) and `cn z Σ_{p=0}^{n} A_{2p+1} U_{2p}(sn z) = Σ_{p=0}^{n} A_{2p+1} sin (2p + 1)φ`
for type `c` (`c = true`). -/
theorem exists_isLamePolynomial_of_lameOddMatrix_mulVec_eq_smul (hk₀ : k ≠ 0) (hk : k ^ 2 < 1)
    (c : Bool) {n : ℕ} {H : ℝ} {A : Fin (n + 1) → ℝ} (hA : A ≠ 0)
    (hMA : lameOddMatrix (2 * n + 1) k c n *ᵥ A = H • A) :
    ∃ P : ℝ[X], IsLamePolynomial (2 * n + 1) k ((H + (2 * n + 1) * (2 * n + 2) * k ^ 2) / 2)
        (!c) c false P ∧
      ∀ z, lameTypeFactor k (!c) c false z * P.eval (jacobiSn k z ^ 2) =
          ∑ p : Fin (n + 1), A p * (if c then jacobiCn k z * (U ℝ (2 * (p : ℕ))).eval (jacobiSn k z)
            else (T ℝ (2 * (p : ℕ) + 1)).eval (jacobiSn k z)) ∧
        lameTypeFactor k (!c) c false z * P.eval (jacobiSn k z ^ 2) =
          ∑ p : Fin (n + 1), A p *
            (if c then Real.sin else Real.cos) ((2 * (p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  refine ⟨∑ i, A i • lameOddBasis c i, ?_, lameTypeFactor_mul_eval_sum_smul_lameOddBasis k c A⟩
  have hP : ∑ i, A i • lameOddBasis c i ≠ 0 := fun h0 ↦ hA
    (injective_sum_smul_lameOddBasis c n (h0.trans (by simp)))
  have hE := lameOddOperator_sum_smul_lameOddBasis c (lameOddGamma_two_mul_add_one k n) A
  simp only [hMA, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, lameOddOperator,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hE
  rw [isLamePolynomial_iff_hasEigenvector hk₀ hk, Module.End.hasEigenvector_iff]
  refine ⟨Module.End.mem_eigenspace_iff.2 ?_, hP⟩
  push_cast
  rw [div_eq_inv_mul, ← smul_smul, add_smul, ← hE]
  module

/-- For `k² ≥ 1`, where `sn`, `cn` are the junk values `sin`, `cos`, there is no Lamé polynomial
of positive order without the factor `dn`: in `ξ = sin²`, the equation would make the polynomial
`ν(ν + 1)k² ξ P`, of degree `deg P + 1`, a combination of `P` and its derivatives. -/
private theorem not_isLamePolynomial_of_one_le_sq (hk : 1 ≤ k ^ 2) {n : ℕ} (hn : n ≠ 0) {h : ℝ}
    {s c : Bool} {P : ℝ[X]} : ¬IsLamePolynomial n k h s c false P := by
  intro hP
  have hsn : jacobiSn k = jacobiSn 0 := by
    ext z; simp [Real.jacobiSn_def, Real.jacobiAm_of_one_le_sq hk]
  have hcn : jacobiCn k = jacobiCn 0 := by
    ext z; simp [Real.jacobiCn_def, Real.jacobiAm_of_one_le_sq hk]
  have hF : lameTypeFactor k s c false = lameTypeFactor 0 s c false := by
    ext z; simp [lameTypeFactor_def, hsn, hcn]
  set E := h • P - lamePolynomialOperator 0 0 s c false P - C (n * (n + 1) * k ^ 2) * (X * P)
  have hE : E = 0 := by
    refine eq_zero_of_infinite_isRoot E
      (Set.infinite_of_injOn_mapsTo (s := Set.Ioo 0 (Real.legendreK 0))
        ((Real.strictMonoOn_jacobiSn_sq (k := 0) (by norm_num)).injOn.mono Set.Ioo_subset_Icc_self)
        (fun z hz ↦ ?_) (Set.Ioo_infinite (Real.legendreK_pos (by norm_num))))
    have h1 :=
      lame_jacobi_form_eq_lameTypeFactor_mul_eval (k := 0) (by norm_num) 0 h s c false P z
    have h2 := ((isHillSolution_ofReal_iff h _).1 hP.isHillSolution).2 z
    simp only [lamePotential_def, hF, hsn] at h1 h2
    refine (mul_eq_zero.1 ?_).resolve_left
      (lameTypeFactor_pos (k := 0) (by norm_num) s c false hz).ne'
    simp only [E, eval_sub, eval_smul, eval_mul, eval_C, eval_X, smul_eq_mul] at h1 ⊢
    linear_combination h2 - h1
  have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (P.natDegree + 1)) hE
  simp only [E, coeff_sub, smul_eq_C_mul, coeff_C_mul, coeff_X_mul, coeff_zero,
    coeff_succ_lamePolynomialOperator, coeff_natDegree,
    coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree + 2)] at hc
  have : (n : ℝ) * (n + 1) * k ^ 2 * P.leadingCoeff = 0 := by linear_combination -hc
  simp only [mul_eq_zero, leadingCoeff_eq_zero] at this
  rcases this with ((h0 | h0) | h0) | h0
  · exact hn (by exact_mod_cast h0)
  · linarith [n.cast_nonneg (α := ℝ)]
  · nlinarith
  · exact hP.ne_zero h0

/-- **A Lamé polynomial of type `s` or `c` gives an eigenvector of `M`** (DLMF 29.15.8–29.15.17,
29.15.44–29.15.45), the converse of `exists_isLamePolynomial_of_lameOddMatrix_mulVec_eq_smul`. Let
`sn^{1−c} cn^c P(sn²)` be a Lamé polynomial of order `2n + 1` with eigenvalue `h` (there is none
for `k² ≥ 1`, where `sn`, `cn` are the junk values `sin`, `cos`). Then there is a nonzero vector
`(A₁, A₃, …, A_{2n+1})`, here `A p = A_{2p+1}`, with `M A = (2h − (2n + 1)(2n + 2)k²) A` for
`M = lameOddMatrix (2n + 1) k c n`, whose entries are the Fourier coefficients of the Lamé
polynomial: with `φ = π/2 − am z`, it is
`Σ_{p=0}^{n} A_{2p+1} T_{2p+1}(sn z) = Σ_{p=0}^{n} A_{2p+1} cos (2p + 1)φ` for type `s`
(`c = false`) and `cn z Σ_{p=0}^{n} A_{2p+1} U_{2p}(sn z) = Σ_{p=0}^{n} A_{2p+1} sin (2p + 1)φ`
for type `c` (`c = true`). -/
theorem exists_lameOddMatrix_mulVec_eq_smul_of_isLamePolynomial (c : Bool) {n : ℕ} {h : ℝ}
    {P : ℝ[X]} (hP : IsLamePolynomial (2 * n + 1) k h (!c) c false P) :
    ∃ A : Fin (n + 1) → ℝ, A ≠ 0 ∧
      lameOddMatrix (2 * n + 1) k c n *ᵥ A = (2 * h - (2 * n + 1) * (2 * n + 2) * k ^ 2) • A ∧
      ∀ z, lameTypeFactor k (!c) c false z * P.eval (jacobiSn k z ^ 2) =
          ∑ p : Fin (n + 1), A p * (if c then jacobiCn k z * (U ℝ (2 * (p : ℕ))).eval (jacobiSn k z)
            else (T ℝ (2 * (p : ℕ) + 1)).eval (jacobiSn k z)) ∧
        lameTypeFactor k (!c) c false z * P.eval (jacobiSn k z ^ 2) =
          ∑ p : Fin (n + 1), A p *
            (if c then Real.sin else Real.cos) ((2 * (p : ℕ) + 1) * (π / 2 - jacobiAm k z)) := by
  obtain hk | hk := lt_or_ge (k ^ 2) 1
  swap
  · exact absurd hP (not_isLamePolynomial_of_one_le_sq hk (by omega))
  have hdeg : P.natDegree ≤ n := by
    have := hP.two_mul_natDegree_add_lameTypeDegree
    rw [lameTypeDegree_not_self_false] at this
    omega
  obtain ⟨A, rfl⟩ := exists_sum_smul_lameOddBasis_eq c hdeg
  refine ⟨A, fun h0 ↦ hP.ne_zero (by simp [h0]), injective_sum_smul_lameOddBasis c n ?_,
    lameTypeFactor_mul_eval_sum_smul_lameOddBasis k c A⟩
  have hL := Module.End.mem_eigenspace_iff.1 ((isLamePolynomial_iff hk).1 hP).2.1
  simp only [← lameOddOperator_sum_smul_lameOddBasis c (lameOddGamma_two_mul_add_one k n),
    lameOddOperator, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply,
    smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
  push_cast at hL
  rw [hL]
  module

/-- **The eigenvalues of `M` are the Lamé eigenvalues of type `s` or `c`** (DLMF 29.15.12,
29.15.17): for `k ≠ 0` and `k² < 1`, a real `H` is a root of the characteristic polynomial of
`lameOddMatrix (2n + 1) k c n` exactly when `(H + (2n + 1)(2n + 2)k²)/2` is the eigenvalue of a Lamé
polynomial of order `2n + 1` and type `s` (`c = false`) or `c` (`c = true`). -/
theorem eval_charpoly_lameOddMatrix_eq_zero_iff (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (c : Bool) (n : ℕ)
    (H : ℝ) :
    (lameOddMatrix (2 * n + 1) k c n).charpoly.eval H = 0 ↔
      ∃ P, IsLamePolynomial (2 * n + 1) k ((H + (2 * n + 1) * (2 * n + 2) * k ^ 2) / 2)
        (!c) c false P := by
  rw [← IsRoot.def, Matrix.isRoot_charpoly_iff_exists_mulVec_eq_smul]
  constructor
  · rintro ⟨A, hA, hMA⟩
    obtain ⟨P, hP, -⟩ := exists_isLamePolynomial_of_lameOddMatrix_mulVec_eq_smul hk₀ hk c hA hMA
    exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    obtain ⟨A, hA, hMA, -⟩ := exists_lameOddMatrix_mulVec_eq_smul_of_isLamePolynomial c hP
    refine ⟨A, hA, hMA.trans ?_⟩
    congr 1
    ring

/-- **The characteristic polynomial of `M`** (DLMF 29.15.12, 29.15.17): for `k ≠ 0` and `k² < 1`,
if `e₀ < ⋯ < e_n` are the eigenvalues of the Lamé polynomials of order `2n + 1` and type `s`
(`c = false`) or `c` (`c = true`), then the characteristic polynomial of
`lameOddMatrix (2n + 1) k c n` is `∏_{m=0}^{n} (X − H_m)` with `H_m = 2e_m − (2n + 1)(2n + 2)k²`.
In particular its roots are real and simple. -/
theorem exists_strictMono_charpoly_lameOddMatrix_eq_prod (hk₀ : k ≠ 0) (hk : k ^ 2 < 1) (c : Bool)
    (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      Set.range e = {h : ℝ | ∃ P, IsLamePolynomial (2 * n + 1) k h (!c) c false P} ∧
      (lameOddMatrix (2 * n + 1) k c n).charpoly =
        ∏ m, (X - C (2 * e m - (2 * n + 1) * (2 * n + 2) * k ^ 2)) := by
  obtain ⟨e, he, hrange⟩ := exists_strictMono_range_eq_setOf_isLamePolynomial hk₀ hk
    (s := !c) (c := c) (d := false) (n := 2 * n + 1) (m := n)
    (by rw [lameTypeDegree_not_self_false])
  refine ⟨e, he, hrange, ?_⟩
  -- A monic polynomial of degree `n + 1` with `n + 1` distinct roots `H_m` is `∏ (X - H_m)`.
  refine eq_prod_X_sub_C_of_monic_of_isRoot (Matrix.charpoly_monic _)
    (by simp [Matrix.charpoly_natDegree_eq_dim])
    (fun i _ j _ hij ↦ he.injective (by simpa using hij)) fun m _ ↦ ?_
  rw [IsRoot.def, eval_charpoly_lameOddMatrix_eq_zero_iff hk₀ hk,
    show (2 * e m - (2 * n + 1) * (2 * n + 2) * k ^ 2 + (2 * n + 1) * (2 * n + 2) * k ^ 2) / 2 =
      e m by ring]
  exact hrange.subset (Set.mem_range_self m)

end TauCeti
