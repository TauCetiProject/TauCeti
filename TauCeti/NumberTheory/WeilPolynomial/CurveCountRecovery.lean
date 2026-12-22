/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilPolynomial.PointCount
public import TauCeti.NumberTheory.WeilPolynomial.Symmetric
import TauCeti.Algebra.Regular.NatCast
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Recovery of a symmetric polynomial from its first `g` curve counts

A `q`-symmetric polynomial of genus `g` has degree `2 g`, and its coefficients below the middle
degree are determined by those above it. So for `0 < q` a monic one is determined by the `g`
coefficients below the leading one (`TauCeti.IsWeilSymmetric.eq_of_coeff_two_mul_sub_eq`). By
Newton's identities these are determined by the first `g` power sums of the roots, that is by the
first `g` virtual curve counts `N_r = q ^ r + 1 - ∑ α ^ r`. No bound on the absolute values of the
roots is assumed.

## Main results

* `TauCeti.coeff_reverse_eq_of_weilPowerSum_eq`: when `k!` is not a zero divisor, the first `k`
  power sums of a monic polynomial determine the first `k` coefficients of its reverse.
* `TauCeti.IsWeilSymmetric.eq_of_virtualCurveCount_eq`: for `0 < q`, a monic `q`-symmetric
  polynomial of genus `g` is determined by `N_1, …, N_g`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer (2009), §5.1.
-/

public section

open Polynomial

namespace TauCeti

/-- Let `P` and `Q` be monic polynomials over a commutative ring in which `k!` is not a zero
divisor, and whose power sums `weilPowerSum` agree in the degrees `1, …, k`. Then their reverses
have the same coefficient of `X ^ j` for every `j ≤ k`: for `j` at most the two degrees, this says
that the coefficients of `X ^ (natDegree P - j)` in `P` and of `X ^ (natDegree Q - j)` in `Q`
agree. The degrees of `P` and `Q` can differ. -/
theorem coeff_reverse_eq_of_weilPowerSum_eq {R : Type*} [CommRing R] {P Q : R[X]} (hPm : P.Monic)
    (hQm : Q.Monic) {k : ℕ} (hk : IsRegular (k.factorial : R))
    (h : ∀ i, 0 < i → i ≤ k → weilPowerSum hPm i = weilPowerSum hQm i) {j : ℕ} (hj : j ≤ k) :
    P.reverse.coeff j = Q.reverse.coeff j := by
  have hrev {S : R[X]} (hS : S.Monic) : S.reverse = S.companion.charpolyRev := by
    rw [← Matrix.reverse_charpoly, charpoly_companion hS]
  have hj' : IsRegular (j.factorial : R) := by
    obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hj
    rw [hc, Nat.cast_mul] at hk
    exact (isRegular_mul_iff.1 hk).1
  rw [hrev hPm, hrev hQm]
  refine Matrix.coeff_charpolyRev_eq_of_trace_pow_eq_of_isRegular hj' fun i hi hij ↦ ?_
  rw [← weilPowerSum_eq_trace_companion_pow hPm, ← weilPowerSum_eq_trace_companion_pow hQm,
    h i hi (hij.trans hj)]

variable {q g : ℕ} {P Q : ℤ[X]}

/-- **The first `g` curve counts determine a symmetric polynomial.** For `0 < q`, two monic
`q`-symmetric polynomials of genus `g` with the same virtual curve count `N_r` for every
`1 ≤ r ≤ g` are equal. -/
theorem IsWeilSymmetric.eq_of_virtualCurveCount_eq (hq : 0 < q) (hP : IsWeilSymmetric q g P)
    (hQ : IsWeilSymmetric q g Q) (hPm : P.Monic) (hQm : Q.Monic)
    (h : ∀ r, 1 ≤ r → r ≤ g → virtualCurveCount q hPm r = virtualCurveCount q hQm r) :
    P = Q := by
  refine hP.eq_of_coeff_two_mul_sub_eq hq hQ hPm hQm fun j _ hj ↦ ?_
  have key := coeff_reverse_eq_of_weilPowerSum_eq hPm hQm
    (isRegular_natCast_of_ne_zero (Nat.factorial_ne_zero g))
    (fun r hr hrg ↦ by
      have hr' := h r hr hrg
      rwa [virtualCurveCount_def, virtualCurveCount_def, sub_right_inj] at hr') hj
  rwa [coeff_reverse, coeff_reverse, hP.natDegree_eq, hQ.natDegree_eq,
    revAt_le (by omega : j ≤ 2 * g)] at key

end TauCeti
