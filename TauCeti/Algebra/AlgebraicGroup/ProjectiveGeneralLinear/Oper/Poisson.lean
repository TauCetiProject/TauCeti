/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Hamiltonian
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.RingTheory.Poisson.MvPolynomial
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.MvPolynomial.Derivation

/-!
# The Poisson bracket of `PGL₂`-opers and the Virasoro relations

Let `R` be a commutative ring in which `2` is invertible. A `PGL₂`-oper on the punctured formal disc
has one coordinate, the Laurent series `q = ∑ q_j X ^ j` of its canonical form
`d + [[0, q], [1, 0]] dX`. The polynomials in the coefficients `q_j` are functions on opers. They
form the algebra `MvPolynomial ℤ R`, in which `q_j` is the variable `X j`, and the value of `f` at
the oper `q` is `aeval q.coeff f`.

This file defines the Poisson bracket on this algebra given by the Hamiltonian operator
`P_q = 2 q ∂ + q' - (1/2) ∂³`. For a Laurent polynomial `a` let `H_a = Res(a q dX)`. Then

`{H_a, H_b}(q) = Res(b P_q(a) dX)`,

and `{H_a, ·}` is the derivative along the infinitesimal change of coordinate `δ_a q = P_q(a)`
(`TauCeti.ProjectiveGeneralLinear.operLieDeriv`). So the functional `H_a` generates the action of
the vector field `a ∂_X` on opers. The functionals `L_n = Res(X ^ (n + 1) q dX)` satisfy

`{L_m, L_n} = (m - n) L_(m + n) - (1/2) (m³ - m) δ_(m + n, 0)`,

the relations of the Virasoro algebra, whose cocycle is `(c/12) (m³ - m)`, for `c = -6`.

Only polynomials in the coefficients occur here. The completed algebra of functions, which also
contains infinite sums such as `Res(q² dX)`, is not treated.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operPoisson R`: the Poisson bracket on the polynomials in the
  coefficients of `q`.
* `TauCeti.ProjectiveGeneralLinear.operFunctional R a`: the function `H_a = Res(a q dX)`.
* `TauCeti.ProjectiveGeneralLinear.virasoroFunctional R n`: the function `L_n`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.operPoisson_operFunctional_operFunctional`:
  `{H_a, H_b} = H_(a' b - a b') - (1/2) Res(b a''' dX)`.
* `TauCeti.ProjectiveGeneralLinear.operPoisson_virasoroFunctional_virasoroFunctional`: the
  **Virasoro relations**.
* `TauCeti.ProjectiveGeneralLinear.aeval_operPoisson_operFunctional_operFunctional`:
  `{H_a, H_b}(q) = Res(b P_q(a) dX)`.
* `TauCeti.ProjectiveGeneralLinear.aeval_add_mul_operLieDeriv`: `{H_a, f}` is the first-order
  change of `f` along `δ_a`, for every Laurent polynomial `a`.
* `TauCeti.ProjectiveGeneralLinear.aeval_operCoordChange_infinitesimal`: if `a` is a polynomial,
  `e² = 0` and `e a(0) = 0`, this is the change of `f` under the change of coordinate `X + e a`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.1.3 for the Virasoro relations, §3.5.7 for the action of changes of coordinate, §8.3 for the
  Poisson structure on opers.
* V. Drinfeld and V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. 30 (1985), 1975–2036.
-/

public section

open scoped LaurentSeries LaurentPolynomial
open MvPolynomial

namespace TauCeti.ProjectiveGeneralLinear

/-! ### Linear functionals of the coordinate -/

section Functional

variable (R : Type*) [CommSemiring R]

/-- The function `H_a = Res(a q dX) = ∑ a_n q_(-1-n)` of the coefficients of `q`, linear in the
Laurent polynomial `a`. -/
noncomputable def operFunctional : R[T;T⁻¹] →ₗ[R] MvPolynomial ℤ R :=
  (Finsupp.linearCombination R fun n : ℤ ↦ (X (-1 - n) : MvPolynomial ℤ R)).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- `Res(r X ^ n q dX) = r q_(-1-n)`. -/
@[simp]
theorem operFunctional_C_mul_T (r : R) (n : ℤ) :
    operFunctional R (.C r * .T n) = C r * X (-1 - n) := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, operFunctional, LinearMap.comp_apply]
  simp [-LaurentPolynomial.single_eq_C_mul_T, smul_eq_C_mul]

/-- `Res(X ^ n q dX) = q_(-1-n)`. -/
@[simp]
theorem operFunctional_T (n : ℤ) : operFunctional R (.T n) = X (-1 - n) := by
  simpa using operFunctional_C_mul_T R 1 n

variable {R} in
/-- The value of `H_a` at `q` is the residue of `a q dX`. -/
theorem aeval_operFunctional {S : Type*} [CommRing S] [Algebra R S] (a : R[T;T⁻¹]) (q : S⸨X⸩) :
    aeval q.coeff (operFunctional R a) = LaurentSeries.residueProductPairing S
      (HahnSeries.mapRingHom (algebraMap R S) a.toLaurentSeries) q := by
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simp only [map_add, ha, hb, LinearMap.add_apply]
  | C_mul_T n r =>
    rw [operFunctional_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single, LaurentSeries.residueProductPairing_apply,
      HahnSeries.mapRingHom_single, HahnSeries.coeff_single_mul]
    simp

/-- The function `L_n = Res(X ^ (n + 1) q dX)` of the coefficients of `q`, attached to the vector
field `X ^ (n + 1) ∂_X`. -/
noncomputable def virasoroFunctional (n : ℤ) : MvPolynomial ℤ R :=
  operFunctional R (.T (n + 1))

theorem virasoroFunctional_def (n : ℤ) :
    virasoroFunctional R n = operFunctional R (.T (n + 1)) := (rfl)

/-- `L_n` is the coefficient `q_(-n-2)`. -/
theorem virasoroFunctional_eq_X (n : ℤ) : virasoroFunctional R n = X (-n - 2) := by
  rw [virasoroFunctional_def, operFunctional_T]
  congr 1
  ring

end Functional

/-! ### The Poisson bracket -/

section Bracket

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The brackets `{q_i, q_j}` of the coefficients of `q`. -/
private noncomputable def operPoissonMatrix (i j : ℤ) : MvPolynomial ℤ R :=
  C ((j - i : ℤ) : R) * X (i + j + 2) +
    if i + j + 4 = 0 then C (⅟(2 : R) * ((i + 1) * (i + 2) * (i + 3) : ℤ)) else 0

private theorem operPoissonMatrix_jacobi (i j k : ℤ) :
    mkDerivation R (operPoissonMatrix R i) (operPoissonMatrix R j k) +
      mkDerivation R (operPoissonMatrix R j) (operPoissonMatrix R k i) +
        mkDerivation R (operPoissonMatrix R k) (operPoissonMatrix R i j) = 0 := by
  have key (i j k : ℤ) : mkDerivation R (operPoissonMatrix R i) (operPoissonMatrix R j k) =
      C ((k - j : ℤ) : R) * (C ((j + k + 2 - i : ℤ) : R) * X (i + j + k + 4) +
        if i + j + k + 6 = 0 then C (⅟(2 : R) * ((i + 1) * (i + 2) * (i + 3) : ℤ)) else 0) := by
    have h0 : mkDerivation R (operPoissonMatrix R i) (if j + k + 4 = 0 then
        C (⅟(2 : R) * ((j + 1) * (j + 2) * (j + 3) : ℤ)) else 0) = 0 := by
      split_ifs <;> simp
    rw [operPoissonMatrix, map_add, h0, add_zero, ← smul_eq_C_mul, Derivation.map_smul,
      mkDerivation_X, smul_eq_C_mul, operPoissonMatrix]
    congr 2
    · congr 2
      ring
    · simp only [show i + (j + k + 2) + 4 = i + j + k + 6 by ring]
  rw [key i j k, key j k i, key k i j, show j + k + i = i + j + k by ring,
    show k + i + j = i + j + k by ring]
  split_ifs with h
  · obtain rfl : k = -6 - i - j := by omega
    simp only [← map_mul, mul_add, ← mul_assoc]
    push_cast
    simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_one, map_intCast]
    ring
  · push_cast
    simp only [map_add, map_sub, map_ofNat, map_intCast]
    ring

/-- The **Poisson bracket on the polynomial functions of `PGL₂`-opers**, in the coefficients `q_j`
of the coordinate `q`:
`{q_i, q_j} = (j - i) q_(i+j+2) + (1/2) (i + 1) (i + 2) (i + 3) δ_(i+j+4, 0)`. It is the bracket
of the Hamiltonian operator `2 q ∂ + q' - (1/2) ∂³`
(`TauCeti.ProjectiveGeneralLinear.aeval_operPoisson_operFunctional_operFunctional`). -/
noncomputable def operPoisson : PoissonBracket R (MvPolynomial ℤ R) :=
  .mvPolynomial (operPoissonMatrix R)
    (fun i ↦ by
      have h : i + i + 4 = 0 → (i + 1) * (i + 2) * (i + 3) = 0 := fun h ↦ by
        rw [show i + 2 = 0 by omega, mul_zero, zero_mul]
      rw [operPoissonMatrix]
      split_ifs with hi
      · simp [h hi]
      · simp)
    (fun i j ↦ by
      rw [operPoissonMatrix, operPoissonMatrix, add_comm j i]
      split_ifs with h
      · obtain rfl : j = -4 - i := by omega
        push_cast
        simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_one, map_intCast]
        ring
      · push_cast
        simp only [map_sub]
        ring)
    (operPoissonMatrix_jacobi R)

/-- The bracket of two coefficients of `q`. -/
@[simp]
theorem operPoisson_X_X (i j : ℤ) :
    operPoisson R (X i) (X j) = C ((j - i : ℤ) : R) * X (i + j + 2) +
      if i + j + 4 = 0 then C (⅟(2 : R) * ((i + 1) * (i + 2) * (i + 3) : ℤ)) else 0 := by
  rw [operPoisson, PoissonBracket.mvPolynomial_X_X, operPoissonMatrix]

variable {R}

/-- **The bracket of two linear functionals** is
`{H_a, H_b} = H_(a' b - a b') - (1/2) Res(b a''' dX)`: a linear functional and a constant, the
Gelfand–Fuchs cocycle of the vector fields `a ∂_X` and `b ∂_X`. -/
theorem operPoisson_operFunctional_operFunctional (a b : R[T;T⁻¹]) :
    operPoisson R (operFunctional R a) (operFunctional R b) =
      operFunctional R (LaurentPolynomial.derivative a * b - a * LaurentPolynomial.derivative b) -
        C (⅟(2 : R) * (b * LaurentPolynomial.derivative^[3] a).coeff (-1)) := by
  have hmul (x y : R) (m n : ℤ) : (.C x * .T m * (.C y * .T n) : R[T;T⁻¹]) =
      .C (x * y) * .T (m + n) := by
    simp only [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.single_mul_single]
  induction a using LaurentPolynomial.induction_on' with
  | add a a' ha ha' =>
    simp only [map_add, _root_.add_apply, ha, ha', iterate_map_add, add_mul, mul_add, map_sub,
      AddMonoidAlgebra.coeff_add]
    ring
  | C_mul_T m r =>
    induction b using LaurentPolynomial.induction_on' with
    | add b b' hb hb' =>
      simp only [map_add, hb, hb', add_mul, mul_add, map_sub, AddMonoidAlgebra.coeff_add,
        _root_.add_apply]
      ring
    | C_mul_T n s =>
      simp only [operFunctional_C_mul_T, ← smul_eq_C_mul, map_smul, _root_.smul_apply,
        Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        LaurentPolynomial.derivative_C_mul_T, hmul, map_sub]
      rw [Derivation.map_smul, operPoisson_X_X, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
        show -1 - m + (-1 - n) + 2 = -(m + n) by ring, show -1 - (m - 1 + n) = -(m + n) by ring,
        show -1 - (m + (n - 1)) = -(m + n) by ring]
      -- the two conditions on the exponents agree, so the mixed cases are impossible
      split_ifs <;> try omega
      all_goals
        simp only [smul_eq_C_mul, map_mul, map_zero, mul_zero, sub_zero, add_zero]
        push_cast
        simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_one, map_intCast]
        ring

variable (R) in
/-- **The Virasoro relations**: `{L_m, L_n} = (m - n) L_(m + n) - (1/2) (m³ - m) δ_(m + n, 0)`. In
the normalization `(c/12) (m³ - m)` of the cocycle, the central charge is `c = -6`. -/
theorem operPoisson_virasoroFunctional_virasoroFunctional (m n : ℤ) :
    operPoisson R (virasoroFunctional R m) (virasoroFunctional R n) =
      C ((m - n : ℤ) : R) * virasoroFunctional R (m + n) -
        if m + n = 0 then C (⅟(2 : R) * ((m ^ 3 - m : ℤ) : R)) else 0 := by
  rw [virasoroFunctional_eq_X, virasoroFunctional_eq_X, virasoroFunctional_eq_X, operPoisson_X_X,
    show -m - 2 + (-n - 2) + 2 = -(m + n) - 2 by ring, show -n - 2 - (-m - 2) = m - n by ring]
  by_cases h : m + n = 0
  · rw [ite_eq_left h, ite_eq_left (by omega), sub_eq_add_neg _ (C _), ← map_neg C, ← mul_neg]
    congr 3
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (by omega), sub_zero, add_zero]

end Bracket

/-! ### Hamiltonian vector fields -/

section Hamiltonian

variable {R : Type*} [CommRing R] [Invertible (2 : R)] {S : Type*} [CommRing S] [Algebra R S]
  [Invertible (2 : S)]

/-- **The Hamiltonian vector field of `H_a`** moves the coordinate `q` by `δ_a q = P_q(a)`: the
value of `{H_a, q_j}` at `q` is the coefficient of `X ^ j` in `δ_a q`. -/
theorem aeval_operPoisson_operFunctional_X (a : R[T;T⁻¹]) (q : S⸨X⸩) (j : ℤ) :
    aeval q.coeff (operPoisson R (operFunctional R a) (X j)) =
      (operLieDeriv (HahnSeries.mapRingHom (algebraMap R S) a.toLaurentSeries) q).coeff j := by
  have h2 : algebraMap R S ⅟(2 : R) = ⅟(2 : S) :=
    (invOf_eq_right_inv (two_mul_map_invOf_two (algebraMap R S))).symm
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add, _root_.add_apply, ha, hb, operLieDeriv_add, HahnSeries.coeff_add]
  | C_mul_T n r =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
    rw [operFunctional_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single, HahnSeries.mapRingHom_single, operLieDeriv_single,
      ← smul_eq_C_mul, map_smul, _root_.smul_apply, operPoisson_X_X,
      show -1 - (n + 1) + j + 2 = j - n by ring]
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_single_mul,
      LaurentSeries.coeff_derivative, HahnSeries.coeff_single,
      show j - (n + 1) + 1 = j - n by ring]
    -- the two conditions on the exponents agree, so the mixed cases are impossible
    split_ifs <;> try omega
    all_goals
      simp only [smul_eq_C_mul, map_mul, map_add, add_zero, aeval_X, algHom_C, h2, map_intCast,
        zsmul_eq_mul]
      push_cast
      ring

/-- **The Hamiltonian operator of the bracket**: `{H_a, H_b}(q) = Res(b P_q(a) dX)`, where
`P_q(a) = 2 q a' + q' a - (1/2) a'''` is `δ_a q`. -/
theorem aeval_operPoisson_operFunctional_operFunctional (a b : R[T;T⁻¹]) (q : S⸨X⸩) :
    aeval q.coeff (operPoisson R (operFunctional R a) (operFunctional R b)) =
      LaurentSeries.residueProductPairing S
        (HahnSeries.mapRingHom (algebraMap R S) b.toLaurentSeries)
        (operLieDeriv (HahnSeries.mapRingHom (algebraMap R S) a.toLaurentSeries) q) := by
  induction b using LaurentPolynomial.induction_on' with
  | add b c hb hc => simp only [map_add, hb, hc, LinearMap.add_apply]
  | C_mul_T n r =>
    rw [operFunctional_C_mul_T, ← smul_eq_C_mul, Derivation.map_smul, map_smul,
      aeval_operPoisson_operFunctional_X, ← LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.toLaurentSeries_single, LaurentSeries.residueProductPairing_apply,
      HahnSeries.mapRingHom_single, HahnSeries.coeff_single_mul, Algebra.smul_def]

/-- **The first-order flow of `H_a`.** For every polynomial `f` in the coefficients of `q`,
`f(q + e δ_a q) = f(q) + e {H_a, f}(q)` if `e² = 0`. -/
theorem aeval_add_mul_operLieDeriv {e : S} (he : e ^ 2 = 0) (a : R[T;T⁻¹]) (q : S⸨X⸩)
    (f : MvPolynomial ℤ R) :
    aeval (q + HahnSeries.C e * operLieDeriv
        (HahnSeries.mapRingHom (algebraMap R S) a.toLaurentSeries) q).coeff f =
      aeval q.coeff f + e * aeval q.coeff (operPoisson R (operFunctional R a) f) := by
  rw [← aeval_add_mul_derivation_of_sq_eq_zero _ he]
  congr 2
  funext j
  rw [aeval_operPoisson_operFunctional_X, HahnSeries.coeff_add, HahnSeries.C_apply,
    HahnSeries.coeff_single_zero_mul]

/-- **`H_a` generates the changes of coordinate along `a ∂_X`**, for a polynomial `a`. Let `e² = 0`
and `e a(0) = 0`, so that `φ = X + e a` is a formal coordinate. If `q^φ` is the coordinate of the
pullback of an oper along `φ`, then `f(q^φ) = f(q) + e {H_a, f}(q)`. -/
theorem aeval_operCoordChange_infinitesimal {e : S} (he : e ^ 2 = 0) (a : Polynomial R)
    (ha : e * PowerSeries.constantCoeff (a.map (algebraMap R S) : PowerSeries S) = 0) (q : S⸨X⸩)
    (f : MvPolynomial ℤ R) :
    aeval (operCoordChange (FormalCoordinate.infinitesimal e he (a.map (algebraMap R S)) ha)
        q).coeff f = aeval q.coeff f +
        e * aeval q.coeff (operPoisson R (operFunctional R (Polynomial.toLaurent a)) f) := by
  rw [← aeval_add_mul_operLieDeriv he, operCoordChange_infinitesimal_apply,
    LaurentPolynomial.toLaurentSeries_toLaurent, HahnSeries.mapRingHom_apply,
    HahnSeries.map_ofPowerSeries, Polynomial.polynomial_map_coe]

end Hamiltonian

end TauCeti.ProjectiveGeneralLinear
