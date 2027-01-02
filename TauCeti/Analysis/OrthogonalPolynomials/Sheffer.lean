/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.Polynomial.AevalDerivative
public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Data.ZMod.Basic
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.PowerSeries.AppellPolynomial
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Sheffer sequences, delta operators, and Bernoulli non-orthogonality

Given a formal power series `v(t) = ∑ v_k tᵏ` over a commutative semiring `R`, the operator
`v(D) = Polynomial.aevalDerivative v` acts on `R[X]` as a finite sum `∑ v_k Dᵏ` and commutes with
translations `p ↦ p(X + a)`. When `v(0) = 0`, `v(D)` sends `X` to the constant `v'(0)` and lowers
positive degree by at least one; if in addition `R` has unique division by positive integers
(`HasUniqueDiv R`) and `v'(0)` is a non-zero-divisor, `v(D)` is a *delta operator*: it lowers
positive degree by exactly one, scales the leading coefficient by `v'(0) * deg p`, and has the
constants as its kernel. Over a `ℚ`-algebra, Taylor's theorem identifies `exp(a D)` with
translation `p ↦ p(X + a)`, and `exp(D) - 1` with the forward difference `p ↦ p(X + 1) - p`.

Over a `ℚ`-algebra `R`, a sequence `p : ℕ → R[X]` is a *Sheffer sequence* (`TauCeti.IsSheffer`)
for power series `f, u` with `f(0) = 1`, `u(0) = 0`, and `u'(0)` a unit if
`egf p = f(t) exp(X u(t))` in `PowerSeries R[X]` (DLMF 18.2.45). Since `D` acts on `exp(X u(t))`
as multiplication by `u(t)`, `v(D)` for `v = u⁻¹` acts as multiplication by `t`, yielding
`TauCeti.isSheffer_iff` (Ismail, Theorem 10.1.4; DLMF 18.2.45–18.2.46): `p` is Sheffer for some
`f` with `f(0) = 1` iff `p 0 = 1` and `v(D) p_{n+1} = (n + 1) p_n` for all `n`.

Specializing to `u(t) = t` gives the Appell sequences: the monomials `Xⁿ`, the Bernoulli
polynomials `Polynomial.bernoulli` (with `f = bernoulliPowerSeries ℚ`), and the probabilists'
Hermite polynomials `Polynomial.hermite` (with `f(t) = exp(-t² / 2)`, agreeing with
`Polynomial.hasSum_hermite_generating_function`). Taking `u(t) = log(1 + t)` gives the falling
factorials `descPochhammer`. Finally, the Bernoulli polynomials satisfy no monic three-term
recurrence through degree `4` over any nontrivial `ℚ`-algebra, and are not orthogonal for any
nonzero finite measure with finite fourth moment, hence for no orthogonality measure
(`TauCeti.not_isOrthogonal_bernoulli`; DLMF Section 18.2(xii)).

## Main definitions and results

* `Polynomial.aevalDerivative_C`, `Polynomial.aevalDerivative_apply_X`,
  `Polynomial.aevalDerivative_apply_X_of_constantCoeff_zero`,
  `Polynomial.aevalDerivative_comp_X_add_C`, `Polynomial.coeff_aevalDerivative`,
  `Polynomial.natDegree_aevalDerivative_le`, `Polynomial.coeff_aevalDerivative_pred_eq`,
  `Polynomial.natDegree_aevalDerivative_eq`, `Polynomial.leadingCoeff_aevalDerivative_eq`,
  `Polynomial.aevalDerivative_eq_zero_iff`, `Polynomial.aevalDerivative_rescale_exp`,
  `Polynomial.aevalDerivative_exp_sub_one`.
* `TauCeti.IsSheffer`, `TauCeti.isSheffer_iff`, `TauCeti.isSheffer_X_iff`.
* `TauCeti.isSheffer_X_pow`, `TauCeti.isSheffer_descPochhammer`, `TauCeti.isSheffer_bernoulli`,
  `TauCeti.isSheffer_hermite`, `TauCeti.hasSum_eval_coeff_hermite_sheffer`.
* `TauCeti.bernoulli_monicThreeTerm_three_params`, `TauCeti.not_exists_monicThreeTerm_bernoulli`,
  `TauCeti.not_isOrthogonal_bernoulli_of_ne_zero`, `TauCeti.not_isOrthogonal_bernoulli`.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Chapter 10, Theorems 10.1.1 and 10.1.4.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Chapter 2.
* *NIST Digital Library of Mathematical Functions*, Section 18.2(xii), equations 18.2.45–18.2.46.
-/

public section

open Finset MeasureTheory Polynomial
open scoped Nat

/-! ## Delta operators and translation invariance of `Polynomial.aevalDerivative` -/

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The operator `v(D)` multiplies a constant polynomial by `v(0)`. -/
@[simp]
theorem aevalDerivative_C (v : PowerSeries R) (r : R) :
    aevalDerivative v (C r) = C (PowerSeries.constantCoeff v * r) := by
  rw [aevalDerivative_apply_eq_sum v (natDegree_C r ▸ Nat.zero_lt_one)]
  simp [PowerSeries.coeff_zero_eq_constantCoeff, smul_eq_C_mul, C_mul]

/-- The action of `v(D)` on `X` is `v(0) * X + v'(0)`. -/
theorem aevalDerivative_apply_X (v : PowerSeries R) :
    aevalDerivative v (X : R[X]) =
      C (PowerSeries.constantCoeff v) * X + C (PowerSeries.coeff 1 v) := by
  simpa [sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff] using aevalDerivative_X_pow v 1

/-- Delta-operator action on `X`: if `v(0) = 0`, then `v(D) X = v'(0)` is a constant. -/
theorem aevalDerivative_apply_X_of_constantCoeff_zero {v : PowerSeries R}
    (hv : PowerSeries.constantCoeff v = 0) :
    aevalDerivative v (X : R[X]) = C (PowerSeries.coeff 1 v) := by
  simp [aevalDerivative_apply_X, hv]

/-- Every operator `v(D)` commutes with polynomial translations `p ↦ p(X + a)`. -/
theorem aevalDerivative_comp_X_add_C (v : PowerSeries R) (p : R[X]) (a : R) :
    aevalDerivative v (p.comp (X + C a)) = (aevalDerivative v p).comp (X + C a) := by
  rw [aevalDerivative_apply_eq_sum v
      (Nat.lt_succ_of_le (le_max_left (p.comp (X + C a)).natDegree p.natDegree)),
    aevalDerivative_apply_eq_sum v
      (Nat.lt_succ_of_le (le_max_right (p.comp (X + C a)).natDegree p.natDegree)),
    Polynomial.sum_comp]
  refine sum_congr rfl fun k _ => ?_
  have hiter : derivative^[k] (p.comp (X + C a)) = (derivative^[k] p).comp (X + C a) := by
    simpa using p.iterate_derivative_comp_C_mul_X_add_C 1 a k
  rw [smul_eq_C_mul, smul_eq_C_mul, mul_comp, C_comp, hiter]

/-- Coefficient formula for `aevalDerivative v p`. -/
theorem coeff_aevalDerivative (v : PowerSeries R) (p : R[X]) (m : ℕ) :
    (aevalDerivative v p).coeff m =
      ∑ k ∈ range (p.natDegree + 1),
        PowerSeries.coeff k v * ((m + k).descFactorial k • p.coeff (m + k)) := by
  rw [aevalDerivative_apply_eq_sum v p.natDegree.lt_succ_self]
  simp [coeff_iterate_derivative]

/-- When `v(0) = 0`, `v(D)` lowers positive degree by at least `1`. -/
theorem natDegree_aevalDerivative_le {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (p : R[X]) : (aevalDerivative v p).natDegree ≤ p.natDegree - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [coeff_aevalDerivative]
  refine sum_eq_zero fun k _ => ?_
  rcases k with _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hv0]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, mul_zero]

/-- When `v(0) = 0`, the `(deg p - 1)`-th coefficient of `v(D) p` is
`v'(0) * deg p * leadingCoeff p`. -/
theorem coeff_aevalDerivative_pred_eq {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (p : R[X]) :
    (aevalDerivative v p).coeff (p.natDegree - 1) =
      PowerSeries.coeff 1 v * (p.natDegree : R) * p.leadingCoeff := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · rw [eq_C_of_natDegree_eq_zero h0, aevalDerivative_C, hv0, zero_mul, map_zero, coeff_zero,
      natDegree_C, Nat.cast_zero, mul_zero, zero_mul]
  · rw [coeff_aevalDerivative, sum_eq_single 1]
    · rw [Nat.sub_add_cancel hp, Nat.descFactorial_one, nsmul_eq_mul, coeff_natDegree, mul_assoc]
    · intro k _ hk
      rcases k with _ | _ | k
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hv0]
      · exact absurd rfl hk
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, mul_zero]
    · intro h; exact absurd (mem_range.mpr (by omega)) h

section HasUniqueDiv

variable [HasUniqueDiv R]

private theorem coeff_aevalDerivative_pred_ne_zero {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : PowerSeries.coeff 1 v ∈ nonZeroDivisors R)
    {p : R[X]} (hp : 0 < p.natDegree) : (aevalDerivative v p).coeff (p.natDegree - 1) ≠ 0 := by
  rw [coeff_aevalDerivative_pred_eq hv0 p, mul_assoc]
  intro h
  have h1 : (p.natDegree : R) * p.leadingCoeff = 0 := mem_nonZeroDivisors_iff_left.mp hv1 _ h
  rw [← nsmul_eq_mul] at h1
  exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
    (HasUniqueDiv.nsmul_right_injective hp.ne' (h1.trans (smul_zero _).symm))

/-- Over a torsion-free commutative semiring (`HasUniqueDiv R`), if `v(0) = 0` and `v'(0)` is a
non-zero-divisor, then `deg (v(D) p) = deg p - 1`. -/
theorem natDegree_aevalDerivative_eq {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv1 : PowerSeries.coeff 1 v ∈ nonZeroDivisors R) (p : R[X]) :
    (aevalDerivative v p).natDegree = p.natDegree - 1 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · rw [eq_C_of_natDegree_eq_zero h0, aevalDerivative_C, hv0, zero_mul, map_zero, natDegree_zero,
      natDegree_C]
  · exact le_antisymm (natDegree_aevalDerivative_le hv0 p)
      (le_natDegree_of_ne_zero (coeff_aevalDerivative_pred_ne_zero hv0 hv1 hp))

/-- Over a torsion-free commutative semiring (`HasUniqueDiv R`), if `v(0) = 0` and `v'(0)` is a
non-zero-divisor, then `v(D)` multiplies the leading coefficient of `p` by `v'(0) * deg p`. -/
theorem leadingCoeff_aevalDerivative_eq {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv1 : PowerSeries.coeff 1 v ∈ nonZeroDivisors R) (p : R[X]) :
    (aevalDerivative v p).leadingCoeff =
      PowerSeries.coeff 1 v * (p.natDegree : R) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_aevalDerivative_eq hv0 hv1 p, coeff_aevalDerivative_pred_eq hv0 p]

/-- Over a torsion-free commutative semiring (`HasUniqueDiv R`), if `v(0) = 0` and `v'(0)` is a
non-zero-divisor, then the kernel of `v(D)` consists precisely of the constants. -/
theorem aevalDerivative_eq_zero_iff {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (hv1 : PowerSeries.coeff 1 v ∈ nonZeroDivisors R) (p : R[X]) :
    aevalDerivative v p = 0 ↔ p = C (p.eval 0) := by
  refine ⟨fun h => ?_, fun h => by rw [h, aevalDerivative_C, hv0, zero_mul, map_zero]⟩
  rw [← coeff_zero_eq_eval_zero]
  refine eq_C_of_natDegree_eq_zero (by_contra fun hp => ?_)
  exact coeff_aevalDerivative_pred_ne_zero hv0 hv1 (Nat.pos_of_ne_zero hp) (by rw [h, coeff_zero])

end HasUniqueDiv

end CommSemiring

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Taylor's theorem in operator form: over a `ℚ`-algebra, `exp(a D) p = p(X + a)`. -/
theorem aevalDerivative_rescale_exp (a : R) (p : R[X]) :
    aevalDerivative (PowerSeries.rescale a (PowerSeries.exp R)) p = p.comp (X + C a) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, add_comp, ihp, ihq]
  | monomial n r =>
    have h := PowerSeries.appellPolynomial_rescale_exp_mul (1 : PowerSeries R) a n
    rw [mul_one, PowerSeries.appellPolynomial_one_left, PowerSeries.appellPolynomial_def] at h
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, ← smul_eq_C_mul, map_smul, smul_eq_C_mul, h]

/-- Over a `ℚ`-algebra, `(exp(D) - 1) p = p(X + 1) - p` is the polynomial forward difference. -/
theorem aevalDerivative_exp_sub_one (p : R[X]) :
    aevalDerivative (PowerSeries.exp R - 1) p = p.comp (X + 1) - p := by
  rw [map_sub, map_one, LinearMap.sub_apply, one_apply_eq_self]
  simpa using congrArg (· - p) (aevalDerivative_rescale_exp (1 : R) p)

end RatAlgebra

end Polynomial

/-! ## Sheffer sequences and the lowering characterization -/

namespace TauCeti

open OrthogonalPolynomials

section Sheffer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A sequence of polynomials `p : ℕ → R[X]` over a `ℚ`-algebra `R` is a *Sheffer sequence*
for `(f, u)` (normalized so that `f(0) = 1`) if `u(0) = 0`, `u'(0)` is a unit, and
`egf p = f(t) exp(X u(t))` in `PowerSeries R[X]` (DLMF 18.2.45). -/
structure IsSheffer (p : ℕ → R[X]) (f u : PowerSeries R) : Prop where
  /-- The normalizing series has constant term `1`, so `p 0 = 1`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 1
  /-- The compositional series has zero constant term. -/
  constantCoeff_u : PowerSeries.constantCoeff u = 0
  /-- The linear coefficient `u'(0)` is a unit, so `u` has a compositional inverse. -/
  isUnit_coeff_one_u : IsUnit (PowerSeries.coeff 1 u)
  /-- The exponential generating function identity `∑ p_n(X) tⁿ / n! = f(t) exp(X u(t))`. -/
  generatingFunction :
    egf p = PowerSeries.map Polynomial.C f *
      (PowerSeries.exp R[X]).subst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u)

private noncomputable abbrev shefferExp (u : PowerSeries R) : PowerSeries R[X] :=
  (PowerSeries.exp R[X]).subst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u)

private noncomputable def shefferPoly (u : PowerSeries R) (n : ℕ) : R[X] :=
  ∑ d ∈ range (n + 1), C (algebraMap ℚ R (1 / (d ! : ℚ)) * PowerSeries.coeff n (u ^ d)) * X ^ d

private theorem coeff_shefferExp {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : PowerSeries.coeff n (shefferExp u) = shefferPoly u n := by
  have hg0 : PowerSeries.constantCoeff (PowerSeries.C (X : R[X]) * PowerSeries.map C u) = 0 := by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0]
  rw [shefferExp, shefferPoly, PowerSeries.coeff_subst_eq_sum_range _ hg0 n]
  refine sum_congr rfl fun d _ => ?_
  rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, smul_eq_mul, IsScalarTower.algebraMap_apply ℚ R R[X],
    Polynomial.algebraMap_eq, C_mul]
  ring

private theorem mk_shefferPoly_eq_shefferExp {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) :
    PowerSeries.mk (shefferPoly u) =
      (PowerSeries.exp R[X]).subst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u) := by
  ext n; rw [PowerSeries.coeff_mk, coeff_shefferExp hu0]

private theorem natDegree_shefferPoly_le (u : PowerSeries R) (n : ℕ) :
    (shefferPoly u n).natDegree ≤ n :=
  (natDegree_sum_le _ _).trans (Finset.sup_le fun d hd =>
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le d)).trans
      (Nat.lt_succ_iff.mp (mem_range.mp hd)))

private theorem natDegree_coeff_map_C_mul_shefferPoly_le (f u : PowerSeries R) (n : ℕ) :
    (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))).natDegree ≤ n := by
  rw [PowerSeries.coeff_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx => ?_)
  dsimp only [Function.comp_apply]
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_shefferPoly_le u x.snd).trans
    (by have := Finset.mem_antidiagonal.mp hx; omega))

private theorem coeff_self_coeff_map_C_mul_shefferPoly (f : PowerSeries R) {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))).coeff n =
      PowerSeries.constantCoeff f * algebraMap ℚ R (1 / (n ! : ℚ)) *
        (PowerSeries.coeff 1 u) ^ n := by
  have hself : PowerSeries.coeff n (u ^ n) = (PowerSeries.coeff 1 u) ^ n := by
    simpa using PowerSeries.coeff_pow_mul_of_le_order (n := 1)
      (by simpa using PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hu0) n
  rw [PowerSeries.coeff_mul, finsetSum_coeff, sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_map, coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk, shefferPoly, finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one, hself, mul_assoc]
    · intro d _ hdn; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hdn), mul_zero]
    · intro h; exact absurd (mem_range.mpr (Nat.lt_succ_self n)) h
  · intro x hx hx0
    have hlt : x.snd < n := by
      have := Finset.mem_antidiagonal.mp hx; by_contra; exact hx0 (Prod.ext (by omega) (by omega))
    rw [PowerSeries.coeff_map, coeff_C_mul, PowerSeries.coeff_mk,
      coeff_eq_zero_of_natDegree_lt ((natDegree_shefferPoly_le u x.snd).trans_lt hlt), mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add n)) h

private theorem eval_zero_coeff_map_C_mul_shefferPoly (f u : PowerSeries R) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))).eval 0 =
      PowerSeries.coeff n f := by
  have he (m : ℕ) : (shefferPoly u m).eval 0 = if m = 0 then 1 else 0 := by
    rw [shefferPoly, eval_finsetSum, sum_eq_single 0]
    · simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
        PowerSeries.coeff_one, eval_C]
    · intro d _ hd0; rw [eval_mul, eval_pow, eval_X, zero_pow hd0, mul_zero]
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos m)) h
  rw [PowerSeries.coeff_mul, eval_finsetSum, sum_eq_single (n, 0)]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eval_mul, eval_C, he 0, ite_eq_left rfl,
      mul_one]
  · intro x hx hxn
    have hne : x.snd ≠ 0 := fun h0 => hxn (Prod.ext (by
      have := Finset.mem_antidiagonal.mp hx; omega) h0)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, eval_mul, he, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

private theorem derivative_shefferPoly {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) :
    derivative (shefferPoly u n) =
      PowerSeries.coeff n (PowerSeries.map Polynomial.C u * PowerSeries.mk (shefferPoly u)) := by
  rw [shefferPoly, derivative_sum]
  simp only [derivative_C_mul, derivative_X_pow]
  rw [sum_range_succ']
  simp only [Nat.cast_zero, C_0, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  let g (d : ℕ) : R[X] :=
    C (algebraMap ℚ R (1 / (d ! : ℚ)) * PowerSeries.coeff n (u * u ^ d)) * X ^ d
  have hstep : ∀ d ∈ range n,
      C (algebraMap ℚ R (1 / ((d + 1)! : ℚ)) * PowerSeries.coeff n (u ^ (d + 1))) *
        (C ((d + 1 : ℕ) : R) * X ^ d) = g d := fun d _ => by
    rw [← mul_assoc, ← C_mul, pow_succ']; congr 2
    rw [mul_right_comm, ← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1
    have : (d ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  rw [sum_congr rfl hstep, show ∑ d ∈ range n, g d = ∑ d ∈ range (n + 1), g d by
    rw [sum_range_succ, show g n = 0 by dsimp only [g]; rw [← pow_succ',
      PowerSeries.coeff_pow_eq_zero_of_lt hu0 (Nat.lt_succ_self n), mul_zero, C_0, zero_mul],
      add_zero], PowerSeries.coeff_mul]
  simp only [g, PowerSeries.coeff_mul, mul_sum, map_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, shefferPoly, mul_sum]
  have hle : x.snd ≤ n := by have := Finset.mem_antidiagonal.mp hx; omega
  rw [← sum_subset (range_mono (Nat.add_le_add_right hle 1))]
  · exact sum_congr rfl fun d _ => by simp only [← mul_assoc, ← C_mul]; congr 2; ring
  · intro d _ hd; rw [mem_range, not_lt] at hd
    simp [PowerSeries.coeff_pow_eq_zero_of_lt hu0 (Nat.lt_of_succ_le hd)]

private theorem iterate_derivative_coeff_map_C_mul_shefferPoly (f : PowerSeries R)
    {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0) (k n : ℕ) :
    derivative^[k] (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))) =
      PowerSeries.coeff n
        (PowerSeries.map Polynomial.C (f * u ^ k) * PowerSeries.mk (shefferPoly u)) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.coeff_mul, derivative_sum,
      sum_congr rfl fun x _ => by
        rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, derivative_C_mul,
          derivative_shefferPoly hu0, ← PowerSeries.coeff_map],
      ← PowerSeries.coeff_mul, ← mul_assoc, ← map_mul, mul_assoc, ← pow_succ]

private theorem aevalDerivative_coeff_map_C_mul_shefferPoly (v f : PowerSeries R)
    {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    aevalDerivative v (PowerSeries.coeff n
        (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))) =
      PowerSeries.coeff n (PowerSeries.map Polynomial.C (v.subst u) *
        (PowerSeries.map Polynomial.C f * PowerSeries.mk (shefferPoly u))) := by
  rw [aevalDerivative_apply_eq_sum v
    (Nat.lt_succ_of_le (natDegree_coeff_map_C_mul_shefferPoly_le f u n))]
  simp only [iterate_derivative_coeff_map_C_mul_shefferPoly f hu0, mul_comm f, map_mul, mul_assoc,
    smul_eq_C_mul]
  symm; rw [PowerSeries.coeff_mul]
  have hsub : ∀ x ∈ antidiagonal n,
      PowerSeries.coeff x.fst (PowerSeries.map Polynomial.C (v.subst u)) =
        ∑ k ∈ range (n + 1), C (PowerSeries.coeff k v * PowerSeries.coeff x.fst (u ^ k)) := by
    intro x hx
    have hlt : x.fst < n + 1 := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [PowerSeries.coeff_map, PowerSeries.coeff_subst_eq_sum_range_of_lt v hu0 hlt, map_sum]
    simp [smul_eq_mul]
  rw [sum_congr rfl fun x hx => by rw [hsub x hx, sum_mul], sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, mul_sum]
  exact sum_congr rfl fun x _ => by rw [PowerSeries.coeff_map, C_mul, mul_assoc]

/-- The degree of `p_n` in a Sheffer sequence is at most `n`. -/
theorem IsSheffer.natDegree_le {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).natDegree ≤ n := by
  rw [← factorial_mul_coeff_egf p n, h.generatingFunction, ← mk_shefferPoly_eq_shefferExp
    h.constantCoeff_u, ← C_eq_natCast]
  exact (natDegree_C_mul_le _ _).trans (natDegree_coeff_map_C_mul_shefferPoly_le f u n)

/-- The value `p_n(0)` is `n! * coeff n f`. -/
theorem IsSheffer.eval_zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).eval 0 = (n ! : R) * PowerSeries.coeff n f := by
  rw [← factorial_mul_coeff_egf p n, h.generatingFunction, ← mk_shefferPoly_eq_shefferExp
    h.constantCoeff_u, eval_mul, eval_natCast, eval_zero_coeff_map_C_mul_shefferPoly]

/-- The `0`-th polynomial of a Sheffer sequence is `1`. -/
theorem IsSheffer.zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) : p 0 = 1 := by
  rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (h.natDegree_le 0)), coeff_zero_eq_eval_zero,
    h.eval_zero 0, PowerSeries.coeff_zero_eq_constantCoeff, h.constantCoeff_f]
  simp

/-- The series `f` of a Sheffer sequence is uniquely determined as the exponential generating
function of `p_n(0)`. -/
theorem IsSheffer.f_eq_egf_eval_zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) :
    f = egf fun n => (p n).eval 0 := by
  simp only [h.eval_zero, PowerSeries.egf_factorial_mul_coeff]

/-- The coefficient of `Xⁿ` in `p_n` is `(u'(0))ⁿ`. -/
theorem IsSheffer.coeff_self {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).coeff n = (PowerSeries.coeff 1 u) ^ n := by
  rw [← factorial_mul_coeff_egf p n, h.generatingFunction, ← mk_shefferPoly_eq_shefferExp
    h.constantCoeff_u, ← C_eq_natCast, coeff_C_mul,
    coeff_self_coeff_map_C_mul_shefferPoly f h.constantCoeff_u, h.constantCoeff_f, one_mul,
    ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Over a nontrivial `ℚ`-algebra, the `n`-th polynomial of a Sheffer sequence has degree `n`. -/
theorem IsSheffer.natDegree_eq [Nontrivial R] {p : ℕ → R[X]} {f u : PowerSeries R}
    (h : IsSheffer p f u) (n : ℕ) : (p n).natDegree = n :=
  le_antisymm (h.natDegree_le n)
    (le_natDegree_of_ne_zero (by rw [h.coeff_self n]; exact (h.isUnit_coeff_one_u.pow n).ne_zero))

/-- The leading coefficient of `p_n` is `(u'(0))ⁿ`. -/
theorem IsSheffer.leadingCoeff_eq {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u)
    (n : ℕ) : (p n).leadingCoeff = (PowerSeries.coeff 1 u) ^ n := by
  nontriviality R; rw [leadingCoeff, h.natDegree_eq n, h.coeff_self n]

/-- When `u'(0) = 1`, every polynomial in a Sheffer sequence is monic. -/
theorem IsSheffer.monic_of_coeff_one_eq_one {p : ℕ → R[X]} {f u : PowerSeries R}
    (h : IsSheffer p f u) (hu1 : PowerSeries.coeff 1 u = 1) (n : ℕ) : (p n).Monic := by
  rw [Monic, h.leadingCoeff_eq n, hu1, one_pow]

/-- Forward direction of the lowering characterization: a Sheffer sequence satisfies
`v(D) p_{n+1} = (n + 1) p_n`, where `v` is the compositional inverse of `u`. -/
theorem IsSheffer.aevalDerivative_succ {p : ℕ → R[X]} {f u : PowerSeries R}
    (h : IsSheffer p f u) (n : ℕ) :
    aevalDerivative (PowerSeries.substInvOfIsUnit u h.isUnit_coeff_one_u) (p (n + 1)) =
      ((n + 1 : ℕ) : R) • p n := by
  let v := PowerSeries.substInvOfIsUnit u h.isUnit_coeff_one_u
  have hv : v.subst u = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left u h.constantCoeff_u h.isUnit_coeff_one_u
  rw [← factorial_mul_coeff_egf p (n + 1), h.generatingFunction,
    ← mk_shefferPoly_eq_shefferExp h.constantCoeff_u, ← C_eq_natCast, ← smul_eq_C_mul, map_smul,
    aevalDerivative_coeff_map_C_mul_shefferPoly v f h.constantCoeff_u (n + 1), hv,
    PowerSeries.map_X, PowerSeries.coeff_succ_X_mul, mk_shefferPoly_eq_shefferExp h.constantCoeff_u,
    ← h.generatingFunction, smul_eq_C_mul, C_eq_natCast, Nat.factorial_succ, Nat.cast_mul,
    mul_assoc, factorial_mul_coeff_egf, ← C_eq_natCast, smul_eq_C_mul]

/-- **Characterization of Sheffer sequences** (Ismail, Theorem 10.1.4; DLMF 18.2.45–18.2.46).
Over any `ℚ`-algebra `R`, given `u` with `u(0) = 0` and `IsUnit (u'(0))`, a sequence `p` is
Sheffer for some `f` with `f(0) = 1` iff `p 0 = 1` and `v(D) p_{n+1} = (n + 1) p_n` for all `n`,
where `v = substInvOfIsUnit u hu1` is the compositional inverse of `u`. -/
theorem isSheffer_iff (p : ℕ → R[X]) (u : PowerSeries R)
    (hu0 : PowerSeries.constantCoeff u = 0) (hu1 : IsUnit (PowerSeries.coeff 1 u)) :
    (∃ f, IsSheffer p f u) ↔
      p 0 = 1 ∧
        ∀ n, aevalDerivative (PowerSeries.substInvOfIsUnit u hu1) (p (n + 1)) =
          ((n + 1 : ℕ) : R) • p n := by
  refine ⟨fun ⟨f, hf⟩ => ⟨hf.zero, hf.aevalDerivative_succ⟩, fun ⟨hp0, hlow⟩ => ?_⟩
  let f : PowerSeries R := egf fun n => (p n).eval 0
  let s : ℕ → R[X] := fun n =>
    (n ! : R[X]) * PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)
  have hs : IsSheffer s f u :=
    { constantCoeff_f := by simp [f, hp0]
      constantCoeff_u := hu0, isUnit_coeff_one_u := hu1
      generatingFunction := PowerSeries.egf_factorial_mul_coeff _ }
  have : HasUniqueDiv R := .of_module_rat R
  have heq : p = s := funext fun n => by
    induction n with
    | zero => rw [hp0, hs.zero]
    | succ n ih =>
      have hv1 : PowerSeries.coeff 1 (PowerSeries.substInvOfIsUnit u hu1) ∈ nonZeroDivisors R := by
        rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact (Units.isUnit _).mem_nonZeroDivisors
      have hconst := (aevalDerivative_eq_zero_iff
        (PowerSeries.constantCoeff_substInvOfIsUnit u hu1) hv1 (p (n + 1) - s (n + 1))).mp
        (by rw [map_sub, hlow n, hs.aevalDerivative_succ n, ih, sub_self])
      have heval : (p (n + 1)).eval 0 = (s (n + 1)).eval 0 := by
        rw [hs.eval_zero, factorial_mul_coeff_egf]
      rw [eval_sub, heval, sub_self, map_zero] at hconst
      exact sub_eq_zero.mp hconst
  exact ⟨f, heq ▸ hs⟩

/-- **Characterization of Appell sequences** (`u(t) = t`): `p` is Sheffer with `u = X` for some
`f` with `f(0) = 1` iff `p 0 = 1` and `p'_{n+1} = (n + 1) p_n` for all `n`. -/
theorem isSheffer_X_iff (p : ℕ → R[X]) :
    (∃ f, IsSheffer p f PowerSeries.X) ↔
      p 0 = 1 ∧ ∀ n, derivative (p (n + 1)) = ((n + 1 : ℕ) : R) • p n := by
  have hu1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.X : PowerSeries R)) := by simp
  simpa [(PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ PowerSeries.constantCoeff_X hu1
    PowerSeries.HasSubst.X' (PowerSeries.subst_X PowerSeries.HasSubst.X')).symm] using
    isSheffer_iff p PowerSeries.X PowerSeries.constantCoeff_X hu1

/-- For an Appell sequence (`u = t`), the lowering relation is `p'_{n+1} = (n + 1) p_n`. -/
theorem IsSheffer.derivative_succ_of_u_eq_X {p : ℕ → R[X]} {f : PowerSeries R}
    (h : IsSheffer p f PowerSeries.X) (n : ℕ) :
    derivative (p (n + 1)) = ((n + 1 : ℕ) : R) • p n :=
  ((isSheffer_X_iff p).mp ⟨f, h⟩).right n

/-! ## Classical Sheffer families -/

/-- The monomials `Xⁿ` form an Appell (Sheffer) sequence with `f = 1` and `u = X`. -/
theorem isSheffer_X_pow : IsSheffer (fun n => (X : R[X]) ^ n) 1 PowerSeries.X := by
  obtain ⟨f, hf⟩ := (isSheffer_X_iff (fun n => (X : R[X]) ^ n)).mpr
    ⟨pow_zero X, fun n => by rw [derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul]⟩
  have hfeq : f = 1 := by
    rw [hf.f_eq_egf_eval_zero]; ext n; cases n <;> simp [PowerSeries.coeff_one]
  exact hfeq ▸ hf

/-- The falling factorials `descPochhammer R n` form a Sheffer sequence with `f = 1` and
`u = log(1 + t)`, whose delta operator is the forward difference `exp(D) - 1`. -/
theorem isSheffer_descPochhammer : IsSheffer (descPochhammer R) 1 (PowerSeries.log R) := by
  have hu1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.log R)) := by
    rw [PowerSeries.coeff_one_log]; exact isUnit_one
  have hinv : PowerSeries.substInvOfIsUnit (PowerSeries.log R) hu1 = PowerSeries.exp R - 1 :=
    (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ PowerSeries.constantCoeff_log hu1
      PowerSeries.HasSubst.exp_sub_one (PowerSeries.subst_log_exp_sub_one R)).symm
  obtain ⟨f, hf⟩ := (isSheffer_iff (descPochhammer R) (PowerSeries.log R)
    PowerSeries.constantCoeff_log hu1).mpr ⟨descPochhammer_zero R, fun n => by
      rw [hinv, aevalDerivative_exp_sub_one, descPochhammer_succ_comp_X_add_one,
        add_sub_cancel_left, Nat.cast_smul_eq_nsmul]⟩
  have hfeq : f = 1 := by
    rw [hf.f_eq_egf_eval_zero]; ext n; cases n <;> simp [PowerSeries.coeff_one]
  exact hfeq ▸ hf

/-- The probabilists' Hermite polynomials `He_n`, mapped to any `ℚ`-algebra `R[X]`, form a Sheffer
(Appell) sequence with `u(t) = t` and `f(t) = exp(-t² / 2)`. -/
theorem isSheffer_hermite :
    IsSheffer (fun n => (Polynomial.hermite n).map (Int.castRingHom R))
      ((PowerSeries.exp R).subst ((-1 / 2 : ℚ) • PowerSeries.X ^ 2)) PowerSeries.X := by
  let q : PowerSeries R := (-1 / 2 : ℚ) • PowerSeries.X ^ 2
  have hq0 : PowerSeries.constantCoeff q = 0 := by simp [q]
  have hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  obtain ⟨f, hf⟩ := (isSheffer_X_iff (fun n => (Polynomial.hermite n).map (Int.castRingHom R))).mpr
    ⟨by simp, fun n => by
      rw [derivative_map, derivative_hermite_add_one, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_natCast, Polynomial.map_one, smul_eq_C_mul, C_eq_natCast, Nat.cast_add,
        Nat.cast_one]⟩
  have hdf : PowerSeries.derivative f = -PowerSeries.X * f := by
    rw [hf.f_eq_egf_eval_zero, derivative_egf, neg_mul, X_mul_egf, ← neg_one_smul R, ← egf_smul]
    congr 1; ext n; cases n with
    | zero => simp
    | succ m => rw [hermite_add_two]; simp
  have hdq : PowerSeries.derivative q = -PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_derivative]
    simp only [q, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, map_neg, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;>
      simp [← add_smul, show (-1 / 2 : ℚ) + (-1 / 2 : ℚ) = -1 by norm_num]
  have : HasUniqueDiv R := .of_module_rat R
  have hfeq : f = (PowerSeries.exp R).subst q :=
    PowerSeries.eq_of_mul_derivative_eq_mul (u := 1) (w := -PowerSeries.X) (by simp)
      (by rw [hf.constantCoeff_f, PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rwa [← PowerSeries.constantCoeff_eq]),
        PowerSeries.constantCoeff_exp, map_one])
      (by rw [one_mul, hdf])
      (by rw [one_mul, PowerSeries.derivative_subst hq, PowerSeries.derivative_exp, hdq]; ring)
  exact hfeq ▸ hf

end Sheffer

/-- The Bernoulli polynomials are a Sheffer (Appell) sequence with `u(t) = t` and
`f(t) = bernoulliPowerSeries ℚ` (which satisfies `f * (exp - 1) = X` by
`bernoulliPowerSeries_mul_exp_sub_one ℚ`). -/
theorem isSheffer_bernoulli :
    IsSheffer Polynomial.bernoulli (bernoulliPowerSeries ℚ) PowerSeries.X := by
  obtain ⟨f, hf⟩ := (isSheffer_X_iff Polynomial.bernoulli).mpr
    ⟨Polynomial.bernoulli_zero, fun n => by
      rw [Polynomial.derivative_bernoulli_add_one, smul_eq_C_mul, C_eq_natCast, Nat.cast_add,
        Nat.cast_one]⟩
  have hfeq : f = bernoulliPowerSeries ℚ := by
    rw [hf.f_eq_egf_eval_zero]; ext n; simp [bernoulliPowerSeries, div_eq_inv_mul]
  exact hfeq ▸ hf

/-- The formal coefficients of the Hermite Sheffer generating function agree with the analytic
exponential generating function `Polynomial.hasSum_hermite_generating_function`. -/
theorem hasSum_eval_coeff_hermite_sheffer (x t : ℂ) :
    HasSum (fun n : ℕ =>
      (PowerSeries.coeff n (PowerSeries.map Polynomial.C
            ((PowerSeries.exp ℂ).subst ((-1 / 2 : ℚ) • PowerSeries.X ^ 2)) *
          (PowerSeries.exp ℂ[X]).subst
            (PowerSeries.C (X : ℂ[X]) * PowerSeries.X))).eval x * t ^ n)
      (Complex.exp (x * t - t ^ 2 / 2)) := by
  have hsh := (isSheffer_hermite (R := ℂ)).generatingFunction
  convert Polynomial.hasSum_hermite_generating_function x t using 2 with n
  rw [← PowerSeries.map_X (f := (Polynomial.C : ℂ →+* ℂ[X])), ← hsh, coeff_egf,
    IsScalarTower.algebraMap_apply ℚ ℂ ℂ[X], Polynomial.algebraMap_eq, eval_mul, eval_C,
    ← algebraMap_int_eq, eval_map_algebraMap, map_div₀, map_one, map_natCast]
  ring

/-! ## Non-orthogonality of the Bernoulli polynomials -/

section BernoulliNonOrthogonal

/-- A monic three-term recurrence matching `B₂` and `B₃` already forces `α₀ = α₁ = α₂ = 1/2`,
`β₁ = 1/12`, and `β₂ = 1/6` (and hence also matches `B₀` and `B₁`), while leaving `α₃` and `β₃`
unconstrained. -/
theorem bernoulli_monicThreeTerm_three_params {α β : ℕ → ℚ}
    (h2 : Polynomial.bernoulli 2 = monicThreeTerm α β 2)
    (h3 : Polynomial.bernoulli 3 = monicThreeTerm α β 3) :
    α 0 = 1 / 2 ∧ α 1 = 1 / 2 ∧ α 2 = 1 / 2 ∧ β 1 = 1 / 12 ∧ β 2 = 1 / 6 := by
  have h3' : Polynomial.bernoulli 3 =
      (X - C (α 2)) * Polynomial.bernoulli 2 - C (β 2) * (X - C (α 0)) := by
    rwa [monicThreeTerm_add_two, ← h2, monicThreeTerm_one] at h3
  have hev3 (q : ℚ) := congrArg (eval q) h3'
  have h3_0 := hev3 0; have h3_1 := hev3 1; have h3_h := hev3 2⁻¹
  simp only [eval_sub, eval_mul, eval_X, eval_C, Polynomial.bernoulli_eval_zero,
    Polynomial.bernoulli_eval_one, _root_.bernoulli_three, _root_.bernoulli_two,
    bernoulli'_three, bernoulli'_two, bernoulli_eval_inv_two_eq_zero_of_odd (by decide : Odd 3),
    bernoulli_eval_inv_two 2] at h3_0 h3_1 h3_h
  norm_num at h3_0 h3_1 h3_h
  have ha2 : α 2 = 1 / 2 := by linarith
  have hb2 : β 2 = 1 / 6 := by linarith
  have ha0 : α 0 = 1 / 2 := by rw [ha2, hb2] at h3_0; linarith
  have h2' : Polynomial.bernoulli 2 = (X - C (α 1)) * (X - C (1 / 2 : ℚ)) - C (β 1) := by
    simpa [monicThreeTerm_two, ha0] using h2
  have h2_0 := congrArg (eval 0) h2'; have h2_1 := congrArg (eval 1) h2'
  simp only [eval_sub, eval_mul, eval_X, eval_C, Polynomial.bernoulli_eval_zero,
    Polynomial.bernoulli_eval_one, _root_.bernoulli_two, bernoulli'_two] at h2_0 h2_1
  exact ⟨ha0, by linarith, ha2, by linarith, hb2⟩

/-- Over any nontrivial `ℚ`-algebra `R`, the Bernoulli polynomials satisfy no monic three-term
recurrence through degree `4`. -/
theorem not_exists_monicThreeTerm_bernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] :
    ¬ ∃ α β : ℕ → R, ∀ n ≤ 4,
      (Polynomial.bernoulli n).map (algebraMap ℚ R) = monicThreeTerm α β n := by
  rintro ⟨α, β, h⟩
  have hrec := h 4 le_rfl
  rw [monicThreeTerm_add_two, ← h 3 (by omega), ← h 2 (by omega)] at hrec
  have hev (q : ℚ) :
      algebraMap ℚ R ((Polynomial.bernoulli 4).eval q) =
        (algebraMap ℚ R q - α 3) * algebraMap ℚ R ((Polynomial.bernoulli 3).eval q) -
          β 3 * algebraMap ℚ R ((Polynomial.bernoulli 2).eval q) := by
    have := congrArg (eval (algebraMap ℚ R q)) hrec
    simpa only [eval_sub, eval_mul, eval_X, eval_C, eval_map, Polynomial.eval₂_hom] using this
  have h0 := hev 0; have hh := hev 2⁻¹
  simp only [Polynomial.bernoulli_eval_zero, _root_.bernoulli_four, _root_.bernoulli_three,
    _root_.bernoulli_two, bernoulli_eval_inv_two 4, bernoulli_eval_inv_two 2,
    bernoulli_eval_inv_two_eq_zero_of_odd (by decide : Odd 3)] at h0 hh
  norm_num at h0 hh
  have h1 : algebraMap ℚ R (-(1 / 30)) + algebraMap ℚ R 2 * algebraMap ℚ R (7 / 240) =
      algebraMap ℚ R (1 / 40 : ℚ) := by rw [← map_mul, ← map_add]; congr 1; norm_num
  have h2 : algebraMap ℚ R (1 / 6 : ℚ) = algebraMap ℚ R 2 * algebraMap ℚ R (1 / 12) := by
    rw [← map_mul]; congr 1; norm_num
  have hzero : algebraMap ℚ R (1 / 40 : ℚ) = 0 := by
    rw [map_neg] at h1
    linear_combination -h1 - h0 + algebraMap ℚ R 2 * hh - β 3 * h2
  exact not_isUnit_zero (hzero ▸ (IsUnit.mk0 (1 / 40 : ℚ) (by norm_num)).map (algebraMap ℚ R))

/-- The Bernoulli polynomials are not orthogonal for any nonzero finite measure with finite
fourth moment. -/
theorem not_isOrthogonal_bernoulli_of_ne_zero {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (h4 : Integrable (fun x : ℝ => x ^ 4) μ) :
    ¬ IsOrthogonal μ (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) := by
  intro horth
  let B (n : ℕ) : ℝ[X] := (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)
  have hpow : ∀ k < 5, Integrable (fun x : ℝ => x ^ k) μ := fun k hk =>
    integrable_pow_of_integrable_pow_two_mul (k := 2) (by omega) h4
  have hd (n : ℕ) : (B n).degree ≤ (n : WithBot ℕ) :=
    degree_map_le.trans (degree_le_natDegree.trans (by simp))
  have hint (i j : ℕ) (hij : i + j < 5) :
      Integrable (fun x : ℝ => (B i).eval x * (B j).eval x) μ := by
    simpa only [eval_mul, id] using integrable_eval_of_degree_lt (g := id) hpow (q := B i * B j)
      ((degree_mul_le _ _).trans_lt ((add_le_add (hd i) (hd j)).trans_lt (by exact_mod_cast hij)))
  have hid : B 0 * B 4 - B 1 * B 3 + C (1 / 4 : ℝ) * (B 0 * B 2) = C (1 / 120 : ℝ) := by
    have hq : Polynomial.bernoulli 0 * Polynomial.bernoulli 4 -
        Polynomial.bernoulli 1 * Polynomial.bernoulli 3 +
        C (1 / 4 : ℚ) * (Polynomial.bernoulli 0 * Polynomial.bernoulli 2) = C (1 / 120 : ℚ) := by
      refine Polynomial.funext fun x => ?_
      simp only [eval_add, eval_sub, eval_mul, eval_C, Polynomial.bernoulli, eval_monomial,
        sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceSub,
        _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two, _root_.bernoulli_three,
        _root_.bernoulli_four]
      norm_num [Nat.choose]; ring
    simpa [B] using congrArg (Polynomial.map (algebraMap ℚ ℝ)) hq
  have hint0 : ∫ _ : ℝ, (1 / 120 : ℝ) ∂μ = 0 := by
    have heq : (fun _ : ℝ => (1 / 120 : ℝ)) = fun x =>
        ((B 0).eval x * (B 4).eval x - (B 1).eval x * (B 3).eval x) +
          (1 / 4 : ℝ) * ((B 0).eval x * (B 2).eval x) := funext fun x => by
      simpa only [eval_add, eval_sub, eval_mul, eval_C] using (congrArg (eval x) hid).symm
    have hsub : Integrable (fun x : ℝ =>
        (B 0).eval x * (B 4).eval x - (B 1).eval x * (B 3).eval x) μ :=
      (hint 0 4 (by omega)).sub (hint 1 3 (by omega))
    have hmul : Integrable (fun x : ℝ => (1 / 4 : ℝ) * ((B 0).eval x * (B 2).eval x)) μ :=
      (hint 0 2 (by omega)).const_mul _
    rw [heq, integral_add hsub hmul,
      integral_sub (hint 0 4 (by omega)) (hint 1 3 (by omega)), integral_const_mul]
    have h04 := horth.pairing_eq_zero 0 4 (by decide)
    have h13 := horth.pairing_eq_zero 1 3 (by decide)
    have h02 := horth.pairing_eq_zero 0 2 (by decide)
    simp only [pairing_def] at h04 h13 h02
    rw [h04, h13, h02]; ring
  rw [integral_const, smul_eq_mul] at hint0
  have hreal : μ.real Set.univ = 0 := by linarith
  exact hμ (Measure.measure_univ_eq_zero.mp
    ((measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal))

/-- **Non-orthogonality of the Bernoulli polynomials** (DLMF Section 18.2(xii)). The Bernoulli
polynomials are not orthogonal for any orthogonality measure. -/
theorem not_isOrthogonal_bernoulli :
    ¬ ∃ μ : Measure ℝ, IsOrthogonalityMeasure μ ∧
      IsOrthogonal μ (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) := fun ⟨_, hμ, h⟩ =>
  have : IsFiniteMeasure _ := hμ.isFiniteMeasure
  not_isOrthogonal_bernoulli_of_ne_zero (by rintro rfl; exact hμ.support_infinite (by simp))
    (hμ.integrable_pow 4) h

end BernoulliNonOrthogonal

/-! ## Explicit checks and sharpness examples -/

section Checks

/-- Degree-4 Bernoulli constant-term check: the constant term of `(X - 1/2) B₃ - (1/4) B₂` is
`-1/24`, whereas `B₄(0) = -1/30`. -/
example : ((X - C (1 / 2 : ℚ)) * Polynomial.bernoulli 3 -
      C (1 / 4 : ℚ) * Polynomial.bernoulli 2).eval 0 = -1 / 24 ∧
    (Polynomial.bernoulli 4).eval 0 = -1 / 30 :=
  ⟨by simp [Polynomial.bernoulli_eval_zero, _root_.bernoulli_three, Polynomial.bernoulli_two]
      norm_num,
    by rw [Polynomial.bernoulli_eval_zero, _root_.bernoulli_four]; norm_num⟩

/-- Hermite and Bernoulli lowering checks: `v(D) = D` with `He'_{n+1} = (n + 1) He_n` and
`B'_{n+1} = (n + 1) B_n`. -/
example (n : ℕ) :
    aevalDerivative PowerSeries.X ((Polynomial.hermite (n + 1)).map (Int.castRingHom ℚ)) =
        ((n + 1 : ℕ) : ℚ) • (Polynomial.hermite n).map (Int.castRingHom ℚ) ∧
      aevalDerivative PowerSeries.X (Polynomial.bernoulli (n + 1)) =
        ((n + 1 : ℕ) : ℚ) • Polynomial.bernoulli n :=
  ⟨by simpa using (isSheffer_hermite (R := ℚ)).derivative_succ_of_u_eq_X n,
    by simpa using isSheffer_bernoulli.derivative_succ_of_u_eq_X n⟩

/-- Sharpness of `μ ≠ 0` in `not_isOrthogonal_bernoulli_of_ne_zero`: for the zero measure, the
Bernoulli polynomials are vacuously orthogonal. -/
example :
    IsOrthogonal (0 : Measure ℝ) (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) where
  natDegree_eq n := by
    have hm : (Polynomial.bernoulli n).Monic :=
      isSheffer_bernoulli.monic_of_coeff_one_eq_one PowerSeries.coeff_one_X n
    rw [hm.natDegree_map, Polynomial.natDegree_bernoulli]
  ne_zero n :=
    ((isSheffer_bernoulli.monic_of_coeff_one_eq_one PowerSeries.coeff_one_X n).map _).ne_zero
  pairing_eq_zero _ _ _ := by simp [pairing_def]

/-- Sharpness of `PowerSeries.coeff 1 v ∈ nonZeroDivisors R`, `PowerSeries.constantCoeff v = 0`,
and `HasUniqueDiv R` in `aevalDerivative_eq_zero_iff`: `D² X = 0` while `(1 + D) 1 ≠ 0`, and in
characteristic `2`, `D(X²) = 0`. -/
example :
    (aevalDerivative (PowerSeries.X ^ 2 : PowerSeries ℚ) (X : ℚ[X]) = 0 ∧
        (X : ℚ[X]) ≠ C ((X : ℚ[X]).eval 0)) ∧
      aevalDerivative (1 + PowerSeries.X : PowerSeries ℚ) (1 : ℚ[X]) ≠ 0 ∧
      (aevalDerivative (PowerSeries.X : PowerSeries (ZMod 2)) (X ^ 2 : (ZMod 2)[X]) = 0 ∧
        (X ^ 2 : (ZMod 2)[X]) ≠ C ((X ^ 2 : (ZMod 2)[X]).eval 0)) := by
  refine ⟨⟨by rw [pow_two, map_mul, mul_apply_eq_comp]; simp, fun h => ?_⟩, ?_,
    ⟨by rw [aevalDerivative_X, derivative_X_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      C_0, zero_mul], fun h => ?_⟩⟩
  · have := congrArg (fun p : ℚ[X] => p.coeff 1) h; simp at this
  · simp [aevalDerivative_X]
  · have := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h; simp at this

/-- Sharpness of `p 0 = 1` in `isSheffer_iff`: the zero sequence satisfies the lowering relation
yet is not Sheffer. -/
example : (∀ n, aevalDerivative (PowerSeries.X : PowerSeries ℚ) (0 : ℚ[X]) =
      ((n + 1 : ℕ) : ℚ) • (0 : ℚ[X])) ∧ ¬ ∃ f, IsSheffer (fun _ => (0 : ℚ[X])) f PowerSeries.X :=
  ⟨fun _ => by simp, fun ⟨_, hf⟩ => zero_ne_one hf.zero⟩

end Checks

end TauCeti
