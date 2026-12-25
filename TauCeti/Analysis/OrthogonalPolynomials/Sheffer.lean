/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.Analysis.OrthogonalPolynomials.System
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Data.ZMod.Basic
import TauCeti.Analysis.OrthogonalPolynomials.MonicRecurrence
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Sheffer sequences, delta operators, and Bernoulli non-orthogonality

Given a formal power series `v(t) = ∑ v_k tᵏ` over a commutative ring `R`, the operator
`v(D) = ∑ v_k Dᵏ` (`derivativeAction v`) acts on `R[X]` as a finite sum. It is `R`-linear,
multiplicative in `v`, and commutes with translations `p ↦ p(X + a)`. Over a `ℚ`-algebra `R`,
when `v(0) = 0` and `v'(0)` is a unit, `v(D)` is a *delta operator*: it sends `X` to the constant
`v'(0)`, lowers positive degree by one, and has the constants as its kernel. For
`v(t) = exp(t) - 1`, Taylor's theorem identifies `v(D)` with `p ↦ p(X + 1) - p`.

Over a `ℚ`-algebra `R`, a sequence `p : ℕ → R[X]` is a *Sheffer sequence* (`IsSheffer p f u`)
for power series `f, u` with `f(0) = 1`, `u(0) = 0`, and `u'(0)` a unit if
`∑ p_n(X) tⁿ / n! = f(t) exp(X u(t))` in `PowerSeries R[X]` (DLMF 18.2.45). Since `D` acts on
`exp(X u(t))` as multiplication by `u(t)`, `v(D)` for `v = u⁻¹` acts as multiplication by `t`,
yielding `isSheffer_iff` (Ismail, Theorem 10.1.4; DLMF 18.2.45–18.2.46): `p` is Sheffer for
some `f` with `f(0) = 1` iff `p 0 = 1` and `v(D) p_{n+1} = (n + 1) p_n` for all `n`.

Specializing to `u(t) = t` gives the Appell sequences: the monomials `Xⁿ`, the Bernoulli
polynomials `Polynomial.bernoulli`, and the probabilists' Hermite polynomials `Polynomial.hermite`
(with `f(t) = exp(-t² / 2)`, agreeing with `Polynomial.hasSum_hermite_generating_function`).
Taking `u(t) = log(1 + t)` gives the falling factorials `descPochhammer`. Finally, the Bernoulli
polynomials fail the monic three-term recurrence at degree `4`, so they are not orthogonal for any
orthogonality measure (`not_isOrthogonal_bernoulli`; DLMF Section 18.2(xii)).

## Main definitions and results

* `TauCeti.derivativeAction`, `derivativeAction_mul`, `derivativeAction_comp_X_add_C`,
  `natDegree_derivativeAction_eq`, `leadingCoeff_derivativeAction_eq`,
  `derivativeAction_eq_zero_iff`, `derivativeAction_rescale_exp`, `derivativeAction_exp_sub_one`.
* `TauCeti.IsSheffer`, `isSheffer_iff`, `isSheffer_X_iff`.
* `isSheffer_X_pow`, `isSheffer_descPochhammer`, `isSheffer_bernoulli`, `isSheffer_hermite`,
  `hasSum_eval_coeff_hermite_sheffer`.
* `bernoulli_monicThreeTerm_three_params`, `not_exists_monicThreeTerm_bernoulli`,
  `not_isOrthogonal_bernoulli_of_four_le_encard`, `not_isOrthogonal_bernoulli`.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, Chapter 10, Theorems 10.1.1 and 10.1.4.
* S. Roman, *The Umbral Calculus*, Academic Press, 1984, Chapter 2.
* *NIST Digital Library of Mathematical Functions*, Section 18.2(xii), equations 18.2.45–18.2.46.
-/

public section

open Finset MeasureTheory Polynomial
open scoped Nat

namespace TauCeti

open OrthogonalPolynomials

/-! ## The derivative operator `v(D)` -/

section DerivativeAction

variable {R : Type*} [CommRing R]

/-- The operator `v(D) = ∑_{k ≤ deg p} v_k Dᵏ` on `R[X]`, for a formal power series `v`. -/
noncomputable def derivativeAction (v : PowerSeries R) (p : R[X]) : R[X] :=
  ∑ k ∈ range (p.natDegree + 1), C (PowerSeries.coeff k v) * derivative^[k] p

/-- Any summation upper bound `N ≥ deg p` computes `derivativeAction v p`. -/
theorem derivativeAction_eq_sum_of_natDegree_le (v : PowerSeries R) {p : R[X]} {N : ℕ}
    (hN : p.natDegree ≤ N) :
    derivativeAction v p = ∑ k ∈ range (N + 1), C (PowerSeries.coeff k v) * derivative^[k] p := by
  rw [derivativeAction]
  refine sum_subset (range_mono (Nat.add_le_add_right hN 1)) fun k _ hk => ?_
  rw [mem_range, not_lt] at hk; rw [iterate_derivative_eq_zero (Nat.lt_of_succ_le hk), mul_zero]

private theorem iterate_derivative_add (p q : R[X]) (k : ℕ) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k with
  | zero => rfl
  | succ _ ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

@[simp] theorem derivativeAction_zero (v : PowerSeries R) : derivativeAction v 0 = 0 := by
  simp [derivativeAction]

theorem derivativeAction_add (v : PowerSeries R) (p q : R[X]) :
    derivativeAction v (p + q) = derivativeAction v p + derivativeAction v q := by
  rw [derivativeAction_eq_sum_of_natDegree_le v (natDegree_add_le p q),
    derivativeAction_eq_sum_of_natDegree_le v (le_max_left p.natDegree q.natDegree),
    derivativeAction_eq_sum_of_natDegree_le v (le_max_right p.natDegree q.natDegree),
    ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [iterate_derivative_add, mul_add]

theorem derivativeAction_smul (v : PowerSeries R) (r : R) (p : R[X]) :
    derivativeAction v (r • p) = r • derivativeAction v p := by
  rw [derivativeAction_eq_sum_of_natDegree_le v (natDegree_smul_le r p), derivativeAction, smul_sum]
  exact sum_congr rfl fun k _ => by rw [iterate_derivative_smul, mul_smul_comm]

theorem derivativeAction_C_mul (v : PowerSeries R) (r : R) (p : R[X]) :
    derivativeAction v (C r * p) = C r * derivativeAction v p := by
  simpa [smul_eq_C_mul] using derivativeAction_smul v r p

theorem derivativeAction_sub (v : PowerSeries R) (p q : R[X]) :
    derivativeAction v (p - q) = derivativeAction v p - derivativeAction v q := by
  rw [sub_eq_add_neg, derivativeAction_add,
    show derivativeAction v (-q) = -derivativeAction v q by
      simpa using derivativeAction_smul v (-1) q, ← sub_eq_add_neg]

@[simp] theorem derivativeAction_C (v : PowerSeries R) (r : R) :
    derivativeAction v (C r) = C (PowerSeries.constantCoeff v * r) := by
  simp [derivativeAction, PowerSeries.coeff_zero_eq_constantCoeff]

theorem derivativeAction_C_of_constantCoeff_zero {v : PowerSeries R}
    (hv : PowerSeries.constantCoeff v = 0) (r : R) : derivativeAction v (C r) = 0 := by simp [hv]

theorem derivativeAction_X (v : PowerSeries R) :
    derivativeAction v X = C (PowerSeries.constantCoeff v) * X + C (PowerSeries.coeff 1 v) := by
  rw [derivativeAction_eq_sum_of_natDegree_le v natDegree_X_le]
  simp [sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Delta-operator action on `X`: if `v(0) = 0`, then `v(D) X = v'(0)` is a constant. -/
theorem derivativeAction_X_of_constantCoeff_zero {v : PowerSeries R}
    (hv : PowerSeries.constantCoeff v = 0) : derivativeAction v X = C (PowerSeries.coeff 1 v) := by
  simp [derivativeAction_X, hv]

@[simp] theorem derivativeAction_one_series (p : R[X]) : derivativeAction 1 p = p := by
  rw [derivativeAction, sum_eq_single 0] <;> simp +contextual [PowerSeries.coeff_one]

@[simp] theorem derivativeAction_X_series (p : R[X]) :
    derivativeAction PowerSeries.X p = derivative p := by
  rw [derivativeAction_eq_sum_of_natDegree_le PowerSeries.X (Nat.le_max_right 1 p.natDegree),
    sum_eq_single 1]
  · simp
  · intro k _ hk; simp [PowerSeries.coeff_X, hk]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_of_le (le_max_left 1 p.natDegree))) h

theorem derivativeAction_add_series (v w : PowerSeries R) (p : R[X]) :
    derivativeAction (v + w) p = derivativeAction v p + derivativeAction w p := by
  simp [derivativeAction, map_add, add_mul, sum_add_distrib]

theorem derivativeAction_sub_series (v w : PowerSeries R) (p : R[X]) :
    derivativeAction (v - w) p = derivativeAction v p - derivativeAction w p := by
  simp [derivativeAction, map_sub, sub_mul, sum_sub_distrib]

/-- The action `v ↦ v(D)` is multiplicative: `(v * w)(D) p = v(D) (w(D) p)`. -/
theorem derivativeAction_mul (v w : PowerSeries R) (p : R[X]) :
    derivativeAction (v * w) p = derivativeAction v (derivativeAction w p) := by
  have hdeg : (derivativeAction w p).natDegree ≤ p.natDegree :=
    (natDegree_sum_le _ _).trans (Finset.sup_le fun k _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative p k).trans (Nat.sub_le _ _)))
  symm
  rw [derivativeAction_eq_sum_of_natDegree_le v hdeg, derivativeAction]
  simp only [iterate_derivative_sum, iterate_derivative_C_mul, mul_sum,
    mul_left_comm (C (PowerSeries.coeff _ v)), ← mul_assoc, ← C_mul, ← Function.iterate_add_apply]
  rw [← sum_product', ← sum_subset (filter_subset (fun y : ℕ × ℕ => y.fst + y.snd ≤ p.natDegree) _)
    (fun y hy hyn => by
      simp only [mem_filter, not_and, not_le] at hyn
      rw [iterate_derivative_eq_zero (hyn hy), mul_zero]), derivativeAction]
  simp only [PowerSeries.coeff_mul, map_sum, sum_mul]
  rw [sum_sigma']
  refine Finset.sum_nbij' (fun y => ⟨y.fst + y.snd, (y.fst, y.snd)⟩)
    (fun x => (x.snd.fst, x.snd.snd)) ?_ ?_ (fun _ _ => rfl) ?_ (fun _ _ => by simp [mul_comm])
  · intro y hy; simp only [mem_filter, mem_product, mem_range, mem_sigma, mem_antidiagonal] at hy ⊢
    exact ⟨by omega, trivial⟩
  · intro x hx; simp only [mem_filter, mem_product, mem_range, mem_sigma, mem_antidiagonal] at hx ⊢
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro x hx; simp only [mem_sigma, mem_antidiagonal] at hx
    rcases hx with ⟨_, hsum⟩; ext <;> simp [hsum]

private theorem iterate_derivative_comp_X_add_C (p : R[X]) (a : R) (k : ℕ) :
    derivative^[k] (p.comp (X + C a)) = (derivative^[k] p).comp (X + C a) := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    simp only [Function.iterate_succ_apply', ih, derivative_comp, derivative_add, derivative_X,
      derivative_C, add_zero, one_mul]

/-- Every operator `v(D)` commutes with polynomial translations `p ↦ p(X + a)`. -/
theorem derivativeAction_comp_X_add_C (v : PowerSeries R) (p : R[X]) (a : R) :
    derivativeAction v (p.comp (X + C a)) = (derivativeAction v p).comp (X + C a) := by
  rw [derivativeAction_eq_sum_of_natDegree_le v
      (le_max_left (p.comp (X + C a)).natDegree p.natDegree),
    derivativeAction_eq_sum_of_natDegree_le v
      (le_max_right (p.comp (X + C a)).natDegree p.natDegree), Polynomial.sum_comp]
  exact sum_congr rfl fun k _ => by rw [mul_comp, C_comp, iterate_derivative_comp_X_add_C]

/-- Coefficient formula for `derivativeAction v p`. -/
theorem coeff_derivativeAction (v : PowerSeries R) (p : R[X]) (m : ℕ) :
    (derivativeAction v p).coeff m =
      ∑ k ∈ range (p.natDegree + 1),
        PowerSeries.coeff k v * ((m + k).descFactorial k • p.coeff (m + k)) := by
  simp [derivativeAction, coeff_iterate_derivative]

/-- When `v(0) = 0`, `v(D)` lowers positive degree by at least `1`. -/
theorem natDegree_derivativeAction_le {v : PowerSeries R} (hv0 : PowerSeries.constantCoeff v = 0)
    (p : R[X]) : (derivativeAction v p).natDegree ≤ p.natDegree - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_
  rw [coeff_derivativeAction]
  refine sum_eq_zero fun k _ => ?_
  rcases k with _ | k
  · simp [PowerSeries.coeff_zero_eq_constantCoeff, hv0]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, mul_zero]

/-- When `v(0) = 0`, the `(deg p - 1)`-th coefficient of `v(D) p` is
`v'(0) * deg p * leadingCoeff p`. -/
theorem coeff_derivativeAction_pred_eq {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (p : R[X]) :
    (derivativeAction v p).coeff (p.natDegree - 1) =
      PowerSeries.coeff 1 v * (p.natDegree : R) * p.leadingCoeff := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · rw [eq_C_of_natDegree_eq_zero h0, derivativeAction_C_of_constantCoeff_zero hv0, coeff_zero,
      natDegree_C, Nat.cast_zero, mul_zero, zero_mul]
  · rw [coeff_derivativeAction, sum_eq_single 1]
    · rw [Nat.sub_add_cancel hp, Nat.descFactorial_one, nsmul_eq_mul, coeff_natDegree, mul_assoc]
    · intro k _ hk; rcases k with _ | _ | k
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hv0]
      · exact absurd rfl hk
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, mul_zero]
    · intro h; exact absurd (mem_range.2 (by omega)) h

section QAlgebra

variable [Algebra ℚ R]

private theorem isUnit_natCast_of_pos {n : ℕ} (hn : 0 < n) : IsUnit (n : R) := by
  simpa using (IsUnit.mk0 (n : ℚ) (Nat.cast_ne_zero.2 hn.ne')).map (algebraMap ℚ R)

private theorem coeff_derivativeAction_pred_ne_zero {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : IsUnit (PowerSeries.coeff 1 v))
    {p : R[X]} (hp : 0 < p.natDegree) : (derivativeAction v p).coeff (p.natDegree - 1) ≠ 0 := by
  rw [coeff_derivativeAction_pred_eq hv0 p]
  exact fun h => leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hp)
    ((hv1.mul (isUnit_natCast_of_pos hp)).mul_right_eq_zero.1 h)

/-- Over a `ℚ`-algebra, a delta operator satisfies `deg (v(D) p) = deg p - 1`. -/
theorem natDegree_derivativeAction_eq {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : IsUnit (PowerSeries.coeff 1 v)) (p : R[X]) :
    (derivativeAction v p).natDegree = p.natDegree - 1 := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · rw [eq_C_of_natDegree_eq_zero h0, derivativeAction_C_of_constantCoeff_zero hv0, natDegree_zero,
      natDegree_C]
  · exact le_antisymm (natDegree_derivativeAction_le hv0 p)
      (le_natDegree_of_ne_zero (coeff_derivativeAction_pred_ne_zero hv0 hv1 hp))

/-- Over a `ℚ`-algebra, a delta operator multiplies the leading coefficient of `p` by
`v'(0) * deg p`. -/
theorem leadingCoeff_derivativeAction_eq {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : IsUnit (PowerSeries.coeff 1 v)) (p : R[X]) :
    (derivativeAction v p).leadingCoeff =
      PowerSeries.coeff 1 v * (p.natDegree : R) * p.leadingCoeff := by
  rw [leadingCoeff, natDegree_derivativeAction_eq hv0 hv1 p, coeff_derivativeAction_pred_eq hv0 p]

/-- Over a `ℚ`-algebra, the kernel of a delta operator consists precisely of the constants. -/
theorem derivativeAction_eq_zero_iff {v : PowerSeries R}
    (hv0 : PowerSeries.constantCoeff v = 0) (hv1 : IsUnit (PowerSeries.coeff 1 v)) (p : R[X]) :
    derivativeAction v p = 0 ↔ p = C (p.eval 0) := by
  refine ⟨fun h => ?_, fun h => by rw [h, derivativeAction_C_of_constantCoeff_zero hv0]⟩
  rw [← coeff_zero_eq_eval_zero]
  refine eq_C_of_natDegree_eq_zero (by_contra fun hp => ?_)
  exact coeff_derivativeAction_pred_ne_zero hv0 hv1 (Nat.pos_of_ne_zero hp) (by rw [h, coeff_zero])

/-- Taylor's theorem in operator form: over a `ℚ`-algebra, `exp(a D) p = p(X + a)`. -/
theorem derivativeAction_rescale_exp (a : R) (p : R[X]) :
    derivativeAction (PowerSeries.rescale a (PowerSeries.exp R)) p = p.comp (X + C a) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [derivativeAction_add, add_comp, ihp, ihq]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, derivativeAction_C_mul, mul_comp, C_comp, X_pow_comp,
      add_comm X (C a)]
    congr 1
    rw [derivativeAction_eq_sum_of_natDegree_le _ (natDegree_X_pow_le n), add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, iterate_derivative_X_pow_eq_C_mul,
      ← mul_assoc, ← C_mul, ← C_pow, ← C_eq_natCast,
      show (n.descFactorial k : R) = algebraMap ℚ R (k ! * n.choose k) by
        rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, map_natCast],
      mul_assoc, ← map_mul,
      show (1 / (k ! : ℚ)) * ((k ! : ℚ) * (n.choose k : ℚ)) = (n.choose k : ℚ) by
        have : (k ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k); field_simp,
      map_natCast, C_mul]; ring

/-- Over a `ℚ`-algebra, `(exp(D) - 1) p = p(X + 1) - p` is the polynomial forward difference. -/
theorem derivativeAction_exp_sub_one (p : R[X]) :
    derivativeAction (PowerSeries.exp R - 1) p = p.comp (X + 1) - p := by
  rw [derivativeAction_sub_series, derivativeAction_one_series]
  simpa using congrArg (· - p) (derivativeAction_rescale_exp (1 : R) p)

end QAlgebra

end DerivativeAction

/-! ## Sheffer sequences and the lowering characterization -/

section ShefferHelpers

variable {R : Type*} [CommRing R]

private theorem hasSubst_C_X_mul_map_C {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0) :
    PowerSeries.HasSubst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' <| by
    rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_zero, mul_zero]

private theorem coeff_pow_eq_zero_of_lt {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0)
    {n d : ℕ} (h : n < d) : PowerSeries.coeff n (u ^ d) = 0 :=
  PowerSeries.X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hu0) d) n h

private theorem coeff_pow_self {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : PowerSeries.coeff n (u ^ n) = (PowerSeries.coeff 1 u) ^ n := by
  obtain ⟨w, hw⟩ := PowerSeries.X_dvd_iff.2 hu0
  have hw0 : PowerSeries.constantCoeff w = PowerSeries.coeff 1 u := by
    simpa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff] using
      (congrArg (PowerSeries.coeff 1) hw).symm
  conv_lhs => rw [hw]
  rw [mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hw0]

end ShefferHelpers

section Sheffer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- A sequence of polynomials `p : ℕ → R[X]` over a `ℚ`-algebra `R` is a *Sheffer sequence*
for `(f, u)` (normalized so that `f(0) = 1`) if `u(0) = 0`, `u'(0)` is a unit, and
`∑ p_n(X) tⁿ / n! = f(t) exp(X u(t))` in `PowerSeries R[X]` (DLMF 18.2.45). -/
structure IsSheffer (p : ℕ → R[X]) (f u : PowerSeries R) : Prop where
  /-- The normalizing series has constant term `1`, so `p 0 = 1`. -/
  constantCoeff_f : PowerSeries.constantCoeff f = 1
  /-- The compositional series has zero constant term. -/
  constantCoeff_u : PowerSeries.constantCoeff u = 0
  /-- The linear coefficient `u'(0)` is a unit, so `u` has a compositional inverse. -/
  isUnit_coeff_one_u : IsUnit (PowerSeries.coeff 1 u)
  /-- The exponential generating function identity `∑ p_n(X) tⁿ / n! = f(t) exp(X u(t))`. -/
  generatingFunction :
    PowerSeries.mk (fun n => (n ! : ℚ)⁻¹ • p n) = PowerSeries.map Polynomial.C f *
      (PowerSeries.exp R[X]).subst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u)

private noncomputable abbrev shefferExp (u : PowerSeries R) : PowerSeries R[X] :=
  (PowerSeries.exp R[X]).subst (PowerSeries.C (X : R[X]) * PowerSeries.map Polynomial.C u)

private theorem coeff_shefferExp {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0)
    (n : ℕ) : PowerSeries.coeff n (shefferExp u) = ∑ d ∈ range (n + 1),
      C (algebraMap ℚ R (1 / (d ! : ℚ)) * PowerSeries.coeff n (u ^ d)) * X ^ d := by
  rw [shefferExp, PowerSeries.coeff_subst' (hasSubst_C_X_mul_map_C hu0),
    finsum_eq_sum_of_support_subset _ (s := range (n + 1))]
  · refine sum_congr rfl fun d _ => ?_
    rw [PowerSeries.coeff_exp, mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, smul_eq_mul, IsScalarTower.algebraMap_apply ℚ R R[X],
      Polynomial.algebraMap_eq, C_mul]; ring
  · intro d hd; simp only [Function.mem_support, ne_eq, Finset.mem_coe, mem_range] at hd ⊢
    by_contra hlt
    exact hd (by rw [mul_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_map, coeff_pow_eq_zero_of_lt hu0 (by omega), map_zero, mul_zero, smul_zero])

private theorem natDegree_coeff_shefferExp_le {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (PowerSeries.coeff n (shefferExp u)).natDegree ≤ n :=
  coeff_shefferExp hu0 n ▸ (natDegree_sum_le _ _).trans (Finset.sup_le fun d hd =>
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le d)).trans
      (Nat.lt_succ_iff.1 (mem_range.1 hd)))

private theorem natDegree_coeff_map_C_mul_shefferExp_le (f : PowerSeries R) {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)).natDegree ≤ n := by
  rw [PowerSeries.coeff_mul]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x hx => ?_)
  dsimp only [Function.comp_apply]; rw [PowerSeries.coeff_map]
  exact (natDegree_C_mul_le _ _).trans ((natDegree_coeff_shefferExp_le hu0 x.snd).trans
    (by have := Finset.mem_antidiagonal.1 hx; omega))

private theorem coeff_self_coeff_map_C_mul_shefferExp (f : PowerSeries R) {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)).coeff n =
      PowerSeries.constantCoeff f * algebraMap ℚ R (1 / (n ! : ℚ)) *
        (PowerSeries.coeff 1 u) ^ n := by
  rw [PowerSeries.coeff_mul, finsetSum_coeff, sum_eq_single (0, n)]
  · rw [PowerSeries.coeff_map, coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_shefferExp hu0, finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul, coeff_X_pow_self, mul_one, coeff_pow_self hu0, mul_assoc]
    · intro d _ hdn; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hdn), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self n)) h
  · intro x hx hx0
    have hlt : x.snd < n := by
      have := Finset.mem_antidiagonal.1 hx; by_contra; exact hx0 (Prod.ext (by omega) (by omega))
    rw [PowerSeries.coeff_map, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt ((natDegree_coeff_shefferExp_le hu0 x.snd).trans_lt hlt),
      mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.2 (zero_add n)) h

private theorem eval_zero_coeff_map_C_mul_shefferExp (f : PowerSeries R) {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)).eval 0 =
      PowerSeries.coeff n f := by
  have he (m : ℕ) : (PowerSeries.coeff m (shefferExp u)).eval 0 = if m = 0 then 1 else 0 := by
    rw [coeff_shefferExp hu0, eval_finsetSum, sum_eq_single 0]
    · simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
        PowerSeries.coeff_one, eval_C]
    · intro d _ hd0; rw [eval_mul, eval_pow, eval_X, zero_pow hd0, mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.succ_pos m)) h
  rw [PowerSeries.coeff_mul, eval_finsetSum, sum_eq_single (n, 0)]
  · rw [PowerSeries.coeff_map, eval_mul, eval_C, he 0, ite_eq_left rfl, mul_one]
  · intro x hx hxn
    have hne : x.snd ≠ 0 := fun h0 => hxn (Prod.ext (by
      have := Finset.mem_antidiagonal.1 hx; omega) h0)
    rw [PowerSeries.coeff_map, eval_mul, he, ite_eq_right hne, mul_zero]
  · intro h; exact absurd (Finset.mem_antidiagonal.2 (add_zero n)) h

private theorem derivative_coeff_shefferExp {u : PowerSeries R}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    derivative (PowerSeries.coeff n (shefferExp u)) =
      PowerSeries.coeff n (PowerSeries.map Polynomial.C u * shefferExp u) := by
  rw [coeff_shefferExp hu0, derivative_sum]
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
    have : (d ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)
    rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
  rw [sum_congr rfl hstep, show ∑ d ∈ range n, g d = ∑ d ∈ range (n + 1), g d by
    rw [sum_range_succ, show g n = 0 by dsimp only [g]; rw [← pow_succ',
      coeff_pow_eq_zero_of_lt hu0 (Nat.lt_succ_self n), mul_zero, C_0, zero_mul], add_zero],
    PowerSeries.coeff_mul]
  simp only [g, PowerSeries.coeff_mul, mul_sum, map_sum, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [PowerSeries.coeff_map, coeff_shefferExp hu0, mul_sum]
  have hle : x.snd ≤ n := by have := Finset.mem_antidiagonal.1 hx; omega
  rw [← sum_subset (range_mono (Nat.add_le_add_right hle 1))]
  · exact sum_congr rfl fun d _ => by simp only [← mul_assoc, ← C_mul]; congr 2; ring
  · intro d _ hd; rw [mem_range, not_lt] at hd
    simp [coeff_pow_eq_zero_of_lt hu0 (Nat.lt_of_succ_le hd)]

private theorem iterate_derivative_coeff_map_C_mul_shefferExp (f : PowerSeries R)
    {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0) (k n : ℕ) :
    derivative^[k] (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)) =
      PowerSeries.coeff n (PowerSeries.map Polynomial.C (f * u ^ k) * shefferExp u) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, PowerSeries.coeff_mul, derivative_sum,
      sum_congr rfl fun x _ => by
        rw [PowerSeries.coeff_map, derivative_C_mul, derivative_coeff_shefferExp hu0,
          ← PowerSeries.coeff_map],
      ← PowerSeries.coeff_mul, ← mul_assoc, ← map_mul, mul_assoc, ← pow_succ]

private theorem derivativeAction_coeff_map_C_mul_shefferExp (v f : PowerSeries R)
    {u : PowerSeries R} (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    derivativeAction v (PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)) =
      PowerSeries.coeff n (PowerSeries.map Polynomial.C (v.subst u) *
        (PowerSeries.map Polynomial.C f * shefferExp u)) := by
  rw [derivativeAction_eq_sum_of_natDegree_le v
    (natDegree_coeff_map_C_mul_shefferExp_le f hu0 n)]
  simp only [iterate_derivative_coeff_map_C_mul_shefferExp f hu0, mul_comm f, map_mul, mul_assoc]
  symm; rw [PowerSeries.coeff_mul]
  have hsub : ∀ x ∈ antidiagonal n,
      PowerSeries.coeff x.fst (PowerSeries.map Polynomial.C (v.subst u)) =
        ∑ k ∈ range (n + 1), C (PowerSeries.coeff k v * PowerSeries.coeff x.fst (u ^ k)) := by
    intro x hx
    have hle : x.fst ≤ n := by have := Finset.mem_antidiagonal.1 hx; omega
    rw [PowerSeries.coeff_map, PowerSeries.coeff_subst'
      (PowerSeries.HasSubst.of_constantCoeff_zero' hu0),
      finsum_eq_sum_of_support_subset _ (s := range (n + 1)), map_sum]
    · simp [smul_eq_mul]
    · intro k hk; simp only [Function.mem_support, ne_eq, Finset.mem_coe, mem_range] at hk ⊢
      by_contra hge; exact hk (by rw [coeff_pow_eq_zero_of_lt hu0 (by omega), smul_zero])
  rw [sum_congr rfl fun x hx => by rw [hsub x hx, sum_mul], sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, mul_sum]
  exact sum_congr rfl fun x _ => by rw [PowerSeries.coeff_map, C_mul, mul_assoc]

private theorem IsSheffer.eq_factorial_smul_coeff {p : ℕ → R[X]} {f u : PowerSeries R}
    (h : IsSheffer p f u) (n : ℕ) :
    p n = (n ! : ℚ) • PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u) := by
  have hc := congrArg (PowerSeries.coeff n) h.generatingFunction
  rw [PowerSeries.coeff_mk] at hc
  rw [← hc, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), one_smul]

/-- The degree of `p_n` in a Sheffer sequence is at most `n`. -/
theorem IsSheffer.natDegree_le {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).natDegree ≤ n :=
  h.eq_factorial_smul_coeff n ▸ (natDegree_smul_le _ _).trans
    (natDegree_coeff_map_C_mul_shefferExp_le f h.constantCoeff_u n)

/-- The value `p_n(0)` is `n! * coeff n f`. -/
theorem IsSheffer.eval_zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).eval 0 = (n ! : R) * PowerSeries.coeff n f := by
  rw [h.eq_factorial_smul_coeff n, Polynomial.eval_smul,
    eval_zero_coeff_map_C_mul_shefferExp f h.constantCoeff_u n, Algebra.smul_def, map_natCast]

/-- The `0`-th polynomial of a Sheffer sequence is `1`. -/
theorem IsSheffer.zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) : p 0 = 1 := by
  rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (h.natDegree_le 0)), coeff_zero_eq_eval_zero,
    h.eval_zero 0, PowerSeries.coeff_zero_eq_constantCoeff, h.constantCoeff_f]; simp

/-- The series `f` of a Sheffer sequence is uniquely determined by the values `p_n(0)`. -/
theorem IsSheffer.f_eq_mk_eval_zero {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) :
    f = PowerSeries.mk fun n => (n ! : ℚ)⁻¹ • (p n).eval 0 := by
  ext n; rw [PowerSeries.coeff_mk, h.eval_zero, Algebra.smul_def, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- The coefficient of `Xⁿ` in `p_n` is `(u'(0))ⁿ`. -/
theorem IsSheffer.coeff_self {p : ℕ → R[X]} {f u : PowerSeries R} (h : IsSheffer p f u) (n : ℕ) :
    (p n).coeff n = (PowerSeries.coeff 1 u) ^ n := by
  rw [h.eq_factorial_smul_coeff n, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R R[X],
    Polynomial.algebraMap_eq, coeff_C_mul,
    coeff_self_coeff_map_C_mul_shefferExp f h.constantCoeff_u, h.constantCoeff_f, one_mul,
    ← mul_assoc, ← map_mul, one_div,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), map_one, one_mul]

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
theorem IsSheffer.derivativeAction_succ {p : ℕ → R[X]} {f u : PowerSeries R}
    (h : IsSheffer p f u) (n : ℕ) :
    derivativeAction (PowerSeries.substInvOfIsUnit u h.isUnit_coeff_one_u) (p (n + 1)) =
      ((n + 1 : ℕ) : R) • p n := by
  let v := PowerSeries.substInvOfIsUnit u h.isUnit_coeff_one_u
  have hv : v.subst u = PowerSeries.X :=
    PowerSeries.subst_substInvOfIsUnit_left u h.constantCoeff_u h.isUnit_coeff_one_u
  rw [h.eq_factorial_smul_coeff (n + 1), Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R R[X],
    Polynomial.algebraMap_eq, derivativeAction_C_mul,
    derivativeAction_coeff_map_C_mul_shefferExp v f h.constantCoeff_u (n + 1), hv,
    PowerSeries.map_X, PowerSeries.coeff_succ_X_mul, ← h.generatingFunction, PowerSeries.coeff_mk,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply ℚ R R[X], ← Algebra.smul_def,
    smul_smul, show ((n + 1)! : ℚ) * (n ! : ℚ)⁻¹ = ((n + 1 : ℕ) : ℚ) by
      rw [Nat.factorial_succ, Nat.cast_mul,
        mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))],
    Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ R R[X], map_natCast, ← Algebra.smul_def]

/-- **Characterization of Sheffer sequences** (Ismail, Theorem 10.1.4; DLMF 18.2.45–18.2.46).
Over any `ℚ`-algebra `R`, given `u` with `u(0) = 0` and `IsUnit (u'(0))`, a sequence `p` is
Sheffer for some `f` with `f(0) = 1` iff `p 0 = 1` and `v(D) p_{n+1} = (n + 1) p_n` for all `n`,
where `v = substInvOfIsUnit u hu1` is the compositional inverse of `u`. -/
theorem isSheffer_iff (p : ℕ → R[X]) (u : PowerSeries R)
    (hu0 : PowerSeries.constantCoeff u = 0) (hu1 : IsUnit (PowerSeries.coeff 1 u)) :
    (∃ f, IsSheffer p f u) ↔
      p 0 = 1 ∧
        ∀ n, derivativeAction (PowerSeries.substInvOfIsUnit u hu1) (p (n + 1)) =
          ((n + 1 : ℕ) : R) • p n := by
  refine ⟨fun ⟨f, hf⟩ => ⟨hf.zero, hf.derivativeAction_succ⟩, fun ⟨hp0, hlow⟩ => ?_⟩
  let f : PowerSeries R := PowerSeries.mk fun n => (n ! : ℚ)⁻¹ • (p n).eval 0
  let s : ℕ → R[X] := fun n =>
    (n ! : ℚ) • PowerSeries.coeff n (PowerSeries.map Polynomial.C f * shefferExp u)
  have hs : IsSheffer s f u :=
    { constantCoeff_f := by simp [f, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hp0]
      constantCoeff_u := hu0, isUnit_coeff_one_u := hu1
      generatingFunction := by
        ext n; rw [PowerSeries.coeff_mk, smul_smul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n) : (n ! : ℚ) ≠ 0),
          one_smul] }
  have heq : p = s := funext fun n => by
    induction n with
    | zero => rw [hp0, hs.zero]
    | succ n ih =>
      have hv1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.substInvOfIsUnit u hu1)) := by
        rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.isUnit _
      have hconst := (derivativeAction_eq_zero_iff
        (PowerSeries.constantCoeff_substInvOfIsUnit u hu1) hv1 (p (n + 1) - s (n + 1))).1
        (by rw [derivativeAction_sub, hlow n, hs.derivativeAction_succ n, ih, sub_self])
      have heval : (p (n + 1)).eval 0 = (s (n + 1)).eval 0 := by
        rw [hs.eval_zero, PowerSeries.coeff_mk, Algebra.smul_def, ← mul_assoc,
          ← map_natCast (algebraMap ℚ R), ← map_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1))), map_one, one_mul]
      rw [eval_sub, heval, sub_self, map_zero] at hconst; exact sub_eq_zero.1 hconst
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
  ((isSheffer_X_iff p).1 ⟨f, h⟩).right n

/-! ## Classical Sheffer families -/

/-- The monomials `Xⁿ` form an Appell (Sheffer) sequence with `f = 1` and `u = X`. -/
theorem isSheffer_X_pow : IsSheffer (fun n => (X : R[X]) ^ n) 1 PowerSeries.X := by
  obtain ⟨f, hf⟩ := (isSheffer_X_iff (fun n => (X : R[X]) ^ n)).2
    ⟨pow_zero X, fun n => by rw [derivative_X_pow, Nat.add_sub_cancel, ← smul_eq_C_mul]⟩
  exact (show f = 1 by rw [hf.f_eq_mk_eval_zero]; ext n; cases n <;> simp [PowerSeries.coeff_one])
    ▸ hf

/-- The falling factorials `descPochhammer R n` form a Sheffer sequence with `f = 1` and
`u = log(1 + t)`, whose delta operator is the forward difference `exp(D) - 1`. -/
theorem isSheffer_descPochhammer : IsSheffer (descPochhammer R) 1 (PowerSeries.log R) := by
  have hu1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.log R)) := by
    rw [PowerSeries.coeff_one_log]; exact isUnit_one
  have hinv : PowerSeries.substInvOfIsUnit (PowerSeries.log R) hu1 = PowerSeries.exp R - 1 :=
    (PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ PowerSeries.constantCoeff_log hu1
      PowerSeries.HasSubst.exp_sub_one (PowerSeries.subst_log_exp_sub_one R)).symm
  obtain ⟨f, hf⟩ := (isSheffer_iff (descPochhammer R) (PowerSeries.log R)
    PowerSeries.constantCoeff_log hu1).2 ⟨descPochhammer_zero R, fun n => by
      rw [hinv, derivativeAction_exp_sub_one]
      conv_lhs => arg 1; rw [descPochhammer_succ_left]
      conv_lhs => arg 2; rw [descPochhammer_succ_right]
      rw [mul_comp, X_comp, comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right,
        comp_X, smul_eq_C_mul, C_eq_natCast, Nat.cast_add, Nat.cast_one]; ring⟩
  exact (show f = 1 by rw [hf.f_eq_mk_eval_zero]; ext n; cases n <;> simp [PowerSeries.coeff_one])
    ▸ hf

/-- The Bernoulli polynomials are a Sheffer (Appell) sequence with `u(t) = t` and
`f(t) = ∑ B_n tⁿ / n!`. -/
theorem isSheffer_bernoulli :
    IsSheffer Polynomial.bernoulli
      (PowerSeries.mk fun n => (_root_.bernoulli n : ℚ) / n !) PowerSeries.X := by
  obtain ⟨f, hf⟩ := (isSheffer_X_iff Polynomial.bernoulli).2
    ⟨Polynomial.bernoulli_zero, fun n => by
      rw [Polynomial.derivative_bernoulli_add_one, smul_eq_C_mul, C_eq_natCast, Nat.cast_add,
        Nat.cast_one]⟩
  exact (show f = (PowerSeries.mk fun n => (_root_.bernoulli n : ℚ) / n !) by
    rw [hf.f_eq_mk_eval_zero]; ext n; simp [div_eq_inv_mul]) ▸ hf

/-- The Bernoulli normalizing series satisfies `(∑ B_n tⁿ / n!) * (exp(t) - 1) = t`, directly from
Mathlib's `Polynomial.bernoulli_generating_function`. -/
theorem bernoulli_sheffer_f_mul_exp_sub_one :
    (PowerSeries.mk fun n => (_root_.bernoulli n : ℚ) / n !) * (PowerSeries.exp ℚ - 1) =
      PowerSeries.X := by
  simpa [div_eq_inv_mul] using Polynomial.bernoulli_generating_function (0 : ℚ)

private theorem eq_zero_of_derivative_eq_neg_X_mul {h : PowerSeries R}
    (hd : PowerSeries.derivative h = -PowerSeries.X * h)
    (h0 : PowerSeries.constantCoeff h = 0) : h = 0 := by
  ext n; induction n using Nat.strong_induction_on with | _ n ih =>
  rcases n with _ | n
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  · have hc := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, neg_mul, map_neg, show PowerSeries.coeff n (PowerSeries.X * h)
      = 0 by cases n with | zero => simp | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, ih m (by omega), map_zero], neg_zero] at hc
    exact (isUnit_natCast_of_pos (Nat.succ_pos n)).mul_left_eq_zero.1
      (by simpa [Nat.cast_add, Nat.cast_one] using hc)

private theorem derivative_hermite_eval_zero_series :
    PowerSeries.derivative (PowerSeries.mk fun n =>
        (n ! : ℚ)⁻¹ • ((Polynomial.hermite n).map (Int.castRingHom R)).eval 0) =
      -PowerSeries.X * PowerSeries.mk fun n =>
        (n ! : ℚ)⁻¹ • ((Polynomial.hermite n).map (Int.castRingHom R)).eval 0 := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, neg_mul, map_neg]
  rcases n with _ | m
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
    set c : R := ((hermite m).map (Int.castRingHom R)).eval 0
    have hev : ((hermite (m + 2)).map (Int.castRingHom R)).eval 0 = -((m + 1 : ℕ) : R) * c := by
      rw [hermite_add_two]; simp [c]; ring
    have hrat : ((m + 2 : ℕ) : ℚ) * ((m + 2)! : ℚ)⁻¹ * -((m + 1 : ℕ) : ℚ) = -(m ! : ℚ)⁻¹ := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m, Nat.cast_mul, Nat.cast_mul]
      have : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      have : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      have : ((m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (m + 1)); field_simp
    rw [hev, Algebra.smul_def, Algebra.smul_def,
      show (((m + 1 : ℕ) : R) + 1) = algebraMap ℚ R ((m + 2 : ℕ) : ℚ) by
        rw [map_natCast]; push_cast; ring,
      show ((m + 1 : ℕ) : R) = algebraMap ℚ R ((m + 1 : ℕ) : ℚ) by rw [map_natCast],
      show algebraMap ℚ R ((m + 2)! : ℚ)⁻¹ * (-algebraMap ℚ R ((m + 1 : ℕ) : ℚ) * c) *
          algebraMap ℚ R ((m + 2 : ℕ) : ℚ) =
        algebraMap ℚ R (((m + 2 : ℕ) : ℚ) * ((m + 2)! : ℚ)⁻¹ * -((m + 1 : ℕ) : ℚ)) * c by
        simp only [map_mul, map_neg]; ring, hrat, map_neg, neg_mul]

/-- The probabilists' Hermite polynomials `He_n`, mapped to any `ℚ`-algebra `R[X]`, form a Sheffer
(Appell) sequence with `u(t) = t` and `f(t) = exp(-t² / 2)`. -/
theorem isSheffer_hermite :
    IsSheffer (fun n => (Polynomial.hermite n).map (Int.castRingHom R))
      ((PowerSeries.exp R).subst ((-1 / 2 : ℚ) • PowerSeries.X ^ 2)) PowerSeries.X := by
  let q : PowerSeries R := (-1 / 2 : ℚ) • PowerSeries.X ^ 2
  have hq0 : PowerSeries.constantCoeff q = 0 := by simp [q]
  have hq : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq0
  obtain ⟨f, hf⟩ := (isSheffer_X_iff (fun n => (Polynomial.hermite n).map (Int.castRingHom R))).2
    ⟨by simp, fun n => by
      rw [derivative_map, derivative_hermite_add_one, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_natCast, Polynomial.map_one, smul_eq_C_mul, C_eq_natCast, Nat.cast_add,
        Nat.cast_one]⟩
  have hdq : PowerSeries.derivative q = -PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_derivative]
    simp only [q, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, map_neg, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;>
      simp [← add_smul, show (-1 / 2 : ℚ) + (-1 / 2 : ℚ) = -1 by norm_num]
  have hfeq : f = (PowerSeries.exp R).subst q :=
    sub_eq_zero.1 <| eq_zero_of_derivative_eq_neg_X_mul
      (by rw [map_sub, PowerSeries.derivative_subst hq, PowerSeries.derivative_exp, hdq,
        hf.f_eq_mk_eval_zero, derivative_hermite_eval_zero_series]; ring)
      (by rw [map_sub, hf.constantCoeff_f, PowerSeries.constantCoeff_eq,
        PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by rwa [← PowerSeries.constantCoeff_eq]),
        PowerSeries.constantCoeff_exp, map_one, sub_self])
  exact hfeq ▸ hf

/-- The formal coefficients of the Hermite Sheffer generating function agree with the analytic
exponential generating function `Polynomial.hasSum_hermite_generating_function`. -/
theorem hasSum_eval_coeff_hermite_sheffer (x t : ℂ) :
    HasSum (fun n : ℕ =>
      (PowerSeries.coeff n (PowerSeries.map Polynomial.C
            ((PowerSeries.exp ℂ).subst ((-1 / 2 : ℚ) • PowerSeries.X ^ 2)) *
          (PowerSeries.exp ℂ[X]).subst
            (PowerSeries.C (X : ℂ[X]) * PowerSeries.map Polynomial.C PowerSeries.X))).eval x *
        t ^ n)
      (Complex.exp (x * t - t ^ 2 / 2)) := by
  have hsh := (isSheffer_hermite (R := ℂ)).generatingFunction
  convert Polynomial.hasSum_hermite_generating_function x t using 2 with n
  rw [← hsh, PowerSeries.coeff_mk, Polynomial.eval_smul, ← algebraMap_int_eq,
    eval_map_algebraMap, Algebra.smul_def, map_inv₀, map_natCast]; ring

end Sheffer

/-! ## Non-orthogonality of the Bernoulli polynomials -/

section BernoulliNonOrthogonal

private theorem bernoulli_two_eq : Polynomial.bernoulli 2 = X ^ 2 - X + C (1 / 6 : ℚ) := by
  simp only [Polynomial.bernoulli, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    ← C_mul_X_pow_eq_monomial]; norm_num [Nat.choose]; ring

private theorem bernoulli_three_eq :
    Polynomial.bernoulli 3 = X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X := by
  simp only [Polynomial.bernoulli, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    _root_.bernoulli_three, ← C_mul_X_pow_eq_monomial]; norm_num [Nat.choose]; ring

private theorem bernoulli_four_eq :
    Polynomial.bernoulli 4 = X ^ 4 - C (2 : ℚ) * X ^ 3 + X ^ 2 - C (1 / 30 : ℚ) := by
  simp only [Polynomial.bernoulli, sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, _root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two,
    _root_.bernoulli_three, _root_.bernoulli_four, ← C_mul_X_pow_eq_monomial]
  norm_num [Nat.choose]; ring

/-- A monic three-term recurrence matching `B₀, B₁, B₂, B₃` forces `α₀ = α₁ = α₂ = 1/2`,
`β₁ = 1/12`, and `β₂ = 1/6`. -/
theorem bernoulli_monicThreeTerm_three_params {α β : ℕ → ℚ}
    (h1 : Polynomial.bernoulli 1 = monicThreeTerm α β 1)
    (h2 : Polynomial.bernoulli 2 = monicThreeTerm α β 2)
    (h3 : Polynomial.bernoulli 3 = monicThreeTerm α β 3) :
    α 0 = 1 / 2 ∧ α 1 = 1 / 2 ∧ α 2 = 1 / 2 ∧ β 1 = 1 / 12 ∧ β 2 = 1 / 6 := by
  have h0 := congrArg (fun p : ℚ[X] => p.eval 0) h1
  simp only [Polynomial.bernoulli_one, monicThreeTerm_one, eval_sub, eval_X, eval_C] at h0
  have ha0 : α 0 = 1 / 2 := by linarith
  have h2' : X ^ 2 - X + C (1 / 6 : ℚ) = (X - C (α 1)) * (X - C (1 / 2 : ℚ)) - C (β 1) := by
    simpa [bernoulli_two_eq, monicThreeTerm_two, ha0] using h2
  have h3' : X ^ 3 - C (3 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ) * X =
      (X - C (α 2)) * (X ^ 2 - X + C (1 / 6 : ℚ)) - C (β 2) * (X - C (1 / 2 : ℚ)) := by
    rw [monicThreeTerm_add_two, ← h2, ← h1, bernoulli_three_eq, bernoulli_two_eq,
      Polynomial.bernoulli_one] at h3; simpa using h3
  have h2_0 := congrArg (eval 0) h2'; have h2_1 := congrArg (eval 1) h2'
  have h3_0 := congrArg (eval 0) h3'; have h3_1 := congrArg (eval 1) h3'
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h2_0 h2_1 h3_0 h3_1
  exact ⟨ha0, by linarith, by linarith, by linarith, by linarith⟩

/-- Over any nontrivial `ℚ`-algebra `R`, the Bernoulli polynomials satisfy no monic three-term
recurrence through degree `4`. -/
theorem not_exists_monicThreeTerm_bernoulli {R : Type*} [CommRing R] [Algebra ℚ R]
    [Nontrivial R] :
    ¬ ∃ α β : ℕ → R, ∀ n ≤ 4,
      (Polynomial.bernoulli n).map (algebraMap ℚ R) = monicThreeTerm α β n := by
  rintro ⟨α, β, h⟩
  have hrec := h 4 le_rfl
  rw [monicThreeTerm_add_two, ← h 3 (by omega), ← h 2 (by omega),
    bernoulli_four_eq, bernoulli_three_eq, bernoulli_two_eq] at hrec
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_X, map_C] at hrec
  have hev (q : ℚ) :
      algebraMap ℚ R (q ^ 4 - 2 * q ^ 3 + q ^ 2 - 1 / 30) =
        (algebraMap ℚ R q - α 3) * algebraMap ℚ R (q ^ 3 - 3 / 2 * q ^ 2 + 1 / 2 * q) -
          β 3 * algebraMap ℚ R (q ^ 2 - q + 1 / 6) := by
    have := congrArg (fun p : R[X] => p.eval (algebraMap ℚ R q)) hrec
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_ofNat,
      eval_ofNat] at this
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]; exact this
  have h0 := hev 0; have hh := hev (1 / 2); norm_num at h0 hh
  have hzero : algebraMap ℚ R (1 / 40 : ℚ) = 0 := by
    rw [show algebraMap ℚ R (1 / 40 : ℚ) = algebraMap ℚ R (-(1 / 30)) +
        algebraMap ℚ R 2 * algebraMap ℚ R (7 / 240) by rw [← map_mul, ← map_add]; congr 1; norm_num,
      show algebraMap ℚ R (-(1 / 30)) = -(β 3 * algebraMap ℚ R (1 / 6)) by simpa [map_neg] using h0,
      show algebraMap ℚ R (7 / 240) = β 3 * algebraMap ℚ R (1 / 12) by simpa [map_neg] using hh,
      show algebraMap ℚ R (1 / 6 : ℚ) = algebraMap ℚ R 2 * algebraMap ℚ R (1 / 12) by
        rw [← map_mul]; congr 1; norm_num]; ring
  exact not_isUnit_zero (hzero ▸ (IsUnit.mk0 (1 / 40 : ℚ) (by norm_num)).map (algebraMap ℚ R))

/-- The Bernoulli polynomials are monic of degree `n`. -/
theorem monic_bernoulli (n : ℕ) : (Polynomial.bernoulli n).Monic :=
  isSheffer_bernoulli.monic_of_coeff_one_eq_one PowerSeries.coeff_one_X n

/-- The Bernoulli polynomials are not orthogonal for any measure with finite moments whose support
has at least `4` points. -/
theorem not_isOrthogonal_bernoulli_of_four_le_encard {μ : Measure ℝ}
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ => x ^ n) μ) (hcard : (4 : ℕ∞) ≤ μ.support.encard) :
    ¬ IsOrthogonal μ (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) := fun horth =>
  not_exists_monicThreeTerm_bernoulli (R := ℝ) ⟨alpha μ, beta μ, fun n hn => by
    have hle : (n : ℕ∞) ≤ μ.support.encard := (Nat.cast_le.2 hn).trans hcard
    rw [horth.eq_C_leadingCoeff_mul_monic hint hle, ((monic_bernoulli n).map _).leadingCoeff,
      C_1, one_mul, monic_eq_monicThreeTerm_of_le_encard hint hle]⟩

/-- **Non-orthogonality of the Bernoulli polynomials** (DLMF Section 18.2(xii)). The Bernoulli
polynomials are not orthogonal for any orthogonality measure. -/
theorem not_isOrthogonal_bernoulli :
    ¬ ∃ μ : Measure ℝ, IsOrthogonalityMeasure μ ∧
      IsOrthogonal μ (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) := fun ⟨_, hμ, h⟩ =>
  not_isOrthogonal_bernoulli_of_four_le_encard hμ.integrable_pow
    (hμ.natCast_le_encard_support 4) h

end BernoulliNonOrthogonal

/-! ## Explicit checks and sharpness examples -/

section Checks

/-- Degree-4 Bernoulli recurrence check: the constant term of `(X - 1/2) B₃ - (1/4) B₂` is
`-1/24`, whereas `B₄(0) = -1/30`. -/
example : ((X - C (1 / 2 : ℚ)) * Polynomial.bernoulli 3 -
      C (1 / 4 : ℚ) * Polynomial.bernoulli 2).eval 0 = -1 / 24 ∧
    (Polynomial.bernoulli 4).eval 0 = -1 / 30 :=
  ⟨by simp [bernoulli_three_eq, bernoulli_two_eq]; norm_num,
    by rw [Polynomial.bernoulli_eval_zero, _root_.bernoulli_four]; norm_num⟩

/-- Hermite and Bernoulli lowering checks: `v(D) = D` with `He'_{n+1} = (n + 1) He_n` and
`B'_{n+1} = (n + 1) B_n`. -/
example (n : ℕ) :
    derivativeAction PowerSeries.X ((Polynomial.hermite (n + 1)).map (Int.castRingHom ℚ)) =
        ((n + 1 : ℕ) : ℚ) • (Polynomial.hermite n).map (Int.castRingHom ℚ) ∧
      derivativeAction PowerSeries.X (Polynomial.bernoulli (n + 1)) =
        ((n + 1 : ℕ) : ℚ) • Polynomial.bernoulli n :=
  ⟨by simpa using (isSheffer_hermite (R := ℚ)).derivative_succ_of_u_eq_X n,
    by simpa using isSheffer_bernoulli.derivative_succ_of_u_eq_X n⟩

/-- Sharpness of the support hypothesis in `not_isOrthogonal_bernoulli`: for the zero measure
(finite moments, empty support), the Bernoulli polynomials are vacuously orthogonal. -/
example :
    IsOrthogonal (0 : Measure ℝ) (fun n => (Polynomial.bernoulli n).map (algebraMap ℚ ℝ)) where
  natDegree_eq n := by rw [(monic_bernoulli n).natDegree_map, isSheffer_bernoulli.natDegree_eq n]
  ne_zero n := ((monic_bernoulli n).map _).ne_zero
  pairing_eq_zero _ _ _ := by simp [pairing_def]

/-- Sharpness of `IsUnit (PowerSeries.coeff 1 v)` and `PowerSeries.constantCoeff v = 0` in
`derivativeAction_eq_zero_iff`: `D² X = 0` while `(1 + D) 1 ≠ 0`, and in characteristic `2`,
`D(X²) = 0`. -/
example :
    (derivativeAction (PowerSeries.X ^ 2 : PowerSeries ℚ) (X : ℚ[X]) = 0 ∧
        (X : ℚ[X]) ≠ C ((X : ℚ[X]).eval 0)) ∧
      derivativeAction (1 + PowerSeries.X : PowerSeries ℚ) (1 : ℚ[X]) ≠ 0 ∧
      (derivativeAction (PowerSeries.X : PowerSeries (ZMod 2)) (X ^ 2 : (ZMod 2)[X]) = 0 ∧
        (X ^ 2 : (ZMod 2)[X]) ≠ C ((X ^ 2 : (ZMod 2)[X]).eval 0)) := by
  refine ⟨⟨by rw [pow_two, derivativeAction_mul]; simp, fun h => ?_⟩, ?_,
    ⟨by rw [derivativeAction_X_series, derivative_X_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide,
      C_0, zero_mul], fun h => ?_⟩⟩
  · have := congrArg (fun p : ℚ[X] => p.coeff 1) h; simp at this
  · rw [derivativeAction_add_series, derivativeAction_one_series, derivativeAction_X_series,
      derivative_one, add_zero]; exact one_ne_zero
  · have := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) h; simp at this

/-- Sharpness of `p 0 = 1` in `isSheffer_iff`: the zero sequence satisfies the lowering relation
yet is not Sheffer. -/
example : (∀ n, derivativeAction (PowerSeries.X : PowerSeries ℚ) (0 : ℚ[X]) =
      ((n + 1 : ℕ) : ℚ) • (0 : ℚ[X])) ∧ ¬ ∃ f, IsSheffer (fun _ => (0 : ℚ[X])) f PowerSeries.X :=
  ⟨fun _ => by simp, fun ⟨_, hf⟩ => zero_ne_one hf.zero⟩

end Checks

end TauCeti
