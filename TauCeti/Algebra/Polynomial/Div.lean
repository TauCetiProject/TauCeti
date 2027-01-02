/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Polynomial.Opposites
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.Opposites

/-!
# Divisibility of polynomials with invertible leading coefficient

Over an arbitrary semiring `R`, if a polynomial `p` with invertible leading coefficient divides a
polynomial `q` of degree at most `p.natDegree`, then `q` is a constant right multiple of `p`. In
particular, if `p` and `q` also agree at an index where `p` has a left-regular coefficient, then
`q = p` (`Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`).

Over a ring, division by a monic `Φ` of degree `k` sends polynomials of degree less than `k + N`
to quotients of degree less than `N`, and a polynomial that is a multiple of `Φ` modulo an element
`t` has remainder divisible by `t`; in particular a monic `Φ` of positive degree divides a constant
`C r` modulo `t` only if `t ∣ r`. If moreover that polynomial is monic, then `t` is a unit or `Φ`
has degree at most its degree. The quotient of `p` by `X - a` has the coefficients
`∑ₖ aᵏ p_{n + k + 1}` of synthetic division. Over a commutative ring its value at `b` is the divided
difference of `p` at `a` and `b`, which is symmetric in the two points.

Over a commutative ring, a divisor `f` of a monic polynomial, for instance a monic `f`, can be
cancelled against constants that are not zero divisors: if `f` divides `c p`, it divides `p`. So if
the ideal `(f, g)` contains such a constant, `f` and `g` behave like coprime polynomials: `f * g`
divides every common multiple of `f` and `g`.

Over a ring, the remainder of `p` modulo `X ^ n` is its truncation below degree `n`: it keeps the
coefficients of `p` in degrees `< n` and has no others. Over a commutative ring this reads the
coefficients of an element of the truncated polynomial ring `R[X] ⧸ (X ^ n)` off any
representative, in degrees `< n`.

Over a commutative ring, `a` divides `p(a)` exactly when it divides the constant coefficient of
`p`, because `a` divides `p(a) - p(0)`.

Over an arbitrary (possibly noncommutative) ring `R`, transporting Mathlib's `Polynomial.divByMonic`
and `Polynomial.modByMonic` along the opposite-ring isomorphism
`Polynomial.opRingEquiv : R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]` yields right Euclidean division
`p = r + Q * q` by any monic polynomial `q`, with `r.degree < q.degree` when `[Nontrivial R]`.
Specializing to `q = X - C b` gives the noncommutative right remainder theorem
`Polynomial.modByMonicRight_X_sub_C_eq_C_eval`: `p.modByMonicRight (X - C b) = C (p.eval b)` for
every `b : R`, with no centrality assumption on `b`.

## Main definitions

* `Polynomial.divByMonicRight`: the right quotient `Q` in `p = r + Q * q`.
* `Polynomial.modByMonicRight`: the right remainder `r` in `p = r + Q * q`.

## Main results

* `Polynomial.Monic.exists_leftInverse_mul`: multiplication by a monic polynomial commuting
  with constants has a coefficient-linear left inverse, also over noncommutative rings.
* `Polynomial.eq_of_dvd_of_natDegree_le_of_coeff_eq`: a polynomial `q` divisible by `p` with
  invertible leading coefficient, `q.natDegree ≤ p.natDegree`, and agreeing with `p` at a
  left-regular coefficient equals `p`.
* `Polynomial.degree_divByMonic_lt_of_degree_lt`: if `deg q < deg Φ + N` then `deg (q /ₘ Φ) < N`.
* `Polynomial.coeff_divByMonic_X_sub_C_eq_sum_range`: synthetic division by `X - a`, the
  coefficients of the quotient as sums over `k < deg p`.
* `Polynomial.C_divByMonic_X_sub_C`: the quotient of a constant by `X - z` is `0`.
* `Polynomial.X_sub_C_mul_divByMonic_X_sub_C`: the quotient of `(X - a) q` by `X - z`.
* `Polynomial.sub_mul_eval_divByMonic_X_sub_C`: the value at `y` of the quotient of `p` by `X - x`,
  multiplied by `y - x`, is `p(y) - p(x)`.
* `Polynomial.eval_divByMonic_X_sub_C_comm`: the value at `y` of the quotient of `p` by `X - x`,
  the divided difference `(p(y) - p(x)) / (y - x)`, is symmetric in `x` and `y`.
* `Polynomial.sum_coeff_modByMonic_smul_pow`: at a root `x` of a monic `q`, the coefficients of
  `p %ₘ q` in degrees `< deg q` express `p(x)` in the powers of `x`.
* `Polynomial.C_dvd_modByMonic_of_dvd_sub_mul`: if `q ≡ Φ a` modulo `t`, then `t` divides the
  remainder of `q` modulo `Φ`.
* `Polynomial.C_dvd_divByMonic_sub_of_dvd_sub_mul`: if `q ≡ Φ a` modulo `t`, then the quotient of
  `q` by `Φ` is congruent to `a` modulo `t`.
* `Polynomial.Monic.dvd_of_C_dvd_C_sub_mul`: a monic `Φ` of positive degree divides a constant
  `C r` modulo `t` only if `t ∣ r`.
* `Polynomial.Monic.isUnit_or_natDegree_le_of_C_dvd_sub_mul`: if a monic `f` satisfies `f ≡ Φ a`
  modulo `t` with `Φ` monic, then `t` is a unit or `deg Φ ≤ deg f`.
* `Polynomial.coeff_modByMonic_X_pow`, `Polynomial.coeff_modByMonic_X_pow_of_le`: the
  coefficients of the remainder of `p` modulo `X ^ n`.
* `Polynomial.Monic.mul_modByMonic_mul_left`: a monic left factor cancels from a remainder,
  `(q * f) %ₘ (q * p) = q * (f %ₘ p)`, the analogue of `Polynomial.mul_mod_mul_left` for `%ₘ`.
* `Polynomial.dvd_eval_self_iff`: `a ∣ p(a)` if and only if `a ∣ p(0)`.
* `Polynomial.Monic.dvd_of_dvd_C_mul`: a divisor `f` of a monic polynomial dividing `c p`, for
  `c` not a zero divisor, divides `p`.
* `Polynomial.Monic.mul_dvd_of_C_mem_span_pair`: if `(f, g)` contains a constant that is not a
  zero divisor and `f` divides a monic polynomial, then `f * g` divides every common multiple of
  `f` and `g`.
* `Polynomial.natDegree_modByMonic_X_pow_sub_X_lt`: the remainder of `f` modulo `X ^ n - X` has
  degree below `n` for `1 < n`.
* `Polynomial.modByMonicRight_add_div`: `p.modByMonicRight q + p.divByMonicRight q * q = p`.
* `Polynomial.degree_modByMonicRight_lt`: assuming `[Nontrivial R]` and monic `q`,
  `(p.modByMonicRight q).degree < q.degree`.
* `Polynomial.div_modByMonicRight_unique`: uniqueness of the right quotient and remainder.
* `Polynomial.coeff_divByMonicRight_X_sub_C`: explicit formula for the coefficients of
  `p.divByMonicRight (X - C b)`.
* `Polynomial.modByMonicRight_X_sub_C_eq_C_eval`: the right remainder of `p` modulo `X - C b` is
  `C (p.eval b)`.
* `Polynomial.divByMonicRight_mul_X_sub_C_eq`: if `p.eval b = 0`, then
  `p.divByMonicRight (X - C b) * (X - C b) = p`.
* `Polynomial.map_divByMonicRight`, `Polynomial.map_modByMonicRight`: coefficient maps commute with
  right division and remainder for a monic divisor.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- If a polynomial `p` with invertible leading coefficient divides `q`,
`q.natDegree ≤ p.natDegree`, and `p` and `q` share a left-regular coefficient
`q.coeff k = p.coeff k`, then `q = p`. -/
theorem eq_of_dvd_of_natDegree_le_of_coeff_eq {p q : R[X]}
    (hp : IsUnit p.leadingCoeff) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree)
    {k : ℕ} (hpk : IsLeftRegular (p.coeff k)) (hk : q.coeff k = p.coeff k) :
    q = p := by
  obtain ⟨u, hu⟩ := hp
  have hp₁ : (p * C (↑u⁻¹ : R)).Monic :=
    monic_mul_C_of_leadingCoeff_mul_eq_one (hu ▸ u.mul_inv)
  have hdeg₁ : (p * C (↑u⁻¹ : R)).natDegree = p.natDegree :=
    natDegree_mul_C_eq_of_mul_eq_one u.inv_mul
  have hp_eq : p * C (↑u⁻¹ : R) * C (u : R) = p := by
    rw [mul_assoc, ← C_mul, u.inv_mul, C_1, mul_one]
  have hdvd₁ : p * C (↑u⁻¹ : R) ∣ q :=
    (dvd_mul_right _ (C (u : R))).trans (hp_eq.symm ▸ hdvd)
  have hq :=
    eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hp₁ hdvd₁ (hdeg.trans_eq hdeg₁.symm)
  rw [mul_assoc, ← C_mul] at hq
  have hc : (↑u⁻¹ : R) * q.leadingCoeff = 1 :=
    hpk (by
      simpa only [coeff_mul_C, hk, mul_one] using congrArg (fun f : R[X] ↦ f.coeff k) hq.symm)
  simpa [hc] using hq

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Multiplication by a monic polynomial commuting with constants has an `R`-linear left
inverse, even when `R` is noncommutative. -/
theorem Monic.exists_leftInverse_mul {p : R[X]} (hp : p.Monic)
    (hc : ∀ a : R, Commute p (C a)) :
    ∃ l : R[X] →ₗ[R] R[X], ∀ f : R[X], l (p * f) = f := by
  nontriviality R
  let l : R[X] →ₗ[R] R[X] :=
    { toFun := fun f => f /ₘ p
      map_add' := fun f g => (div_modByMonic_unique (f /ₘ p + g /ₘ p)
        (f %ₘ p + g %ₘ p) hp ⟨by
          rw [mul_add, add_add_add_comm, modByMonic_add_div, modByMonic_add_div],
          (degree_add_le _ _).trans_lt (max_lt
            (degree_modByMonic_lt f hp) (degree_modByMonic_lt g hp))⟩).1
      map_smul' := fun a f => (div_modByMonic_unique (a • (f /ₘ p))
        (a • (f %ₘ p)) hp ⟨by
          simp only [smul_eq_C_mul, (hc a).left_comm, ← mul_add, modByMonic_add_div],
          (degree_smul_le _ _).trans_lt (degree_modByMonic_lt f hp)⟩).1 }
  exact ⟨l, fun f => mul_divByMonic_cancel_left f hp⟩

/-- Dividing a polynomial of degree less than `deg Φ + N` by the monic `Φ` leaves a quotient of
degree less than `N`. -/
theorem degree_divByMonic_lt_of_degree_lt [Nontrivial R] {q Φ : R[X]} {N : ℕ} (hΦ : Φ.Monic)
    (hq : q.degree < (Φ.natDegree + N : ℕ)) : (q /ₘ Φ).degree < N := by
  by_cases h0 : q /ₘ Φ = 0
  · simp [h0]
  have hq0 : q ≠ 0 := fun h ↦ h0 (by simp [h])
  have h1 := (natDegree_lt_iff_degree_lt hq0).mpr hq
  have hle : Φ.natDegree ≤ q.natDegree := by
    by_contra hlt
    exact h0 ((divByMonic_eq_zero_iff hΦ).mpr (degree_lt_degree (by omega)))
  refine (natDegree_lt_iff_degree_lt h0).mp ?_
  rw [natDegree_divByMonic _ hΦ]
  omega

/-- **In degrees below `n`, the remainder of `p` modulo `X ^ n` has the coefficients of `p`.** -/
theorem coeff_modByMonic_X_pow (p : R[X]) {n k : ℕ} (hk : k < n) :
    (p %ₘ X ^ n).coeff k = p.coeff k := by
  conv_rhs => rw [← modByMonic_add_div p (X ^ n)]
  simp [coeff_X_pow_mul', show ¬n ≤ k by omega]

/-- **In degrees at least `n`, the remainder of `p` modulo `X ^ n` vanishes.** -/
theorem coeff_modByMonic_X_pow_of_le (p : R[X]) {n k : ℕ} (hk : n ≤ k) :
    (p %ₘ X ^ n).coeff k = 0 := by
  nontriviality R
  refine coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt p (monic_X_pow n)).trans_le ?_)
  rw [degree_X_pow]
  exact_mod_cast hk

/-- A monic left factor cancels from a remainder: `(q * f) %ₘ (q * p) = q * (f %ₘ p)`. This is
the analogue of `Polynomial.mul_mod_mul_left` for `%ₘ`; when `p` is not monic, both sides are
`q * f`. -/
theorem Monic.mul_modByMonic_mul_left {q : R[X]} (hq : q.Monic) (f p : R[X]) :
    (q * f) %ₘ (q * p) = q * (f %ₘ p) := by
  nontriviality R
  by_cases hp : p.Monic
  · refine (div_modByMonic_unique (f /ₘ p) _ (hq.mul hp) ⟨?_, ?_⟩).2
    · rw [mul_assoc, ← mul_add, modByMonic_add_div]
    · rw [hq.degree_mul_comm, hq.degree_mul_comm, hq.degree_mul, hq.degree_mul]
      exact WithBot.add_lt_add_right (by simp [hq.ne_zero]) (degree_modByMonic_lt f hp)
  · rw [modByMonic_eq_of_not_monic _ hp,
      modByMonic_eq_of_not_monic _ fun h ↦ hp (hq.of_mul_monic_left h)]

/-- **Synthetic division by `X - a`.** The coefficient of `Xⁿ` in the quotient of `p` by `X - a`
is `∑ₖ aᵏ p_{n + k + 1}`, the sum over `k < deg p`. This is `Polynomial.coeff_divByMonic_X_sub_C`
with the summation index shifted to start at `0` and a range of summation that does not depend
on `n`. -/
theorem coeff_divByMonic_X_sub_C_eq_sum_range (p : R[X]) (a : R) (n : ℕ) :
    (p /ₘ (X - C a)).coeff n = ∑ k ∈ Finset.range p.natDegree, a ^ k * p.coeff (n + k + 1) := by
  rw [coeff_divByMonic_X_sub_C, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_add_right]
  -- The terms with `n + k + 1 > deg p` vanish.
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun k _ hk ↦ ?_)
  · rw [Nat.add_sub_cancel_left, add_right_comm]
  · rw [Finset.mem_range, not_lt] at hk
    rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- For `1 < n`, the remainder of `f` modulo `X ^ n - X` has degree below `n`. -/
theorem natDegree_modByMonic_X_pow_sub_X_lt (f : R[X]) {n : ℕ} (hn : 1 < n) :
    (f %ₘ (X ^ n - X)).natDegree < n := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [natDegree_of_subsingleton]
    omega
  have hm : (X ^ n - X : R[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hn)
  have h1 : (X ^ n - X : R[X]) ≠ 1 := by
    intro h1
    have := natDegree_X_pow_sub_X (R := R) hn
    rw [h1, natDegree_one] at this
    omega
  simpa only [natDegree_X_pow_sub_X hn] using natDegree_modByMonic_lt f hm h1

/-- The quotient of a constant polynomial by `X - z` is `0`. -/
@[simp]
theorem C_divByMonic_X_sub_C (a z : R) : C a /ₘ (X - C z) = 0 := by
  nontriviality R
  exact (divByMonic_eq_zero_iff (monic_X_sub_C z)).2
    (degree_C_le.trans_lt (by rw [degree_X_sub_C]; exact zero_lt_one))

section RightDiv

open MulOpposite

/-- The right quotient of `p` by a monic polynomial `q`, satisfying
`p.modByMonicRight q + p.divByMonicRight q * q = p`, and `0` when `q` is not monic. -/
noncomputable def divByMonicRight (p q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op p) /ₘ opRingEquiv R (op q)))

/-- The right remainder of `p` by a monic polynomial `q`, satisfying
`p.modByMonicRight q + p.divByMonicRight q * q = p`, and `p` when `q` is not monic. -/
noncomputable def modByMonicRight (p q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op p) %ₘ opRingEquiv R (op q)))

/-- Unfolding lemma for `Polynomial.divByMonicRight`. -/
theorem divByMonicRight_def (p q : R[X]) :
    p.divByMonicRight q =
      unop ((opRingEquiv R).symm (opRingEquiv R (op p) /ₘ opRingEquiv R (op q))) :=
  (rfl)

/-- Unfolding lemma for `Polynomial.modByMonicRight`. -/
theorem modByMonicRight_def (p q : R[X]) :
    p.modByMonicRight q =
      unop ((opRingEquiv R).symm (opRingEquiv R (op p) %ₘ opRingEquiv R (op q))) :=
  (rfl)

/-- The opposite-ring equivalence sends right quotients to left quotients. -/
@[simp]
theorem opRingEquiv_op_divByMonicRight (p q : R[X]) :
    opRingEquiv R (op (p.divByMonicRight q)) = opRingEquiv R (op p) /ₘ opRingEquiv R (op q) := by
  simp [divByMonicRight]

/-- The opposite-ring equivalence sends right remainders to left remainders. -/
@[simp]
theorem opRingEquiv_op_modByMonicRight (p q : R[X]) :
    opRingEquiv R (op (p.modByMonicRight q)) = opRingEquiv R (op p) %ₘ opRingEquiv R (op q) := by
  simp [modByMonicRight]

private theorem opRingEquiv_op_injective :
    Function.Injective (fun p : R[X] ↦ opRingEquiv R (op p)) :=
  (opRingEquiv R).injective.comp op_injective

/-- Right division by a non-monic polynomial returns `0`. -/
theorem divByMonicRight_eq_of_not_monic (p : R[X]) {q : R[X]} (hq : ¬q.Monic) :
    p.divByMonicRight q = 0 := by
  apply opRingEquiv_op_injective
  simp [divByMonic_eq_of_not_monic _ (mt (monic_opRingEquiv_iff (op q)).mp hq)]

/-- Right remainder modulo a non-monic polynomial returns `p`. -/
theorem modByMonicRight_eq_of_not_monic (p : R[X]) {q : R[X]} (hq : ¬q.Monic) :
    p.modByMonicRight q = p := by
  apply opRingEquiv_op_injective
  simp [modByMonic_eq_of_not_monic _ (mt (monic_opRingEquiv_iff (op q)).mp hq)]

/-- Right division of `0` yields `0`. -/
@[simp]
theorem zero_divByMonicRight (q : R[X]) : (0 : R[X]).divByMonicRight q = 0 := by
  apply opRingEquiv_op_injective
  simp

/-- Right remainder of `0` yields `0`. -/
@[simp]
theorem zero_modByMonicRight (q : R[X]) : (0 : R[X]).modByMonicRight q = 0 := by
  apply opRingEquiv_op_injective
  simp

/-- Right division by `0` yields `0`. -/
@[simp]
theorem divByMonicRight_zero (p : R[X]) : p.divByMonicRight 0 = 0 := by
  apply opRingEquiv_op_injective
  simp

/-- Right remainder modulo `0` yields `p`. -/
@[simp]
theorem modByMonicRight_zero (p : R[X]) : p.modByMonicRight 0 = p := by
  apply opRingEquiv_op_injective
  simp

/-- Right division by `1` yields `p`. -/
@[simp]
theorem divByMonicRight_one (p : R[X]) : p.divByMonicRight 1 = p := by
  apply opRingEquiv_op_injective
  simp

/-- Right remainder modulo `1` yields `0`. -/
@[simp]
theorem modByMonicRight_one (p : R[X]) : p.modByMonicRight 1 = 0 := by
  apply opRingEquiv_op_injective
  simp

/-- Right Euclidean division identity: `p.modByMonicRight q + p.divByMonicRight q * q = p`. -/
theorem modByMonicRight_add_div (p q : R[X]) :
    p.modByMonicRight q + p.divByMonicRight q * q = p := by
  apply opRingEquiv_op_injective
  simp [modByMonic_add_div]

/-- The right remainder equals `p - p.divByMonicRight q * q`. -/
theorem modByMonicRight_eq_sub_div_mul (p q : R[X]) :
    p.modByMonicRight q = p - p.divByMonicRight q * q :=
  eq_sub_of_add_eq (modByMonicRight_add_div p q)

/-- Assuming `[Nontrivial R]`, the right remainder modulo a monic polynomial `q` has degree
strictly less than `q.degree`. -/
theorem degree_modByMonicRight_lt [Nontrivial R] (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p.modByMonicRight q).degree < q.degree := by
  simpa only [← opRingEquiv_op_modByMonicRight, degree_opRingEquiv, unop_op] using
    degree_modByMonic_lt (opRingEquiv R (op p)) ((monic_opRingEquiv_iff (op q)).mpr hq)

/-- Over a nontrivial ring, the right quotient by a monic polynomial vanishes exactly when the
dividend has strictly smaller degree than the divisor. -/
theorem divByMonicRight_eq_zero_iff [Nontrivial R] {p q : R[X]} (hq : q.Monic) :
    p.divByMonicRight q = 0 ↔ p.degree < q.degree := by
  rw [← (opRingEquiv_op_injective (R := R)).eq_iff]
  simpa only [Function.comp_apply, opRingEquiv_op_divByMonicRight, op_zero, map_zero,
    degree_opRingEquiv, unop_op] using
    (divByMonic_eq_zero_iff (p := opRingEquiv R (op p)) ((monic_opRingEquiv_iff (op q)).mpr hq))

/-- Over a nontrivial ring, the right remainder modulo a monic polynomial equals the dividend
exactly when the dividend has strictly smaller degree than the divisor. -/
theorem modByMonicRight_eq_self_iff [Nontrivial R] {p q : R[X]} (hq : q.Monic) :
    p.modByMonicRight q = p ↔ p.degree < q.degree := by
  rw [← (opRingEquiv_op_injective (R := R)).eq_iff]
  simpa only [Function.comp_apply, opRingEquiv_op_modByMonicRight, degree_opRingEquiv, unop_op]
    using modByMonic_eq_self_iff (p := opRingEquiv R (op p)) ((monic_opRingEquiv_iff (op q)).mpr hq)

/-- Uniqueness of right Euclidean division by a monic polynomial. -/
theorem div_modByMonicRight_unique {p q : R[X]} (Q r : R[X]) (hq : q.Monic)
    (h : r + Q * q = p ∧ r.degree < q.degree) :
    Q = p.divByMonicRight q ∧ r = p.modByMonicRight q := by
  have hu := div_modByMonic_unique (opRingEquiv R (op Q)) (opRingEquiv R (op r))
    ((monic_opRingEquiv_iff (op q)).mpr hq) ⟨by
      rw [← map_mul, ← op_mul, ← map_add, ← op_add, h.1], by
      simpa using h.2⟩
  refine ⟨opRingEquiv_op_injective ?_, opRingEquiv_op_injective ?_⟩
  · simpa using hu.1.symm
  · simpa using hu.2.symm

/-- Right multiplication by a monic polynomial `q` cancels with `divByMonicRight · q`. -/
@[simp]
theorem mul_divByMonicRight_cancel_right (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p * q).divByMonicRight q = p := by
  apply opRingEquiv_op_injective
  dsimp only
  rw [opRingEquiv_op_divByMonicRight, op_mul, map_mul,
    mul_divByMonic_cancel_left _ ((monic_opRingEquiv_iff (op q)).mpr hq)]

/-- `p * q` has zero right remainder modulo a monic `q`. -/
@[simp]
theorem mul_self_modByMonicRight (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p * q).modByMonicRight q = 0 := by
  apply opRingEquiv_op_injective
  dsimp only
  rw [opRingEquiv_op_modByMonicRight, op_mul, map_mul,
    self_mul_modByMonic ((monic_opRingEquiv_iff (op q)).mpr hq), op_zero, map_zero]

/-- Right division of a monic polynomial by itself yields `1`. -/
@[simp]
theorem divByMonicRight_self {q : R[X]} (hq : q.Monic) : q.divByMonicRight q = 1 := by
  simpa only [one_mul] using mul_divByMonicRight_cancel_right 1 hq

/-- Right remainder of a monic polynomial modulo itself is `0`. -/
@[simp]
theorem modByMonicRight_self {q : R[X]} (hq : q.Monic) : q.modByMonicRight q = 0 := by
  simpa only [one_mul] using mul_self_modByMonicRight 1 hq

/-- For a monic `q`, `p.modByMonicRight q = 0` if and only if `p = Q * q` for some `Q`. -/
theorem modByMonicRight_eq_zero_iff {p q : R[X]} (hq : q.Monic) :
    p.modByMonicRight q = 0 ↔ ∃ Q, p = Q * q := by
  refine ⟨fun h => ⟨p.divByMonicRight q, ?_⟩, fun ⟨Q, hQ⟩ => ?_⟩
  · have hdiv := modByMonicRight_add_div p q
    rwa [h, zero_add, eq_comm] at hdiv
  · rw [hQ, mul_self_modByMonicRight _ hq]

private theorem add_divByMonicRight_modByMonicRight (p₁ p₂ q : R[X]) :
    (p₁ + p₂).divByMonicRight q = p₁.divByMonicRight q + p₂.divByMonicRight q ∧
    (p₁ + p₂).modByMonicRight q = p₁.modByMonicRight q + p₂.modByMonicRight q := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with _ | _
    · simp [eq_iff_true_of_subsingleton]
    · exact (div_modByMonicRight_unique (p₁.divByMonicRight q + p₂.divByMonicRight q)
        (p₁.modByMonicRight q + p₂.modByMonicRight q) hq ⟨by
          rw [add_mul, add_add_add_comm, modByMonicRight_add_div, modByMonicRight_add_div],
          (degree_add_le _ _).trans_lt (max_lt
            (degree_modByMonicRight_lt _ hq) (degree_modByMonicRight_lt _ hq))⟩).imp
        Eq.symm Eq.symm
  · simp [divByMonicRight_eq_of_not_monic _ hq, modByMonicRight_eq_of_not_monic _ hq]

/-- Right division by `q` is additive. -/
theorem add_divByMonicRight (p₁ p₂ q : R[X]) :
    (p₁ + p₂).divByMonicRight q = p₁.divByMonicRight q + p₂.divByMonicRight q :=
  (add_divByMonicRight_modByMonicRight p₁ p₂ q).1

/-- Right remainder modulo `q` is additive. -/
theorem add_modByMonicRight (p₁ p₂ q : R[X]) :
    (p₁ + p₂).modByMonicRight q = p₁.modByMonicRight q + p₂.modByMonicRight q :=
  (add_divByMonicRight_modByMonicRight p₁ p₂ q).2

/-- Right division commutes with negation. -/
theorem neg_divByMonicRight (p q : R[X]) : (-p).divByMonicRight q = -(p.divByMonicRight q) := by
  rw [eq_neg_iff_add_eq_zero, ← add_divByMonicRight, neg_add_cancel, zero_divByMonicRight]

/-- Right remainder commutes with negation. -/
theorem neg_modByMonicRight (p q : R[X]) : (-p).modByMonicRight q = -(p.modByMonicRight q) := by
  rw [eq_neg_iff_add_eq_zero, ← add_modByMonicRight, neg_add_cancel, zero_modByMonicRight]

/-- Right division respects subtraction. -/
theorem sub_divByMonicRight (p₁ p₂ q : R[X]) :
    (p₁ - p₂).divByMonicRight q = p₁.divByMonicRight q - p₂.divByMonicRight q := by
  simp [sub_eq_add_neg, add_divByMonicRight, neg_divByMonicRight]

/-- Right remainder respects subtraction. -/
theorem sub_modByMonicRight (p₁ p₂ q : R[X]) :
    (p₁ - p₂).modByMonicRight q = p₁.modByMonicRight q - p₂.modByMonicRight q := by
  simp [sub_eq_add_neg, add_modByMonicRight, neg_modByMonicRight]

private theorem C_mul_divByMonicRight_modByMonicRight (c : R) (p q : R[X]) :
    (C c * p).divByMonicRight q = C c * p.divByMonicRight q ∧
      (C c * p).modByMonicRight q = C c * p.modByMonicRight q := by
  by_cases hq : q.Monic
  · rcases subsingleton_or_nontrivial R with _ | _
    · simp [eq_iff_true_of_subsingleton]
    · exact (div_modByMonicRight_unique (C c * p.divByMonicRight q)
        (C c * p.modByMonicRight q) hq ⟨by
          rw [mul_assoc, ← mul_add, modByMonicRight_add_div],
          ((degree_smul_le c _).trans_lt (degree_modByMonicRight_lt p hq)).trans_eq'
            (by rw [smul_eq_C_mul])⟩).imp Eq.symm Eq.symm
  · simp [divByMonicRight_eq_of_not_monic _ hq, modByMonicRight_eq_of_not_monic _ hq]

/-- Left multiplication by a constant polynomial `C c` commutes with `divByMonicRight`. -/
theorem C_mul_divByMonicRight (c : R) (p q : R[X]) :
    (C c * p).divByMonicRight q = C c * p.divByMonicRight q :=
  (C_mul_divByMonicRight_modByMonicRight c p q).1

/-- Left multiplication by a constant polynomial `C c` commutes with `modByMonicRight`. -/
theorem C_mul_modByMonicRight (c : R) (p q : R[X]) :
    (C c * p).modByMonicRight q = C c * p.modByMonicRight q :=
  (C_mul_divByMonicRight_modByMonicRight c p q).2

/-- The natural degree of `p.divByMonicRight q` for monic `q` is `p.natDegree - q.natDegree`. -/
theorem natDegree_divByMonicRight (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p.divByMonicRight q).natDegree = p.natDegree - q.natDegree := by
  simpa only [← opRingEquiv_op_divByMonicRight, natDegree_opRingEquiv, unop_op] using
    natDegree_divByMonic (opRingEquiv R (op p)) ((monic_opRingEquiv_iff (op q)).mpr hq)

/-- For monic `q` with `q.degree ≤ p.degree`,
`(p.divByMonicRight q).degree + q.degree = p.degree`. -/
theorem degree_add_divByMonicRight {p q : R[X]} (hq : q.Monic) (h : q.degree ≤ p.degree) :
    (p.divByMonicRight q).degree + q.degree = p.degree := by
  simpa only [← opRingEquiv_op_divByMonicRight, degree_opRingEquiv, unop_op, add_comm] using
    degree_add_divByMonic (p := opRingEquiv R (op p))
      ((monic_opRingEquiv_iff (op q)).mpr hq) (by simpa [degree_opRingEquiv] using h)

/-- Right division by a monic polynomial of degree at most `p.degree` preserves the leading
coefficient. -/
theorem leadingCoeff_divByMonicRight_of_monic {p q : R[X]} (hq : q.Monic)
    (h : q.degree ≤ p.degree) : (p.divByMonicRight q).leadingCoeff = p.leadingCoeff := by
  nontriviality R
  have hmod : (p.modByMonicRight q).degree < (p.divByMonicRight q * q).degree := by
    rw [hq.degree_mul, degree_add_divByMonicRight hq h]
    exact (degree_modByMonicRight_lt p hq).trans_le h
  nth_rw 2 [← modByMonicRight_add_div p q]
  rw [leadingCoeff_add_of_degree_lt hmod, leadingCoeff_mul_monic hq]

/-- Right division by `X - C b` preserves the leading coefficient when `p.degree ≠ 0`. -/
theorem leadingCoeff_divByMonicRight_X_sub_C (p : R[X]) (hp : p.degree ≠ 0) (b : R) :
    (p.divByMonicRight (X - C b)).leadingCoeff = p.leadingCoeff := by
  nontriviality R
  rcases hp.lt_or_gt with hd | hd
  · rw [degree_eq_bot.mp (Nat.WithBot.lt_zero_iff.mp hd), zero_divByMonicRight]
  refine leadingCoeff_divByMonicRight_of_monic (monic_X_sub_C b) ?_
  rwa [degree_X_sub_C, Nat.WithBot.one_le_iff_zero_lt]

/-- Explicit coefficient formula for right division by `X - C b`. -/
theorem coeff_divByMonicRight_X_sub_C (p : R[X]) (b : R) (n : ℕ) :
    (p.divByMonicRight (X - C b)).coeff n =
      ∑ i ∈ Finset.Icc (n + 1) p.natDegree, p.coeff i * b ^ (i - (n + 1)) := by
  have h := coeff_divByMonic_X_sub_C (opRingEquiv R (op p)) (op b) n
  have hL : (opRingEquiv R (op p) /ₘ (X - C (op b))).coeff n =
      op ((p.divByMonicRight (X - C b)).coeff n) := by
    rw [← opRingEquiv_op_C, ← opRingEquiv_op_X, ← map_sub, ← op_sub,
      ← opRingEquiv_op_divByMonicRight]
    simpa only [unop_op] using coeff_opRingEquiv (op (p.divByMonicRight (X - C b))) n
  rw [hL, natDegree_opRingEquiv, unop_op] at h
  apply op_injective
  rw [h]
  simp [← op_pow, ← op_mul]

/-- **Right remainder theorem over an arbitrary ring.** The right remainder of `p` modulo
`X - C b` is `C (p.eval b)`. -/
@[simp]
theorem modByMonicRight_X_sub_C_eq_C_eval (p : R[X]) (b : R) :
    p.modByMonicRight (X - C b) = C (p.eval b) := by
  nontriviality R
  have hd : (p.modByMonicRight (X - C b)).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp <|
      (degree_modByMonicRight_lt p (monic_X_sub_C b)).trans_eq (degree_X_sub_C b)
  have he : (p.modByMonicRight (X - C b) + p.divByMonicRight (X - C b) * (X - C b)).eval b =
      p.eval b := congrArg (eval b) (modByMonicRight_add_div p (X - C b))
  rw [eq_C_of_degree_le_zero hd] at he ⊢
  rw [eval_add, eval_C, eval_mul_X_sub_C, add_zero] at he
  rw [he]

/-- If `p.eval b = 0`, then `p.divByMonicRight (X - C b) * (X - C b) = p`. -/
theorem divByMonicRight_mul_X_sub_C_eq {p : R[X]} {b : R} (h : p.eval b = 0) :
    p.divByMonicRight (X - C b) * (X - C b) = p := by
  have hdiv := modByMonicRight_add_div p (X - C b)
  rwa [modByMonicRight_X_sub_C_eq_C_eval, h, C_0, zero_add] at hdiv

/-- Mapping coefficients along a ring homomorphism commutes with `divByMonicRight` for a monic
divisor `q`. -/
theorem map_divByMonicRight {S : Type*} [Ring S] (f : R →+* S) (p : R[X]) {q : R[X]}
    (hq : q.Monic) :
    (p.divByMonicRight q).map f = (p.map f).divByMonicRight (q.map f) := by
  apply op_injective
  apply (opRingEquiv S).injective
  rw [opRingEquiv_op_map, opRingEquiv_op_divByMonicRight, opRingEquiv_op_divByMonicRight,
    opRingEquiv_op_map, opRingEquiv_op_map]
  exact Polynomial.map_divByMonic f.op ((monic_opRingEquiv_iff (op q)).mpr hq)

/-- Mapping coefficients along a ring homomorphism commutes with `modByMonicRight` for a monic
divisor `q`. -/
theorem map_modByMonicRight {S : Type*} [Ring S] (f : R →+* S) (p : R[X]) {q : R[X]}
    (hq : q.Monic) :
    (p.modByMonicRight q).map f = (p.map f).modByMonicRight (q.map f) := by
  apply op_injective
  apply (opRingEquiv S).injective
  rw [opRingEquiv_op_map, opRingEquiv_op_modByMonicRight, opRingEquiv_op_modByMonicRight,
    opRingEquiv_op_map, opRingEquiv_op_map]
  exact Polynomial.map_modByMonic f.op ((monic_opRingEquiv_iff (op q)).mpr hq)

end RightDiv

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- At a root `x` of a monic polynomial `q`, the value `p(x)` is the combination of the powers
`x ^ i`, for `i < deg q`, with the coefficients of the remainder of `p` modulo `q`. -/
theorem sum_coeff_modByMonic_smul_pow {A : Type*} [Ring A] [Algebra R A] {q : R[X]} {x : A}
    (hq : q.Monic) (hx : aeval x q = 0) (p : R[X]) :
    ∑ i : Fin q.natDegree, (p %ₘ q).coeff i • x ^ (i : ℕ) = aeval x p := by
  rw [← aeval_modByMonic_eq_self_of_root hx]
  conv_rhs => rw [← sum_modByMonic_coeff (p := p) hq degree_le_natDegree]
  simp [aeval_monomial, Algebra.smul_def]

/-- **An element divides the value of `p` at itself exactly when it divides the constant
coefficient of `p`**, since `a ∣ p(a) - p(0)`. -/
theorem dvd_eval_self_iff {a : R} {p : R[X]} : a ∣ p.eval a ↔ a ∣ p.coeff 0 := by
  have h := sub_dvd_eval_sub a 0 p
  rw [sub_zero, ← coeff_zero_eq_eval_zero] at h
  exact dvd_iff_dvd_of_dvd_sub h

/-- The quotient of `(X - a) q` by `X - z` is `q` plus `z - a` times the quotient of `q` by
`X - z`. -/
theorem X_sub_C_mul_divByMonic_X_sub_C (q : R[X]) (a z : R) :
    (X - C a) * q /ₘ (X - C z) = q + C (z - a) * (q /ₘ (X - C z)) := by
  have h : (X - C a) * q = (X - C z) * q + (z - a) • q := by
    rw [smul_eq_C_mul, C_sub]
    ring
  rw [h, add_divByMonic, smul_divByMonic, mul_divByMonic_cancel_left _ (monic_X_sub_C z),
    smul_eq_C_mul]

/-- **The quotient of `p` by `X - x` is a divided difference**: `y - x` times its value at `y` is
`p(y) - p(x)`. -/
theorem sub_mul_eval_divByMonic_X_sub_C (p : R[X]) (x y : R) :
    (y - x) * (p /ₘ (X - C x)).eval y = p.eval y - p.eval x := by
  have h := congrArg (eval y) (modByMonic_add_div p (X - C x))
  exact eq_sub_of_add_eq' (by simpa [modByMonic_X_sub_C_eq_C_eval] using h)

/-- **The divided difference is symmetric**: the value at `y` of the quotient of `p` by `X - x`,
which is `(p(y) - p(x)) / (y - x)` when `y - x` is invertible, equals the value at `x` of the
quotient of `p` by `X - y`. -/
theorem eval_divByMonic_X_sub_C_comm (p : R[X]) (x y : R) :
    (p /ₘ (X - C x)).eval y = (p /ₘ (X - C y)).eval x := by
  have hX (q : R[X]) (z w : R) :
      (X * q /ₘ (X - C z)).eval w = q.eval w + z * (q /ₘ (X - C z)).eval w := by
    simpa using congrArg (eval w) (X_sub_C_mul_divByMonic_X_sub_C q 0 z)
  induction p using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [add_divByMonic, add_divByMonic, eval_add, eval_add, hp, hq]
  | monomial n a ih =>
    rw [show C a * X ^ (n + 1) = X * (C a * X ^ n) by ring, hX, hX]
    linear_combination x * ih + sub_mul_eval_divByMonic_X_sub_C (C a * X ^ n) y x

/-- If `q ≡ Φ a` modulo `t`, the remainder of `q` modulo the monic `Φ` is divisible by `t`. -/
theorem C_dvd_modByMonic_of_dvd_sub_mul {q Φ a : R[X]} {t : R} (hΦ : Φ.Monic)
    (h : C t ∣ q - Φ * a) : C t ∣ q %ₘ Φ := by
  obtain ⟨s, hs⟩ := h
  have hq : q = t • s + Φ * a := by rw [smul_eq_C_mul, ← hs]; ring
  rw [hq, add_modByMonic, smul_modByMonic, (modByMonic_eq_zero_iff_dvd hΦ).mpr (dvd_mul_right _ _),
    add_zero, smul_eq_C_mul]
  exact dvd_mul_right _ _

/-- If `q ≡ Φ a` modulo `t`, the quotient of `q` by the monic `Φ` is congruent to `a` modulo
`t`. -/
theorem C_dvd_divByMonic_sub_of_dvd_sub_mul {q Φ a : R[X]} {t : R} (hΦ : Φ.Monic)
    (h : C t ∣ q - Φ * a) : C t ∣ q /ₘ Φ - a := by
  obtain ⟨s, hs⟩ := h
  have hq : q = t • s + Φ * a := by rw [smul_eq_C_mul, ← hs]; ring
  rw [hq, add_divByMonic, smul_divByMonic, mul_divByMonic_cancel_left _ hΦ, add_sub_cancel_right,
    smul_eq_C_mul]
  exact dvd_mul_right _ _

/-- A monic `Φ` of positive degree divides a constant `C r` modulo `t` only if `t ∣ r`. -/
theorem Monic.dvd_of_C_dvd_C_sub_mul {Φ a : R[X]} {t r : R} (hΦ : Φ.Monic)
    (hΦ0 : 0 < Φ.natDegree) (h : C t ∣ C r - Φ * a) : t ∣ r := by
  nontriviality R
  have hmod := C_dvd_modByMonic_of_dvd_sub_mul hΦ h
  rw [(modByMonic_eq_self_iff hΦ).2 (degree_C_le.trans_lt (by
    rwa [degree_eq_natDegree hΦ.ne_zero, Nat.cast_pos]))] at hmod
  simpa using (C_dvd_iff_dvd_coeff _ _).1 hmod 0

/-- If a monic `f` is a multiple of a monic `Φ` modulo `t`, then either `t` is a unit or `Φ` has
degree at most that of `f`. -/
theorem Monic.isUnit_or_natDegree_le_of_C_dvd_sub_mul {f Φ a : R[X]} {t : R} (hf : f.Monic)
    (hΦ : Φ.Monic) (hfa : C t ∣ f - Φ * a) : IsUnit t ∨ Φ.natDegree ≤ f.natDegree := by
  by_cases ht : Ideal.span {t} = ⊤
  · exact .inl (Ideal.span_singleton_eq_top.mp ht)
  refine .inr ?_
  have : Nontrivial (R ⧸ Ideal.span {t}) := Ideal.Quotient.nontrivial_iff.mpr ht
  set φ := Ideal.Quotient.mk (Ideal.span {t})
  have hφt : φ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  have hmap : f.map φ = Φ.map φ * a.map φ := by
    obtain ⟨s, hs⟩ := hfa
    have h0 : (f - Φ * a).map φ = 0 := by rw [hs, Polynomial.map_mul, map_C, hφt, C_0, zero_mul]
    rwa [Polynomial.map_sub, Polynomial.map_mul, sub_eq_zero] at h0
  have ha : a.map φ ≠ 0 := fun h ↦ (hf.map φ).ne_zero (by rw [hmap, h, mul_zero])
  have := congrArg natDegree hmap
  rw [hf.natDegree_map, (hΦ.map φ).natDegree_mul' ha, hΦ.natDegree_map] at this
  omega

/-- A divisor `f` of a monic polynomial `F`, for instance `F` itself, cancels constants that are
not zero divisors: if `f` divides `C c * p`, then `f` divides `p`. -/
theorem Monic.dvd_of_dvd_C_mul {F f p : R[X]} (hF : F.Monic) (hf : f ∣ F) {c : R}
    (hc : IsLeftRegular c) (h : f ∣ C c * p) : f ∣ p := by
  -- Writing `F = f k`, the monic `F` divides `C c * (p * k)`, hence `p * k`, and the cofactor `k`
  -- cancels as it is not a zero divisor, since `F` is not.
  obtain ⟨k, rfl⟩ := hf
  have hpk : f * k ∣ C c * (p * k) := by
    rw [← mul_assoc]
    exact mul_dvd_mul_right h k
  rw [← modByMonic_eq_zero_iff_dvd hF, ← smul_eq_C_mul, smul_modByMonic] at hpk
  have := (modByMonic_eq_zero_iff_dvd hF).1
    (hc.isSMulRegular.polynomial (hpk.trans (smul_zero c).symm))
  rw [mul_comm f, mul_comm p] at this
  exact hF.isRegular.left.of_mul.dvd_cancel_left.1 this

/-- If `f` divides a monic polynomial `F` and the ideal `(f, g)` contains a constant `c` that is
not a zero divisor, then `f * g` divides every common multiple of `f` and `g`. -/
theorem Monic.mul_dvd_of_C_mem_span_pair {F f g x : R[X]} (hF : F.Monic) (hf : f ∣ F) {c : R}
    (hc : IsLeftRegular c) (hfg : C c ∈ Ideal.span {f, g}) (hfx : f ∣ x) (hgx : g ∣ x) :
    f * g ∣ x := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hfg
  obtain ⟨h, rfl⟩ := hgx
  rw [mul_comm g]
  refine mul_dvd_mul_right (hF.dvd_of_dvd_C_mul hf hc ?_) g
  rw [← hab, add_mul, mul_assoc b]
  exact dvd_add ((dvd_mul_left f a).mul_right h) (hfx.mul_left b)

end CommRing

end Polynomial
