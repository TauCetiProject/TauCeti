/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Sign.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Polynomial.Eval.Sign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Factorial.NatCast

/-!
# Polynomial derivatives

This file records auxiliary results relating Mathlib's polynomial derivative APIs, computing
iterated derivatives and their values after a linear change of variables, and controlling degrees
of derivatives under coefficient maps.
The derivative of a cubic `a (X - e₁)(X - e₂)(X - e₃)` at the root `e₁` is
`a (e₁ - e₂)(e₁ - e₃)`.
The roots of all nonzero iterated derivatives of a polynomial form a finite set.
If `p.derivative ≠ 0` (always the case for nonconstant `p` in characteristic zero), then at a
root of `p` of multiplicity `m` the root multiplicity of `p.derivative` is at least `m - 1`, so a
simple root of `p` need not be a root of `p.derivative`; together with the roots of
`p.derivative` that are not roots of `p`, this bounds `p.roots` as a multiset in terms of
`p.derivative.roots` and the distinct roots of `p`. If `p ∤ j h p'`, then
`pʲ ∤ (pʲ h)'`: differentiation lowers the multiplicity of `p`
by exactly one (`Polynomial.not_pow_dvd_derivative_pow_mul`).

The derivation `Polynomial.derivative'` has `Polynomial.derivative` as its underlying function,
and every scalar multiple of it is locally nilpotent.

For a polynomial `p` with coefficients in an `R`-algebra `S`, possibly noncommutative, evaluating
`p′` at the central element `algebraMap R S t` expands as a sum of the coefficients of `p`
weighted by scalars depending on `t`.

A coefficient map can lower the degree of a polynomial, and in positive characteristic it can
lower the degree of a derivative even when it preserves the degree of the polynomial itself.
Over an additively torsion-free target the second phenomenon cannot occur: preserving the degree
of `p` preserves the degree of `p.derivative`.

At a unit root `u`, the derivative of a reflected polynomial at `u⁻¹` is a unit multiple of
its original derivative at `u` (`Polynomial.eval_derivative_reflect_mul_pow`).

Over any semiring, a self-reciprocal polynomial `p` of even degree bound `2 g`, one with
`X ^ (2 g) p (1 / X) = p (X)`, satisfies `p' (1) = g p (1)`: the coefficients in degrees `i` and
`2 g - i` agree and their weights `i` and `2 g - i` add up to `2 g`. The characteristic polynomial
of a symplectic matrix is the basic example. Over any ring, the coefficients weighted by `c - i`
in degree `i` add up to `p (1) c - p' (1)` (`Polynomial.sum_range_coeff_mul_sub_natCast`).

For `δ ≠ 0` over a semiring without zero divisors, the operator `q ↦ q' + δ q` and all of its
iterates preserve the degree of a polynomial and have trivial kernel.

Over any commutative ring, the quotient of `p` by `X - a` takes the value `p' (a)` at `a`, and the
remainder of `p` modulo `(X - a) ^ 2` is `p (a) + p' (a) (X - a)`
(`Polynomial.modByMonic_X_sub_C_sq`).

Over any semiring, the coefficient of `p q'` in degree `deg p + deg q - 1` is
`leadingCoeff p · leadingCoeff q · deg q`.

Over a possibly noncommutative semiring, the derivative of `f ^ n` is the sum of the `n` products
`f ^ k * f′ * f ^ (n - 1 - k)` (`Polynomial.derivative_pow_eq_sum`), the form of `derivative_pow`
that does not move `f′` past powers of `f`.

In positive characteristic `p`, every iterated derivative `derivative^[k] f` of order `k ≥ p`
vanishes identically (`Polynomial.iterate_derivative_eq_zero_of_charP`), since `p` divides `k !`.

Over a `ℚ≥0`-algebra, such as a division ring of characteristic zero, the derivative is surjective
(`Polynomial.derivative_surjective`): every polynomial has an antiderivative. In positive
characteristic `p` it is not (`Polynomial.derivative_not_surjective_of_charP`), as `X ^ (p - 1)`
has no antiderivative.

Iterated formal derivatives preserve nonnegativity of coefficients whenever addition is monotone
(`Polynomial.coeff_iterate_derivative_nonneg`), and so, over an ordered semiring, take nonnegative
values at nonnegative points (`Polynomial.eval_iterate_derivative_nonneg`).

As linear endomorphisms of `R[X]`, the derivative and multiplication by `X` satisfy the Weyl
relation `d x = x d + 1` (`Polynomial.derivative_mul_mulLeft_X`).

The Euler operator `p ↦ X * p'` maps the product `(X - C a) ^ (j + 1) * X ^ k` to a combination of
the two neighbouring products `(X - C a) ^ j * X ^ (k + 1)` and `(X - C a) ^ (j + 1) * X ^ k`
(`Polynomial.X_mul_derivative_X_sub_C_pow_succ_mul_X_pow`). On a polynomial written as a
combination of the family `(X - C a) ^ q * X ^ (n - q)`, it therefore acts by a two-term recurrence
on the coefficients of that combination, as for the Eulerian numbers.

At a root `x` of `f = X ^ e + r θ`, for instance of an Eisenstein polynomial, the derivative
satisfies `x f'(x) = r (x θ'(x) - e θ(x))` (`Polynomial.mul_aeval_derivative_X_pow_add_C_mul`).

Over any semiring, commutative or not, the derivative of a shifted power `(X + c) ^ m` is
`m • (X + c) ^ (m - 1)` (`Polynomial.derivative_X_add_C_pow_eq_nsmul`), and the derivative of a
combination of the products `(X + a) ^ (n + 1 - k) (X + b) ^ k` is a combination of the products
`(X + a) ^ (n - k) (X + b) ^ k` with explicit coefficients
(`Polynomial.derivative_sum_smul_X_add_C_pow_mul_X_add_C_pow`).

Over an additively cancellative semiring in which multiplication by each nonzero natural number is
injective, such as `ℕ` or a `ℚ`-algebra, a polynomial is determined by its derivative together
with its value at one point (`Polynomial.eq_of_derivative_eq_of_eval_eq`).

The constant coefficient of `derivative^[k] p`, its value at `0`, is `k !` times the `k`-th
coefficient of `p` (`Polynomial.coeff_zero_iterate_derivative`); for `p = X ^ m` it is `m !` when
`k = m` and `0` otherwise (`Polynomial.coeff_zero_iterate_derivative_X_pow`).

Differentiation lowers the degree of a nonconstant polynomial, so properties of polynomials can be
proved by induction along derivatives (`Polynomial.derivative_induction`). Over a strictly ordered
ring the leading coefficient of the derivative of a nonconstant polynomial has the sign of the
leading coefficient of the polynomial (`Polynomial.sign_leadingCoeff_derivative`).

Multiplying the derivative of `p` by `X` multiplies its `k`-th coefficient by `k`
(`Polynomial.coeff_X_mul_derivative`); the `k`-th coefficient of the second derivative is
`(k + 2) (k + 1)` times the `(k + 2)`-th coefficient of `p`
(`Polynomial.coeff_derivative_derivative`), and multiplying the second derivative by `X ^ 2`
multiplies the `k`-th coefficient by `k (k - 1)`
(`Polynomial.coeff_X_sq_mul_derivative_derivative`).

Iterating the Euler operator multiplies the `k`-th coefficient by powers of `k`
(`Polynomial.coeff_iterate_X_mul_derivative`). Hence, for `p = ∑ aₖ X ^ k`, divisibility by
`(X - C r) ^ n` makes the weighted sums `∑ aₖ k ^ l r ^ k`, `l < n`, vanish, and is equivalent to
this when `r` and the factorials below `n` are left regular
(`Polynomial.X_sub_C_pow_dvd_iff_forall_sum_mul_pow_mul_pow_eq_zero`).

Multiplying the derivative of `p = c X ^ m (1 - X) ^ n` by `X (1 - X)` gives `(m - (m + n) X) p`
(`Polynomial.X_mul_one_sub_X_mul_derivative_C_mul_X_pow_mul_one_sub_X_pow`), as for the Bernstein
and Belyi polynomials.
-/

public section

namespace Polynomial

open Set

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The roots of the nonzero derivatives of `p`, of every order, form a finite set. -/
theorem finite_setOfPred_isRoot_iterate_derivative (p : R[X]) :
    {z | ∃ k, derivative^[k] p ≠ 0 ∧ (derivative^[k] p).IsRoot z}.Finite := by
  have hk : {k | derivative^[k] p ≠ 0}.Finite := (finite_Iic p.natDegree).subset
    fun k hk ↦ not_lt.1 fun h ↦ hk (iterate_derivative_eq_zero h)
  exact (hk.biUnion fun k hk ↦ finite_setOfPred_isRoot hk).subset
    fun z ⟨k, hk, hz⟩ ↦ mem_biUnion hk hz

/-- If `p.derivative ≠ 0`, then at each root of `p` of multiplicity `m` the root multiplicity of
`p.derivative` is at least `m - 1`, in any characteristic (so a simple root of `p` need not be a
root of `p.derivative`); the distinct roots of `p.derivative` that are not roots of `p` come on
top. Counted with multiplicity, `p.roots` together with those extra roots is therefore bounded
by `p.derivative.roots` together with one copy of each distinct root of `p`. The hypothesis is
needed: over `ZMod 2`, `X ^ 2` has roots `{0, 0}` and derivative `0`. -/
theorem roots_add_roots_derivative_sdiff_roots_le_roots_derivative_add_roots_toFinset_of_ne_zero
    [DecidableEq R] {p : R[X]} (hp : p.derivative ≠ 0) :
    p.roots + (p.derivative.roots.toFinset \ p.roots.toFinset).val ≤
      p.derivative.roots + p.roots.toFinset.val := by
  refine Multiset.le_iff_count.2 fun x ↦ ?_
  simp only [Multiset.count_add, Multiset.count_eq_of_nodup (Finset.nodup _), Finset.mem_val,
    Finset.mem_sdiff, Multiset.mem_toFinset]
  by_cases hx : x ∈ p.roots
  · have := rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero p x hp
    simp only [hx, count_roots, ite_true, not_true_eq_false, and_false, ite_false]
    omega
  · simp only [hx, Multiset.count_eq_zero.2 hx, ite_false, not_false_eq_true, and_true,
      zero_add, add_zero]
    split_ifs with hx'
    exacts [Multiset.count_pos.2 hx', Nat.zero_le _]

/-- In characteristic zero, the bound of
`roots_add_roots_derivative_sdiff_roots_le_roots_derivative_add_roots_toFinset_of_ne_zero` holds
for every `p`: if `p.derivative = 0`, then `p` is constant and both sides are `0`. -/
theorem roots_add_roots_derivative_sdiff_roots_le_roots_derivative_add_roots_toFinset
    [CharZero R] [DecidableEq R] (p : R[X]) :
    p.roots + (p.derivative.roots.toFinset \ p.roots.toFinset).val ≤
      p.derivative.roots + p.roots.toFinset.val := by
  rcases eq_or_ne p.derivative 0 with hp | hp
  · rw [eq_C_of_derivative_eq_zero hp]
    simp
  · exact
      roots_add_roots_derivative_sdiff_roots_le_roots_derivative_add_roots_toFinset_of_ne_zero hp

/-- If `p ∤ j h p'`, differentiation lowers the multiplicity of `p` in `pʲ h` by exactly one.
For prime `p` it suffices that none of `j`, `h`, `p'` is divisible by `p`. -/
theorem not_pow_dvd_derivative_pow_mul {p h : R[X]} {j : ℕ}
    (hd : ¬p ∣ C (j : R) * h * derivative p) : ¬p ^ j ∣ derivative (p ^ j * h) := by
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 :=
    ⟨j - 1, by rcases j with _ | j <;> simp_all⟩
  intro hdvd
  rw [derivative_mul, derivative_pow_succ] at hdvd
  apply hd
  rw [Nat.cast_add_one, ← mul_dvd_mul_iff_left (pow_ne_zero k hp), ← pow_succ]
  convert (dvd_add_left (dvd_mul_right _ _)).mp hdvd using 1
  ring

end Polynomial

namespace TauCeti

open Polynomial

variable {R S : Type*}

/-- The derivation `derivative'` has the ordinary polynomial derivative as its underlying
function. -/
theorem _root_.Polynomial.coe_derivative' [CommSemiring R] :
    ⇑(derivative' : Derivation R R[X] R[X]) = derivative :=
  _root_.funext derivative'_apply

/-- The scaled derivative `r • d / dX` is locally nilpotent: some iterate of it kills each
polynomial. -/
theorem _root_.Polynomial.exists_iterate_smul_derivative'_apply_eq_zero [CommSemiring R] (r : R)
    (p : R[X]) : ∃ n, (r • derivative' : Derivation R R[X] R[X])^[n] p = 0 := by
  refine ⟨p.natDegree + 1, ?_⟩
  rw [← Derivation.coeFn_coe, ← FunLike.coe_pow_eq_iterate, Derivation.coe_smul_linearMap, smul_pow,
    LinearMap.smul_apply, _root_.pow_apply_eq_iterate, Derivation.coeFn_coe, coe_derivative',
    iterate_derivative_eq_zero (Nat.lt_succ_self _), smul_zero]

/-- The `k`-th derivative of `p (a X + b)` is `a ^ k p⁽ᵏ⁾ (a X + b)`. -/
theorem _root_.Polynomial.iterate_derivative_comp_C_mul_X_add_C [CommSemiring R] (p : R[X])
    (a b : R) (k : ℕ) :
    derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Function.iterate_succ_apply', ih, derivative_comp, derivative_pow, pow_succ, C_mul]
    ring

/-- The `k`-th derivative of `p (a X)` is `a ^ k p⁽ᵏ⁾ (a X)`. -/
theorem _root_.Polynomial.iterate_derivative_comp_C_mul_X [CommSemiring R] (p : R[X]) (a : R)
    (k : ℕ) :
    derivative^[k] (p.comp (C a * X)) = C (a ^ k) * (derivative^[k] p).comp (C a * X) := by
  simpa using p.iterate_derivative_comp_C_mul_X_add_C a 0 k

/-- The `k`-th derivative of `p (a X + b)` at `x` is `a ^ k` times the `k`-th derivative of `p`
at `a x + b`. -/
theorem _root_.Polynomial.eval_iterate_derivative_comp_C_mul_X_add_C [CommSemiring R]
    (p : R[X]) (a b x : R) (k : ℕ) :
    (derivative^[k] (p.comp (C a * X + C b))).eval x =
      a ^ k * (derivative^[k] p).eval (a * x + b) := by
  simp only [iterate_derivative_comp_C_mul_X_add_C, eval_mul, eval_C, eval_comp, eval_add, eval_X]

/-- The `k`-th derivative of `p (a X)` at `x` is `a ^ k` times the `k`-th derivative of `p` at
`a x`. -/
theorem _root_.Polynomial.eval_iterate_derivative_comp_C_mul_X [CommSemiring R] (p : R[X])
    (a x : R) (k : ℕ) :
    (derivative^[k] (p.comp (C a * X))).eval x = a ^ k * (derivative^[k] p).eval (a * x) := by
  simpa using p.eval_iterate_derivative_comp_C_mul_X_add_C a 0 x k

/-- The derivative of the cubic `a (X - e₁)(X - e₂)(X - e₃)` at its root `e₁` is
`a (e₁ - e₂)(e₁ - e₃)`. -/
theorem _root_.Polynomial.eval_derivative_C_mul_X_sub_C_mul_X_sub_C_mul_X_sub_C [CommRing R]
    (a e₁ e₂ e₃ : R) :
    (C a * (X - C e₁) * (X - C e₂) * (X - C e₃)).derivative.eval e₁ =
      a * (e₁ - e₂) * (e₁ - e₃) := by
  simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, eval_add, eval_mul,
    eval_sub, eval_C, eval_X, eval_one, eval_zero]
  ring

/-- At a unit root `u` of `p`, reflection at a degree bound `k + 1` changes its derivative at the
reciprocal root by the factor `-u / u^k`, expressed without division. -/
theorem _root_.Polynomial.eval_derivative_reflect_mul_pow [CommRing R] (p : R[X])
    {k : ℕ} (hk : p.natDegree ≤ k + 1) (u : Rˣ) (hu : p.IsRoot (u : R)) :
    (p.reflect (k + 1)).derivative.eval (↑u⁻¹ : R) * (u : R) ^ k =
      -(u : R) * p.derivative.eval (u : R) := by
  by_cases hp : p = 0
  · simp [hp]
  have := Nontrivial.of_polynomial_ne hp
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hu
  have hqne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hp)
  have hdeg : p.natDegree = 1 + q.natDegree := by
    rw [hq, (monic_X_sub_C (u : R)).natDegree_mul' hqne, natDegree_X_sub_C]
  have hqk : q.natDegree ≤ k := by omega
  have hreflect : p.reflect (k + 1) = (1 - C (u : R) * X) * q.reflect k := by
    rw [hq, Nat.add_comm k 1, reflect_mul _ _ (by simp) hqk]
    simp [reflect_sub, reflect_C]
  let : Invertible (u : R) := u.isUnit.invertible
  have heval : (q.reflect k).eval (↑u⁻¹ : R) * (u : R) ^ k = q.eval (u : R) := by
    simpa only [invOf_units, eval₂_id] using
      eval₂_reflect_mul_pow (RingHom.id R) (u : R) k q hqk
  rw [hreflect, hq]
  simp [derivative_mul, mul_assoc, heval]

/-- **Reciprocal-polynomial identity.** A polynomial `p` of degree at most `2 g` which is its own
reflection at `2 g`, that is `X ^ (2 g) p (1 / X) = p (X)`, satisfies `p' (1) = g p (1)`. This
holds over any semiring, commutative or not. -/
theorem _root_.Polynomial.derivative_eval_one_of_reflect_eq [Semiring R] {p : R[X]} {g : ℕ}
    (hp : p.natDegree ≤ 2 * g) (h : p.reflect (2 * g) = p) :
    p.derivative.eval 1 = g * p.eval 1 := by
  have hlt : p.natDegree < 2 * g + 1 := Nat.lt_succ_of_le hp
  -- Both sides are sums over the degrees up to `2 g`; split them into the pairs of degrees `i`
  -- and `2 g - i` with `i < g`, and the middle degree `g`.
  rw [Nat.cast_comm, derivative_eval, sum_over_range' _ (fun _ ↦ by simp) _ hlt,
    eval_eq_sum_range' hlt, Finset.sum_mul, Finset.sum_range_two_mul_add_one_eq_sum_add_add,
    Finset.sum_range_two_mul_add_one_eq_sum_add_add]
  simp only [one_pow, mul_one]
  -- The coefficients in degrees `i` and `2 g - i` agree and their weights add up to `g + g`.
  refine congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi : i ≤ 2 * g := by have := Finset.mem_range.1 hi; omega
  have hc : p.coeff (2 * g - i) = p.coeff i := by
    conv_rhs => rw [← h]
    rw [coeff_reflect, revAt_le hi]
  have hw : (i : R) + (2 * g - i : ℕ) = g + g := by
    exact_mod_cast congrArg (Nat.cast : ℕ → R) (by omega : i + (2 * g - i) = g + g)
  rw [hc, ← mul_add, ← mul_add, hw]

/-- The coefficients of a polynomial `p` of degree below `n`, weighted by `c - i` in degree `i`,
add up to `p (1) c - p' (1)`. This holds over any ring, commutative or not. -/
theorem _root_.Polynomial.sum_range_coeff_mul_sub_natCast [Ring R] {p : R[X]} {n : ℕ}
    (hn : p.natDegree < n) (c : R) :
    ∑ i ∈ Finset.range n, p.coeff i * (c - i) = p.eval 1 * c - p.derivative.eval 1 := by
  rw [derivative_eval, sum_over_range' _ (fun _ ↦ by simp) _ hn, eval_eq_sum_range' hn,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp [mul_sub]

section AlgebraMap

variable [CommSemiring R] [Semiring S] [Algebra R S]

/-- Evaluating the derivative of a polynomial at the image of a scalar `t`, with the same range of
coefficients as `Polynomial.eval_algebraMap_eq_sum_range`. -/
theorem _root_.Polynomial.derivative_eval_algebraMap_eq_sum_range (p : S[X]) (t : R) :
    p.derivative.eval (algebraMap R S t) =
      ∑ i ∈ Finset.range (p.natDegree + 1), ((i : R) * t ^ (i - 1)) • p.coeff i := by
  rw [derivative_eval, sum_over_range _ fun n ↦ by simp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, Algebra.commutes]
  simp [mul_assoc]

end AlgebraMap

variable [Semiring R] [Semiring S] [HasUniqueDiv S]

/-- A coefficient map into an additively torsion-free semiring which preserves the degree of a
polynomial also preserves the degree of its derivative. -/
theorem _root_.Polynomial.natDegree_map_derivative_eq_of_natDegree_map_eq {f : R →+* S}
    {p : R[X]} (h : (p.map f).natDegree = p.natDegree) :
    (p.derivative.map f).natDegree = p.derivative.natDegree := by
  refine Nat.le_antisymm natDegree_map_le ?_
  rw [← derivative_map, natDegree_derivative (p.map f), h]
  exact natDegree_derivative_le p

section ShiftedDerivative

variable [NoZeroDivisors R] {δ : R} {q : R[X]}

/-- For `δ ≠ 0`, the coefficient of `X ^ deg q` in `q' + δ q` is `δ` times the leading coefficient
of `q`, so this polynomial is nonzero when `q` is. -/
private theorem coeff_natDegree_derivative_add_C_mul_ne_zero (hδ : δ ≠ 0) (hq : q ≠ 0) :
    (derivative q + C δ * q).coeff q.natDegree ≠ 0 := by
  rw [coeff_add, coeff_derivative, coeff_natDegree_succ_eq_zero, zero_mul, zero_add, coeff_C_mul]
  exact mul_ne_zero hδ (leadingCoeff_ne_zero.2 hq)

/-- For `δ ≠ 0`, the operator `q ↦ q' + δ q` (the derivative of `x ↦ q(x) e^(δ x)`, divided by
`e^(δ x)`) preserves the degree of a polynomial. -/
@[simp]
theorem _root_.Polynomial.natDegree_derivative_add_C_mul (hδ : δ ≠ 0) :
    (derivative q + C δ * q).natDegree = q.natDegree := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_
    (coeff_natDegree_derivative_add_C_mul_ne_zero hδ hq)
  exact natDegree_add_le_of_degree_le (natDegree_derivative_le q |>.trans (Nat.sub_le _ _))
    (natDegree_C_mul_le δ q)

/-- For `δ ≠ 0`, the operator `q ↦ q' + δ q` has trivial kernel. -/
@[simp]
theorem _root_.Polynomial.derivative_add_C_mul_eq_zero_iff (hδ : δ ≠ 0) :
    derivative q + C δ * q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hq
  exact coeff_natDegree_derivative_add_C_mul_ne_zero hδ hq (by rw [h, coeff_zero])

/-- For `δ ≠ 0`, every iterate of the operator `q ↦ q' + δ q` preserves the degree of a
polynomial. -/
@[simp]
theorem _root_.Polynomial.natDegree_iterate_derivative_add_C_mul (hδ : δ ≠ 0) (n : ℕ) :
    ((fun r ↦ derivative r + C δ * r)^[n] q).natDegree = q.natDegree := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', natDegree_derivative_add_C_mul hδ, ih]

/-- For `δ ≠ 0`, every iterate of the operator `q ↦ q' + δ q` has trivial kernel. -/
@[simp]
theorem _root_.Polynomial.iterate_derivative_add_C_mul_eq_zero_iff (hδ : δ ≠ 0) (n : ℕ) :
    (fun r ↦ derivative r + C δ * r)^[n] q = 0 ↔ q = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', derivative_add_C_mul_eq_zero_iff hδ, ih]

end ShiftedDerivative

end TauCeti

namespace Polynomial

/-- The quotient of `p` by `X - a` takes the value `p' (a)` at `a`, over any commutative ring.
Note that `a` need not be a root of `p`. -/
@[simp]
theorem eval_divByMonic_X_sub_C_self {R : Type*} [CommRing R] (p : R[X]) (a : R) :
    (p /ₘ (X - C a)).eval a = p.derivative.eval a := by
  simpa using congrArg (eval a) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p a)

/-- **Taylor's formula to first order.** The remainder of `p` modulo `(X - a) ^ 2` is
`p (a) + p' (a) (X - a)`, over any commutative ring. -/
theorem modByMonic_X_sub_C_sq {R : Type*} [CommRing R] (p : R[X]) (a : R) :
    p %ₘ (X - C a) ^ 2 = C (p.eval a) + C (p.derivative.eval a) * (X - C a) := by
  nontriviality R
  set g := p /ₘ (X - C a)
  -- `p = p (a) + (X - a) g` and `g = g (a) + (X - a) (g /ₘ (X - a))`, with `g (a) = p' (a)`.
  have hp := modByMonic_add_div p (X - C a)
  have hg := modByMonic_add_div g (X - C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at hp hg
  rw [eval_divByMonic_X_sub_C_self] at hg
  refine (div_modByMonic_unique (g /ₘ (X - C a)) _ ((monic_X_sub_C a).pow 2) ⟨?_, ?_⟩).2
  · linear_combination hp + (X - C a) * hg
  · rw [degree_eq_natDegree ((monic_X_sub_C a).pow 2).ne_zero, (monic_X_sub_C a).natDegree_pow,
      natDegree_X_sub_C]
    refine (degree_add_le _ _).trans_lt (max_lt (degree_C_le.trans_lt (by decide)) ?_)
    exact (degree_mul_le _ _).trans_lt (by grw [degree_C_le, degree_X_sub_C_le]; decide)

/-- The coefficient of `p * q'` in degree `deg p + deg q - 1` is
`leadingCoeff p · leadingCoeff q · deg q`, that is, `leadingCoeff p` times the coefficient of
`q'` in degree `deg q - 1`. That coefficient of `q'` need not be its leading coefficient: it
vanishes when the characteristic of `R` divides `deg q`, even if `q' ≠ 0`. If `q` is constant,
both sides are `0`, as `q' = 0`; this includes `q = 0`. If `p = 0`, both sides are `0` too. -/
theorem coeff_mul_derivative_natDegree_add_natDegree_sub_one {R : Type*} [Semiring R]
    (p q : R[X]) :
    (p * derivative q).coeff (p.natDegree + q.natDegree - 1) =
      p.leadingCoeff * q.leadingCoeff * q.natDegree := by
  rcases hq : q.natDegree with _ | n
  · simp [derivative_of_natDegree_zero hq]
  · rw [Nat.add_succ_sub_one, coeff_mul_add_eq_of_natDegree_le le_rfl
      ((natDegree_derivative_le q).trans_eq (by omega)), coeff_derivative, leadingCoeff,
      leadingCoeff, hq, Nat.cast_add_one, mul_assoc]

/-- The `(deg q - 1)`-th coefficient of `q'` is `q.leadingCoeff * q.natDegree`. If `q` is
constant (including `q = 0`), both sides are `0`. -/
theorem coeff_derivative_natDegree_sub_one {R : Type*} [Semiring R] (q : R[X]) :
    (derivative q).coeff (q.natDegree - 1) = q.leadingCoeff * q.natDegree := by
  simpa using coeff_mul_derivative_natDegree_add_natDegree_sub_one 1 q

/-- In positive characteristic `p`, every iterated ordinary derivative of order `k ≥ p` vanishes
identically, since `p` divides `k !`. -/
theorem iterate_derivative_eq_zero_of_charP {R : Type*} [Semiring R] {p : ℕ} [CharP R p]
    (hp : 0 < p) {k : ℕ} (hk : p ≤ k) (f : R[X]) :
    derivative^[k] f = 0 := by
  rw [iterate_derivative_eq_factorial_smul_sum, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_factorial_eq_zero_of_le hp (CharP.cast_eq_zero R p) hk, zero_smul]

/-- Over a `ℚ≥0`-algebra every polynomial is a derivative: the monomial `a X ^ n` is the
derivative of `(n + 1)⁻¹ a X ^ (n + 1)`. -/
theorem derivative_surjective {R : Type*} [Semiring R] [Algebra ℚ≥0 R] :
    Function.Surjective (derivative (R := R)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', derivative_add⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (((n + 1 : ℚ≥0)⁻¹ • a)), ?_⟩
    rw [derivative_monomial, smul_mul_assoc, ← nsmul_eq_mul']
    simp [← Nat.cast_smul_eq_nsmul ℚ≥0, smul_smul]

/-- In characteristic `p`, the monomial `X ^ (p - 1)` is not a derivative: the coefficient of
`X ^ (p - 1)` in the derivative of `q` is `p` times a coefficient of `q`. -/
theorem derivative_not_surjective_of_charP {R : Type*} [Semiring R] [Nontrivial R] (p : ℕ)
    [CharP R p] [NeZero p] : ¬Function.Surjective (derivative (R := R)) := fun h ↦ by
  obtain ⟨q, hq⟩ := h (X ^ (p - 1))
  have := congrArg (fun r : R[X] ↦ r.coeff (p - 1)) hq
  simp only [coeff_derivative, coeff_X_pow_self] at this
  rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)),
    CharP.cast_eq_zero, mul_zero] at this
  exact zero_ne_one this

/-- Every iterated formal derivative of a polynomial with nonnegative coefficients also has
nonnegative coefficients. -/
theorem coeff_iterate_derivative_nonneg {R : Type*} [Semiring R] [Preorder R]
    [AddLeftMono R] {p : R[X]} (hp : ∀ d, 0 ≤ p.coeff d) (k d : ℕ) :
    0 ≤ (derivative^[k] p).coeff d := by
  rw [coeff_iterate_derivative]
  exact nsmul_nonneg (hp (d + k)) _

/-- Evaluating any iterated formal derivative of a polynomial with nonnegative coefficients at a
nonnegative element yields a nonnegative value. -/
theorem eval_iterate_derivative_nonneg {R : Type*} [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {p : R[X]} (hp : ∀ d, 0 ≤ p.coeff d) (k : ℕ) {x : R} (hx : 0 ≤ x) :
    0 ≤ (derivative^[k] p).eval x :=
  eval_nonneg_of_coeff_nonneg (coeff_iterate_derivative_nonneg hp k) hx

/-- **The derivative of a power, without commutativity.**  Over any semiring, the derivative of
`f ^ n` is the sum over the `n` positions of the factor that is differentiated. Over a commutative
semiring this is `Polynomial.derivative_pow`. -/
theorem derivative_pow_eq_sum {R : Type*} [Semiring R] (f : R[X]) (n : ℕ) :
    derivative (f ^ n) = ∑ k ∈ Finset.range n, f ^ k * derivative f * f ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivative_mul, ih, Finset.sum_mul, Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [mul_assoc, ← pow_succ, show n - 1 - k + 1 = n - k by grind]

/-- **The Weyl relation** `d x = x d + 1` between the derivative and multiplication by `X`, as
linear endomorphisms of `R[X]`. -/
theorem derivative_mul_mulLeft_X {R : Type*} [CommSemiring R] :
    (derivative : Module.End R R[X]) * LinearMap.mulLeft R X =
      LinearMap.mulLeft R X * derivative + 1 := by
  refine LinearMap.ext fun p ↦ ?_
  simp [derivative_mul, add_comm]

/-- **The power rule for a shifted variable, without commutativity.** Over any semiring, the
derivative of `(X + c) ^ m` is `m • (X + c) ^ (m - 1)`: the derivative of `X + c` is `1`, so the
`m` summands of `Polynomial.derivative_pow_eq_sum` agree. Over a commutative semiring this is
`Polynomial.derivative_X_add_C_pow`. -/
theorem derivative_X_add_C_pow_eq_nsmul {R : Type*} [Semiring R] (c : R) (m : ℕ) :
    derivative ((X + C c) ^ m) = m • (X + C c) ^ (m - 1) := by
  have hs : ∀ k ∈ Finset.range m,
      (X + C c) ^ k * derivative (X + C c) * (X + C c) ^ (m - 1 - k) = (X + C c) ^ (m - 1) := by
    intro k hk
    have hk' : k + (m - 1 - k) = m - 1 := by have := Finset.mem_range.1 hk; omega
    rw [derivative_X_add_C, mul_one, ← pow_add, hk']
  rw [derivative_pow_eq_sum, Finset.sum_congr rfl hs, Finset.sum_const, Finset.card_range]

/-- **Differentiating a shifted-power expansion.** The derivative of a combination of the products
`(X + a) ^ (n + 1 - k) (X + b) ^ k`, `k ≤ n + 1`, is the combination of the products
`(X + a) ^ (n - k) (X + b) ^ k`, `k ≤ n`, in which the coefficient of the `k`-th product is
`(n - k + 1) f k + (k + 1) f (k + 1)`. The coefficients need not commute: each coefficient stays to
the left of its product, and the factor `X + a` to the left of `X + b`. -/
theorem derivative_sum_smul_X_add_C_pow_mul_X_add_C_pow {R : Type*} [Semiring R] (a b : R)
    (f : ℕ → R) (n : ℕ) :
    derivative (∑ k ∈ Finset.range (n + 2), f k • ((X + C a) ^ (n + 1 - k) * (X + C b) ^ k)) =
      ∑ k ∈ Finset.range (n + 1), ((((n - k : ℕ) : R) + 1) * f k + ((k : R) + 1) * f (k + 1)) •
        ((X + C a) ^ (n - k) * (X + C b) ^ k) := by
  -- The product rule for two shifted powers.
  have h (m k : ℕ) : derivative ((X + C a) ^ m * (X + C b) ^ k) =
      m • ((X + C a) ^ (m - 1) * (X + C b) ^ k) + k • ((X + C a) ^ m * (X + C b) ^ (k - 1)) := by
    rw [derivative_mul, derivative_X_add_C_pow_eq_nsmul, derivative_X_add_C_pow_eq_nsmul,
      smul_mul_assoc, mul_smul_comm]
  -- Natural numbers commute with the coefficients, so they can be moved in front of them.
  have hc (m : ℕ) (c : R) (p : R[X]) : ((m : R) * c) • p = c • m • p := by
    rw [mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
  simp only [derivative_sum, derivative_smul, h, smul_add, Finset.sum_add_distrib]
  -- The first sum loses its top term and the second its bottom term, both with coefficient `0`.
  rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k =>
    f k • k • ((X + C a) ^ (n + 1 - k) * (X + C b) ^ (k - 1)))]
  simp only [Nat.sub_self, zero_smul, smul_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  -- The exponent of `X + C a` in the `k`-th term of the first sum, as a successor.
  have hexp : n + 1 - k = n - k + 1 := by omega
  simp only [hexp, Nat.add_sub_add_right, Nat.add_sub_cancel, add_smul, ← Nat.cast_add_one, hc]

/-- Over an additively cancellative semiring in which multiplication by each nonzero natural number
is injective, such as `ℕ` or a `ℚ`-algebra, two polynomials with equal derivatives and equal
values at one point `x` agree.

Both hypotheses are needed: over `ℚ`, the polynomials `X - 1` and `0` agree at `1` but have
different derivatives, while `1` and `0` have the same derivative but different values. So are
the assumptions on `R`: over `ZMod 2`, the polynomials `X ^ 2` and `0` have the same derivative and
agree at `0`; over `ℝ≥0∞`, which is not cancellative, `1 + X` and `2 + X` have the same derivative
and the same value `∞` at `∞`. -/
theorem eq_of_derivative_eq_of_eval_eq {R : Type*} [Semiring R] [IsCancelAdd R] [HasUniqueDiv R]
    {p q : R[X]} (x : R) (hd : derivative p = derivative q) (he : p.eval x = q.eval x) :
    p = q := by
  -- Equal derivatives give equal coefficients in every positive degree.
  have hdiv : p.divX = q.divX := by
    ext n
    have h := congrArg (fun r : R[X] => r.coeff n) hd
    simp only [coeff_derivative, ← Nat.cast_succ, ← nsmul_eq_mul'] at h
    rw [coeff_divX, coeff_divX]
    exact HasUniqueDiv.nsmul_right_injective n.succ_ne_zero h
  -- Both polynomials are `q.divX * X` plus a constant; the common part cancels from the two values
  -- at `x`, so the constants agree.
  have hp : p = q.divX * X + C (p.coeff 0) := by rw [← hdiv, divX_mul_X_add]
  have hq : q = q.divX * X + C (q.coeff 0) := (divX_mul_X_add q).symm
  have hc : p.coeff 0 = q.coeff 0 := add_left_cancel (a := (q.divX * X).eval x) <| by
    simpa only [eval_add, eval_C] using
      (congrArg (eval x) hp).symm.trans (he.trans (congrArg (eval x) hq))
  rw [hp, hc, ← hq]

section

open scoped Nat

/-- The constant coefficient of the `k`-th derivative of `p`, its value at `0`, is `k !` times the
`k`-th coefficient of `p`. -/
theorem coeff_zero_iterate_derivative {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (derivative^[k] p).coeff 0 = k ! • p.coeff k := by
  rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self]

/-- The constant coefficient of the `k`-th derivative of `X ^ m` is `m !` when `k = m` and `0`
otherwise. -/
theorem coeff_zero_iterate_derivative_X_pow {R : Type*} [Semiring R] (m k : ℕ) :
    (derivative^[k] (X ^ m : R[X])).coeff 0 = if k = m then (m ! : R) else 0 := by
  rw [coeff_zero_iterate_derivative, coeff_X_pow]
  split_ifs with h <;> simp [h]

end

/-- Induction along derivatives: a property of polynomials holds for all of them if it holds for
the constant polynomials and passes from the derivative of a nonconstant polynomial to the
polynomial itself. -/
@[elab_as_elim]
theorem derivative_induction {R : Type*} [Semiring R] {P : R[X] → Prop}
    (const : ∀ f : R[X], f.natDegree = 0 → P f)
    (cons : ∀ f : R[X], f.natDegree ≠ 0 → P (derivative f) → P f) (f : R[X]) : P f := by
  induction h : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    rcases eq_or_ne f.natDegree 0 with h0 | h0
    · exact const f h0
    · exact cons f h0 (ih _ (h ▸ natDegree_derivative_lt h0) _ rfl)

/-- The leading coefficient of the derivative of a nonconstant polynomial over a strictly ordered
ring has the sign of the leading coefficient of the polynomial. -/
theorem sign_leadingCoeff_derivative {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {f : R[X]} (hf : f.natDegree ≠ 0) :
    SignType.sign (derivative f).leadingCoeff = SignType.sign f.leadingCoeff := by
  rw [leadingCoeff_derivative, sign_mul, sign_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hf)),
    mul_one]

/-- At negative infinity the derivative of a nonconstant polynomial has the opposite sign to the
polynomial: its leading coefficient keeps its sign while its degree drops by one. -/
theorem sign_leadingCoeff_mul_neg_one_pow_natDegree_derivative {R : Type*} [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] {f : R[X]} (hf : f.natDegree ≠ 0) :
    SignType.sign ((derivative f).leadingCoeff * (-1) ^ (derivative f).natDegree) =
      -SignType.sign (f.leadingCoeff * (-1) ^ f.natDegree) := by
  have hn : f.natDegree = (derivative f).natDegree + 1 := by
    rw [natDegree_derivative]
    omega
  rw [sign_mul, sign_mul, sign_leadingCoeff_derivative hf, hn, sign_pow, sign_pow]
  simp [pow_succ]

/-- Multiplying the derivative of a polynomial `p` by `X` multiplies its `k`-th coefficient by
`k`. -/
theorem coeff_X_mul_derivative {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (X * p.derivative).coeff k = (k : R) * p.coeff k := by
  cases k with
  | zero => simp
  | succ m =>
    simp only [coeff_X_mul, coeff_derivative, ← Nat.cast_add_one]
    exact (Nat.cast_comm _ _).symm

/-- The `k`-th coefficient of the second derivative of a polynomial `p` is `(k + 2) (k + 1)` times
the `(k + 2)`-th coefficient of `p`. -/
theorem coeff_derivative_derivative {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (derivative (derivative p)).coeff k = ((k : R) + 2) * (k + 1) * p.coeff (k + 2) := by
  have h : (k + 2).descFactorial 2 = (k + 2) * (k + 1) := by
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_one]
  have hc := coeff_iterate_derivative (k := 2) p k
  rw [h, nsmul_eq_mul] at hc
  simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hc

/-- Multiplication by `X ^ m` restores the original indices after `m` derivatives, scaling
coefficient `k` by the descending factorial of `k` of order `m`. -/
theorem coeff_X_pow_mul_iterate_derivative {R : Type*} [Semiring R] (p : R[X]) (m k : ℕ) :
    (X ^ m * derivative^[m] p).coeff k = (k.descFactorial m : R) * p.coeff k := by
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]

/-- Multiplying the second derivative of a polynomial `p` by `X ^ 2` multiplies its `k`-th
coefficient by `k (k - 1) = k.descFactorial 2`. -/
theorem coeff_X_sq_mul_derivative_derivative {R : Type*} [Semiring R] (p : R[X]) (k : ℕ) :
    (X ^ 2 * derivative (derivative p)).coeff k = (k.descFactorial 2 : R) * p.coeff k := by
  exact coeff_X_pow_mul_iterate_derivative p 2 k

/-- `X ((X - a) ^ (j + 1) X ^ k)' = (j + 1) (X - a) ^ j X ^ (k + 1) + k (X - a) ^ (j + 1) X ^ k`.
Multiplying by `X` absorbs the drop in the power of `X`, so no case `k = 0` arises. -/
theorem X_mul_derivative_X_sub_C_pow_succ_mul_X_pow {R : Type*} [CommRing R] (a : R) (j k : ℕ) :
    X * derivative ((X - C a) ^ (j + 1) * X ^ k) =
      C ((j : R) + 1) * (X - C a) ^ j * X ^ (k + 1) + C (k : R) * (X - C a) ^ (j + 1) * X ^ k := by
  rcases k with _ | k
  · simp [derivative_pow]
    ring
  · simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, map_add, map_one,
      map_natCast]
    ring

/-- If `x` is a root of `f = X ^ e + r θ`, then `x f'(x) = r (x θ'(x) - e θ(x))`. -/
theorem mul_aeval_derivative_X_pow_add_C_mul {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {e : ℕ} {r : R} (θ : R[X]) {x : A} (hx : aeval x (X ^ e + C r * θ) = 0) :
    x * aeval x (derivative (X ^ e + C r * θ)) =
      algebraMap R A r * (x * aeval x (derivative θ) - e * aeval x θ) := by
  have h : x ^ e = -(algebraMap R A r * aeval x θ) := by
    simpa [eq_neg_iff_add_eq_zero] using hx
  have h' : x * (e * x ^ (e - 1)) = e * x ^ e := by
    rw [← mul_assoc, ← Nat.cast_comm, mul_assoc]
    cases e <;> simp [pow_succ']
  simp only [derivative_X_pow, derivative_C_mul, map_add, map_mul, map_natCast, aeval_X, aeval_C,
    map_pow, mul_add, h', h, mul_sub, mul_neg]
  rw [Algebra.left_comm, Algebra.left_comm x]
  abel

/-- The derivative of `p = c X ^ m (1 - X) ^ n` satisfies `X (1 - X) p' = (m - (m + n) X) p`,
over any ring, commutative or not. Multiplying by `X (1 - X)` avoids the exponents `m - 1` and
`n - 1`. -/
theorem X_mul_one_sub_X_mul_derivative_C_mul_X_pow_mul_one_sub_X_pow {R : Type*} [Ring R]
    (c : R) (m n : ℕ) :
    X * (1 - X) * derivative (C c * X ^ m * (1 - X) ^ n) =
      (C (m : R) - C ((m : R) + n) * X) * (C c * X ^ m * (1 - X) ^ n) := by
  -- The case `c = 1` comes from `ℤ[X]`, and `C c` commutes with `X` and with natural numbers.
  have key : X * (1 - X) * derivative ((X : ℤ[X]) ^ m * (1 - X) ^ n) =
      ((m : ℤ[X]) - ((m : ℤ[X]) + (n : ℤ[X])) * X) * (X ^ m * (1 - X) ^ n) := by
    rcases m with _ | m <;> rcases n with _ | n <;>
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_one, derivative_X,
        Nat.add_sub_cancel, map_natCast] <;> push_cast <;> ring
  replace key := congrArg (Polynomial.map (Int.castRingHom R)) key
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_natCast, ← derivative_map, map_X, Polynomial.map_one] at key
  have h₁ : Commute (X * (1 - X)) (C c) :=
    (commute_X _).mul_left ((Commute.one_left _).sub_left (commute_X _))
  have h₂ : Commute ((m : R[X]) - ((m : R[X]) + (n : R[X])) * X) (C c) :=
    (Nat.cast_commute _ _).sub_left
      (((Nat.cast_commute _ _).add_left (Nat.cast_commute _ _)).mul_left (commute_X _))
  simp only [mul_assoc (C c), derivative_C_mul, map_add, map_natCast]
  rw [h₁.left_comm, key, h₂.left_comm]

/-- Applying the Euler operator `p ↦ X * p'` to `p` `l` times multiplies the `k`-th coefficient of
`p` by `k ^ l`. -/
theorem coeff_iterate_X_mul_derivative {R : Type*} [Semiring R] (p : R[X]) (l k : ℕ) :
    ((fun q : R[X] ↦ X * derivative q)^[l] p).coeff k = p.coeff k * (k : R) ^ l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', coeff_X_mul_derivative, ih, Nat.cast_comm, mul_assoc,
      ← pow_succ]

/-- The value at `r` of the `l`-th iterate of the Euler operator `p ↦ X * p'` is
`∑ aₖ k ^ l r ^ k`, for `p = ∑ aₖ X ^ k`. -/
theorem eval_iterate_X_mul_derivative {R : Type*} [Semiring R] (p : R[X]) (r : R) (l : ℕ) :
    ((fun q : R[X] ↦ X * derivative q)^[l] p).eval r =
      p.sum fun n a ↦ a * (n : R) ^ l * r ^ n := by
  rw [eval_eq_sum, sum_def, sum_def]
  simp only [coeff_iterate_X_mul_derivative]
  refine Finset.sum_subset (fun n hn ↦ ?_) fun n _ hn ↦ ?_
  · rw [mem_support_iff, coeff_iterate_X_mul_derivative] at hn
    exact mem_support_iff.2 (left_ne_zero_of_mul hn)
  · rw [notMem_support_iff, coeff_iterate_X_mul_derivative] at hn
    rw [hn, zero_mul]

/-- The `l`-th iterate of the Euler operator lowers a power of `X - C r` by at most `l`, and the
value at `r` of the remaining factor is explicit. -/
private theorem exists_iterate_X_mul_derivative_X_sub_C_pow_mul {R : Type*} [CommRing R] (r : R)
    (l k : ℕ) (q : R[X]) :
    ∃ g : R[X], (fun q : R[X] ↦ X * derivative q)^[l] ((X - C r) ^ (k + l) * q) =
      (X - C r) ^ k * g ∧ g.eval r = ((k + l).descFactorial l : R) * r ^ l * q.eval r := by
  induction l generalizing q with
  | zero => exact ⟨q, by simp⟩
  | succ l ih =>
    obtain ⟨g, hg, hr⟩ := ih (X * (((k + l + 1 : ℕ) : R[X]) * q + (X - C r) * derivative q))
    refine ⟨g, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, ← hg]
      congr 1
      simp only [derivative_mul, derivative_X_sub_C_pow, ← add_assoc, Nat.add_sub_cancel,
        map_natCast]
      ring
    · rw [hr, ← add_assoc, Nat.succ_descFactorial_succ]
      simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C, eval_natCast, sub_self, zero_mul,
        add_zero, Nat.cast_mul]
      ring

/-- If `(X - C r) ^ n` divides `p = ∑ aₖ X ^ k`, then `∑ aₖ k ^ l r ^ k = 0` for every `l < n`. -/
theorem sum_mul_pow_mul_pow_eq_zero_of_X_sub_C_pow_dvd {R : Type*} [CommRing R] {p : R[X]} {r : R}
    {n l : ℕ} (hp : (X - C r) ^ n ∣ p) (hl : l < n) :
    (p.sum fun k a ↦ a * (k : R) ^ l * r ^ k) = 0 := by
  obtain ⟨q, rfl⟩ := hp
  obtain ⟨g, hg, -⟩ := exists_iterate_X_mul_derivative_X_sub_C_pow_mul r l (n - l) q
  rw [Nat.sub_add_cancel hl.le] at hg
  rw [← eval_iterate_X_mul_derivative, hg]
  simp [Nat.sub_ne_zero_of_lt hl]

/-- If `r` and the factorials `i !`, `i < n`, are left regular in a commutative ring, then
`(X - C r) ^ n` divides `p = ∑ aₖ X ^ k` if and only if `∑ aₖ k ^ l r ^ k = 0` for every `l < n`.
Both conditions are needed: over `ℚ` with `r = 0` and `n = 2`, take `p = X`; over `ZMod 2` with
`r = 1` and `n = 3`, take `p = (X - 1) ^ 2`. -/
theorem X_sub_C_pow_dvd_iff_forall_sum_mul_pow_mul_pow_eq_zero {R : Type*} [CommRing R] {p : R[X]}
    {r : R} {n : ℕ} (hr : IsLeftRegular r) (hreg : ∀ i < n, IsLeftRegular (i.factorial : R)) :
    (X - C r) ^ n ∣ p ↔ ∀ l < n, (p.sum fun k a ↦ a * (k : R) ^ l * r ^ k) = 0 := by
  refine ⟨fun hp l hl ↦ sum_mul_pow_mul_pow_eq_zero_of_X_sub_C_pow_dvd hp hl, fun h ↦ ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, rfl⟩ := ih (fun i hi ↦ hreg i (by omega)) fun l hl ↦ h l (by omega)
    obtain ⟨g, hg, hgr⟩ := exists_iterate_X_mul_derivative_X_sub_C_pow_mul r n 0 q
    have h0 := h n n.lt_succ_self
    rw [← eval_iterate_X_mul_derivative] at h0
    rw [zero_add] at hg hgr
    rw [hg, pow_zero, one_mul, hgr, Nat.descFactorial_self, mul_assoc,
      (hreg n n.lt_succ_self).mul_left_eq_zero_iff, (hr.pow n).mul_left_eq_zero_iff] at h0
    rw [pow_succ]
    exact mul_dvd_mul_left _ (dvd_iff_isRoot.2 h0)

end Polynomial
