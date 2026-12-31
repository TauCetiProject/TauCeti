/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
import TauCeti.Algebra.CharP.Lemmas

/-!
# Twisted evaluation of skew polynomials

Let `R` be a commutative ring and `p` a prime with `p = 0` in `R`. The ring `R{F}` of twisted
polynomials is Mathlib's `SkewPolynomial R` for an action of `Multiplicative ℕ` on `R` whose
generator acts by `a ↦ a ^ p`, so that `F * a = a ^ p * F`. Its element `f = ∑ aᵢ Fⁱ` acts on
every commutative `R`-algebra `A` by the *twisted evaluation*
`x ↦ ∑ aᵢ x ^ p ^ i`, and at the variable of `R[X]` it gives the one-variable `p`-polynomial
`∑ aᵢ X ^ p ^ i`.

This file develops this evaluation. When `p = 0` in `A` the map `x ↦ f(x)` is additive, and the
product of `R{F}` is composition: `(f * g)(x) = f(g(x))`. The evaluation at the variable is
injective, and its image is the `R`-span of the powers `X ^ p ^ i`, which in turn are exactly the
additive polynomials `f(X + Y) = f(X) + f(Y)`. This identifies `R{F}` with the additive polynomials
in one variable, under addition and composition.

## Main definitions

* `SkewPolynomial.twistedEval p f x`: the value `∑ aᵢ x ^ p ^ i` of `f = ∑ aᵢ Fⁱ` at `x`.

## Main statements

* `SkewPolynomial.twistedEval_add_right`: in an algebra in which `p = 0`,
  `f(x + y) = f(x) + f(y)`.
* `SkewPolynomial.twistedEval_mul`: the product of `R{F}` is composition,
  `(f * g)(x) = f(g(x))`.
* `SkewPolynomial.twistedEval_add_right_of_add_pow`, `SkewPolynomial.twistedEval_mul_of_add_pow`:
  the same two statements for any exponent `q` whose power map is additive on the algebra.
* `SkewPolynomial.twistedEval_X_right_injective`: the evaluation at the variable of `R[X]` is
  injective.
* `SkewPolynomial.natDegree_twistedEval_X_right`: for `p > 1`, the polynomial `∑ aᵢ X ^ p ^ i` of a
  nonzero skew polynomial of degree `n` has degree `p ^ n`.
* `SkewPolynomial.derivative_twistedEval_X_right`,
  `SkewPolynomial.separable_twistedEval_X_right_iff`: when `p = 0` in `R`, the polynomial
  `∑ aᵢ X ^ p ^ i` has derivative `a₀`, and it is separable exactly when `a₀` is a unit.
* `SkewPolynomial.range_twistedEval`: the values at a point `x` of an `R`-algebra are the span of
  the powers `x ^ p ^ i`. At the variable this is the span of the powers `X ^ p ^ i`.
* `SkewPolynomial.twistedEval_mul_X_right`: the evaluation at the variable sends products to
  composition of polynomials.
* `Polynomial.aeval_C_X_add_Y_eq_iff_exists_twistedEval_X_right_eq`: when `p = 0` in `R`, the
  additive polynomials in one variable are the twisted evaluations at the variable.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46 (2015), Exercise U.2.
* J. S. Milne, *Algebraic Groups*, course notes iAG, version 2.00 (2015), Example 15.40.
* P. Russell, *Forms of the affine line and its additive group*, Pacific J. Math. 32 (1970),
  §2.
-/

public section

noncomputable section

open Multiplicative
open scoped Polynomial

namespace SkewPolynomial

section Semiring

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [CommSemiring B]
  [Algebra R B] (p : ℕ) {f g : SkewPolynomial R} {x : A}

/-- The **twisted evaluation** of the skew polynomial `f = ∑ aᵢ Fⁱ` at an element `x` of a
commutative `R`-algebra: the value `∑ aᵢ x ^ p ^ i`. When `F` acts on `R` by `a ↦ a ^ p` and
`p = 0` in the algebra, the product of skew polynomials acts as the composition
(`SkewPolynomial.twistedEval_mul`). -/
def twistedEval (f : SkewPolynomial R) (x : A) : A :=
  SkewMonoidAlgebra.liftNC (algebraMap R A : R →+ A) (fun n ↦ x ^ p ^ toAdd n) f

@[simp]
theorem twistedEval_monomial (n : ℕ) (a : R) :
    twistedEval p (monomial n a) x = algebraMap R A a * x ^ p ^ n := by
  rw [twistedEval, monomial_def, SkewMonoidAlgebra.liftNC_single, toAdd_ofAdd,
    AddMonoidHom.coe_ofClass]

@[simp]
theorem twistedEval_finsetSum {ι : Type*} (s : Finset ι) (f : ι → SkewPolynomial R) :
    twistedEval p (∑ i ∈ s, f i) x = ∑ i ∈ s, twistedEval p (f i) x :=
  map_sum _ _ _

theorem twistedEval_eq_sum :
    twistedEval p f x = f.sum fun n a ↦ algebraMap R A a * x ^ p ^ n := by
  conv_lhs => rw [← sum_monomial f, sum_def, twistedEval_finsetSum]
  simp only [twistedEval_monomial, sum_def]

theorem twistedEval_def :
    twistedEval p f x = ∑ n ∈ f.support, algebraMap R A (f.coeff n) * x ^ p ^ n := by
  rw [twistedEval_eq_sum, sum_def]

@[simp]
theorem twistedEval_zero : twistedEval p (0 : SkewPolynomial R) x = 0 :=
  map_zero _

@[simp]
theorem twistedEval_add : twistedEval p (f + g) x = twistedEval p f x + twistedEval p g x :=
  map_add _ _ _

@[simp]
theorem twistedEval_smul (c : R) : twistedEval p (c • f) x = c • twistedEval p f x := by
  rw [twistedEval_eq_sum, twistedEval_eq_sum, sum_smul_index' _ _ _ (by simp),
    SkewPolynomial.smul_sum]
  simp [Algebra.smul_def, mul_assoc]

@[simp]
theorem twistedEval_C (a : R) : twistedEval p (C a) x = algebraMap R A a * x := by
  rw [← monomial_zero_left, twistedEval_monomial, pow_zero, pow_one]

@[simp]
theorem twistedEval_one : twistedEval p (1 : SkewPolynomial R) x = x := by
  rw [← C_1, twistedEval_C, map_one, one_mul]

@[simp]
theorem twistedEval_X : twistedEval p (X : SkewPolynomial R) x = x ^ p := by
  rw [← monomial_one_one_eq_X, twistedEval_monomial, map_one, one_mul, pow_one]

/-- The value of a twisted polynomial at `0` is `0`. -/
@[simp]
theorem twistedEval_zero_right [NeZero p] : twistedEval p f (0 : A) = 0 := by
  simp [twistedEval_def, zero_pow (pow_ne_zero _ (NeZero.ne p))]

/-- Twisted evaluation commutes with algebra maps. -/
theorem twistedEval_algHom_apply (φ : A →ₐ[R] B) :
    twistedEval p f (φ x) = φ (twistedEval p f x) := by
  simp [twistedEval_def]

/-- The polynomial `∑ aᵢ X ^ p ^ i` obtained by evaluating `f = ∑ aᵢ Fⁱ` at the variable of
`R[X]` takes the value `∑ aᵢ x ^ p ^ i` at `x`. -/
@[simp]
theorem aeval_twistedEval_X_right (x : A) :
    Polynomial.aeval x (twistedEval p f (Polynomial.X : R[X])) = twistedEval p f x := by
  rw [← twistedEval_algHom_apply, Polynomial.aeval_X]

theorem twistedEval_X_right_eq_sum :
    twistedEval p f (Polynomial.X : R[X]) =
      ∑ n ∈ f.support, Polynomial.monomial (p ^ n) (f.coeff n) := by
  simp [twistedEval_def, Polynomial.C_mul_X_pow_eq_monomial]

/-- The coefficient of `X ^ m` in `∑ aᵢ X ^ p ^ i` vanishes when `m` is not a power of `p`. -/
theorem coeff_twistedEval_X_right_eq_zero {m : ℕ} (hm : ∀ n, p ^ n ≠ m) :
    (twistedEval p f (Polynomial.X : R[X])).coeff m = 0 := by
  rw [twistedEval_X_right_eq_sum, Polynomial.finsetSum_coeff]
  exact Finset.sum_eq_zero fun n _ ↦ by
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    exact fun h ↦ absurd h.symm (hm n)

/-- The coefficient of `X ^ p ^ n` in `∑ aᵢ X ^ p ^ i` is `aₙ`. -/
theorem coeff_twistedEval_X_right_pow (hp : 1 < p) (n : ℕ) :
    (twistedEval p f (Polynomial.X : R[X])).coeff (p ^ n) = f.coeff n := by
  rw [twistedEval_X_right_eq_sum, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply, (Nat.pow_right_injective hp).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

/-- **Twisted evaluation at the variable is injective.** For `p > 1`, the skew polynomial
`∑ aᵢ Fⁱ` is determined by the polynomial `∑ aᵢ X ^ p ^ i`. -/
theorem twistedEval_X_right_injective (hp : 1 < p) :
    Function.Injective fun f : SkewPolynomial R ↦ twistedEval p f (Polynomial.X : R[X]) := by
  intro f g h
  rw [SkewPolynomial.ext_iff]
  intro n
  rw [← coeff_twistedEval_X_right_pow p hp, ← coeff_twistedEval_X_right_pow p hp]
  exact congrArg (fun q : R[X] ↦ q.coeff (p ^ n)) h

/-- For `p > 1`, the polynomial `∑ aᵢ X ^ p ^ i` of a nonzero skew polynomial `f` of degree `n` has
degree `p ^ n`. -/
theorem natDegree_twistedEval_X_right (hp : 1 < p) (hf : f ≠ 0) :
    (twistedEval p f (Polynomial.X : R[X])).natDegree = p ^ f.support.sup id := by
  have hs : f.support.Nonempty := Finset.ne_empty_iff_nonempty.1 (support_eq_empty.not.2 hf)
  obtain ⟨n, hn, hsup⟩ := Finset.exists_mem_eq_sup f.support hs id
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [twistedEval_X_right_eq_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_monomial_le _).trans
        (Nat.pow_le_pow_right hp.le (Finset.le_sup (f := id) hi))
  · rw [coeff_twistedEval_X_right_pow p hp, hsup]
    exact mem_support_iff.1 hn

/-- If `p = 0` in `R`, the derivative of `∑ aᵢ X ^ p ^ i` is the constant `a₀`. -/
theorem derivative_twistedEval_X_right (hp : (p : R) = 0) (f : SkewPolynomial R) :
    Polynomial.derivative (twistedEval p f (Polynomial.X : R[X])) = Polynomial.C (f.coeff 0) := by
  induction f using SkewPolynomial.induction with
  | h0 => simp
  | ha n a f _ _ ih =>
    rw [twistedEval_add, Polynomial.derivative_add, ih, twistedEval_monomial, coeff_add,
      Polynomial.C_add, Polynomial.algebraMap_eq, Polynomial.derivative_C_mul_X_pow,
      coeff_monomial]
    rcases n with _ | n <;> simp [hp]

/-- If `p = 0` in `R` and `p` is not the integer `0`, the polynomial `∑ aᵢ X ^ p ^ i` is separable
exactly when `a₀` is a unit. -/
theorem separable_twistedEval_X_right_iff [NeZero p] (hp : (p : R) = 0) :
    (twistedEval p f (Polynomial.X : R[X])).Separable ↔ IsUnit (f.coeff 0) := by
  rw [Polynomial.separable_def, derivative_twistedEval_X_right p hp]
  refine ⟨fun ⟨a, b, h⟩ ↦ ?_, fun h ↦ ?_⟩
  swap
  · obtain ⟨b, hb⟩ := (h.map Polynomial.C).exists_left_inv
    exact ⟨0, b, by rw [zero_mul, zero_add, hb]⟩
  -- The polynomial vanishes at `0`, so evaluating the Bézout identity there inverts `a₀`.
  have h0 := congrArg (Polynomial.aeval (0 : R)) h
  rw [map_add, map_mul, map_mul, aeval_twistedEval_X_right, twistedEval_zero_right, mul_zero,
    zero_add, Polynomial.aeval_C, map_one] at h0
  exact .of_mul_eq_one_right _ h0

/-- **The image of twisted evaluation at a point.** The values `∑ aᵢ x ^ p ^ i` of the skew
polynomials at a point `x` are exactly the `R`-linear combinations of the powers `x ^ p ^ i`. In
particular, at the variable of `R[X]` they are the combinations of the powers `X ^ p ^ i`. -/
theorem range_twistedEval (x : A) :
    Set.range (fun f : SkewPolynomial R ↦ twistedEval p f x) =
      Submodule.span R (Set.range fun i ↦ x ^ p ^ i) := by
  ext q
  constructor
  · rintro ⟨f, rfl⟩
    simp only [twistedEval_def]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · intro hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨i, rfl⟩ := hq
      exact ⟨monomial i 1, by simp⟩
    | zero => exact ⟨0, twistedEval_zero p⟩
    | add q₁ q₂ _ _ h₁ h₂ =>
      obtain ⟨f₁, rfl⟩ := h₁
      obtain ⟨f₂, rfl⟩ := h₂
      exact ⟨f₁ + f₂, twistedEval_add p⟩
    | smul c q _ h =>
      obtain ⟨f, rfl⟩ := h
      exact ⟨c • f, twistedEval_smul p c⟩

section Action

variable [MulSemiringAction (Multiplicative ℕ) R]

@[simp]
theorem twistedEval_X_pow (n : ℕ) : twistedEval p (X ^ n : SkewPolynomial R) x = x ^ p ^ n := by
  rw [← monomial_one_right_eq_X_pow, twistedEval_monomial, map_one, one_mul]

/-- If the generator of `Multiplicative ℕ` acts on `R` by `a ↦ a ^ p`, the `n`-th iterate of the
twist `φ` is `a ↦ a ^ p ^ n`. -/
theorem φ_iterate_apply_eq_pow (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (n : ℕ) (b : R) : φ^[n] b = b ^ p ^ n := by
  have hφ : ⇑(φ : R →+* R) = (· ^ p) :=
    funext fun a ↦ (MulSemiringAction.toRingHom_apply _ _ _ _).trans (hF a)
  rw [hφ]
  exact congrFun (pow_iterate p n) b

end Action

section PowAdd

variable (q : ℕ)

/-- **Twisted evaluation is additive in the point**, for any exponent `q` such that the map
`x ↦ x ^ q` is additive on `A`: `f(x + y) = f(x) + f(y)`. -/
theorem twistedEval_add_right_of_add_pow (hq : ∀ x y : A, (x + y) ^ q = x ^ q + y ^ q)
    (f : SkewPolynomial R) (x y : A) :
    twistedEval q f (x + y) = twistedEval q f x + twistedEval q f y := by
  have hadd (n : ℕ) : (x + y) ^ q ^ n = x ^ q ^ n + y ^ q ^ n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ, pow_mul, ih, hq]
  simp [twistedEval_def, hadd, mul_add, Finset.sum_add_distrib]

/-- **The product of twisted polynomials is composition.** If the generator acts on `R` by
`a ↦ a ^ q`, so that `X * a = a ^ q * X`, and the map `x ↦ x ^ q` is additive on `A`, then
`(f * g)(x) = f(g(x))`. -/
theorem twistedEval_mul_of_add_pow [MulSemiringAction (Multiplicative ℕ) R]
    (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ q)
    (hq : ∀ x y : A, (x + y) ^ q = x ^ q + y ^ q) (f g : SkewPolynomial R) (x : A) :
    twistedEval q (f * g) x = twistedEval q f (twistedEval q g x) := by
  -- For `q = 0`, the action gives `0 = 0 ^ 0 = 1` in `R`, so `A` is trivial.
  rcases eq_or_ne q 0 with rfl | hq0
  · have h01 : (0 : R) = 1 := by simpa using hF 0
    have : Subsingleton A :=
      subsingleton_of_zero_eq_one (by simpa using congrArg (algebraMap R A) h01)
    exact Subsingleton.elim _ _
  have : NeZero q := ⟨hq0⟩
  -- The case of two monomials, `a b ^ q ^ n x ^ q ^ (n + m) = a (b x ^ q ^ m) ^ q ^ n`.
  have hmm (n m : ℕ) (a b : R) : twistedEval q (monomial n a * monomial m b) x =
      twistedEval q (monomial n a) (twistedEval q (monomial m b) x) := by
    simp only [monomial_mul_monomial, φ_iterate_apply_eq_pow q hF, twistedEval_monomial, map_mul,
      map_pow, mul_pow, ← pow_mul, pow_add]
    ring
  -- The monomial case `f = a Xⁿ`, by induction on `g`.
  have hmon (n : ℕ) (a : R) (g : SkewPolynomial R) :
      twistedEval q (monomial n a * g) x = twistedEval q (monomial n a) (twistedEval q g x) := by
    induction g using SkewPolynomial.induction with
    | h0 => simp
    | ha m b g _ _ ihg =>
      rw [mul_add, twistedEval_add, ihg, hmm, twistedEval_add,
        twistedEval_add_right_of_add_pow q hq]
  induction f using SkewPolynomial.induction with
  | h0 => simp
  | ha n a f _ _ ihf => rw [add_mul, twistedEval_add, twistedEval_add, ihf, hmon]

end PowAdd

variable [Fact p.Prime]

/-- **Twisted evaluation is additive in the point.** If `p` is a prime with `p = 0` in `A`, then
`f(x + y) = f(x) + f(y)`. -/
theorem twistedEval_add_right (hpA : (p : A) = 0) (f : SkewPolynomial R) (x y : A) :
    twistedEval p f (x + y) = twistedEval p f x + twistedEval p f y :=
  twistedEval_add_right_of_add_pow p (fun _ _ ↦
    TauCeti.add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero Fact.out (by rw [hpA, zero_mul])) f x y

/-- Twisted evaluation is additive on finite sums of points, if `p` is a prime with `p = 0` in
`A`. -/
theorem twistedEval_finsetSum_right (hpA : (p : A) = 0) (f : SkewPolynomial R) {ι : Type*}
    (s : Finset ι) (x : ι → A) :
    twistedEval p f (∑ i ∈ s, x i) = ∑ i ∈ s, twistedEval p f (x i) :=
  map_sum (⟨⟨twistedEval p f, twistedEval_zero_right p⟩, twistedEval_add_right p hpA f⟩ : A →+ A)
    x s

variable [MulSemiringAction (Multiplicative ℕ) R]

/-- **The product of twisted polynomials is composition.** If `F` acts on `R` by `a ↦ a ^ p`, so
that `F * a = a ^ p * F`, and `p = 0` in `A`, then `(f * g)(x) = f(g(x))`. -/
theorem twistedEval_mul (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hpA : (p : A) = 0) (f g : SkewPolynomial R) (x : A) :
    twistedEval p (f * g) x = twistedEval p f (twistedEval p g x) :=
  twistedEval_mul_of_add_pow p hF (fun _ _ ↦
    TauCeti.add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero Fact.out (by rw [hpA, zero_mul])) f g x

/-- **Twisted evaluation at the variable sends products to composition.** If `F` acts on `R` by
`a ↦ a ^ p` and `p = 0` in `R`, the polynomial of `f * g` is the composite of those of `f` and
`g`. -/
theorem twistedEval_mul_X_right (hF : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ p)
    (hpR : (p : R) = 0) (f g : SkewPolynomial R) :
    twistedEval p (f * g) (Polynomial.X : R[X]) =
      (twistedEval p f Polynomial.X).comp (twistedEval p g Polynomial.X) := by
  rw [twistedEval_mul p hF (by rw [← map_natCast Polynomial.C, hpR, map_zero]),
    Polynomial.comp_eq_aeval, aeval_twistedEval_X_right]

end Semiring

section Ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : ℕ) {f g : SkewPolynomial R}
  {x : A}

@[simp]
theorem twistedEval_neg : twistedEval p (-f) x = -twistedEval p f x :=
  map_neg _ _

@[simp]
theorem twistedEval_sub : twistedEval p (f - g) x = twistedEval p f x - twistedEval p g x :=
  map_sub _ _ _

end Ring

end SkewPolynomial

namespace Polynomial

open Bivariate

variable {R : Type*} [CommRing R]

/-- **The additive polynomials are the twisted evaluations.** If `p` is a prime with `p = 0` in
`R`, a polynomial satisfies `f(X + Y) = f(X) + f(Y)` exactly when it is `∑ aᵢ X ^ p ^ i` for a
skew polynomial `∑ aᵢ Fⁱ`, which is then unique
(`SkewPolynomial.twistedEval_X_right_injective`). -/
theorem aeval_C_X_add_Y_eq_iff_exists_twistedEval_X_right_eq (p : ℕ) [Fact p.Prime]
    (hR : (p : R) = 0) {f : R[X]} :
    aeval (C X + Y : R[X][Y]) f = C f + f.map C ↔
      ∃ g : SkewPolynomial R, g.twistedEval p X = f := by
  rw [aeval_C_X_add_Y_eq_iff_mem_span p hR, ← SetLike.mem_coe,
    ← SkewPolynomial.range_twistedEval, Set.mem_range]

end Polynomial
