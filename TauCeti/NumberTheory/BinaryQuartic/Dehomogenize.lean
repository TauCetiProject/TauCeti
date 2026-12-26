/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Algebra.Polynomial.Homogenize.Substitution
public import TauCeti.NumberTheory.BinaryQuartic.Action
public import TauCeti.RingTheory.Polynomial.Resultant.FormDiscriminant
public import TauCeti.RingTheory.Polynomial.RootEnumeration
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# The discriminant of a binary quartic as a polynomial discriminant

The binary quartic `f = a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴` dehomogenizes to the polynomial
`f(X, 1) = a X⁴ + b X³ + c X² + d X + e` (`TauCeti.BinaryQuartic.dehomogenize`), the substitution
`(x, y) ↦ (X, 1)` in `TauCeti.BinaryQuartic.toMvPolynomial`
(`TauCeti.BinaryQuartic.aeval_toMvPolynomial`). Its homogenization in degree four is the form
again (`TauCeti.BinaryQuartic.homogenize_dehomogenize`), and it carries the substitution action
`TauCeti.BinaryQuartic.subst` to `Polynomial.homogSubst`
(`TauCeti.BinaryQuartic.dehomogenize_subst`).

The sixteen-term discriminant `Δ(f)` of `TauCeti.BinaryQuartic.disc` is the binary-form
discriminant `Polynomial.formDiscr 4` of `f(X, 1)`
(`TauCeti.BinaryQuartic.disc_eq_formDiscr_dehomogenize`). Through it this file compares `Δ(f)`
with Mathlib's discriminant `Polynomial.discr` of `f(X, 1)`:

* when `a ≠ 0`, so that `f(X, 1)` has degree four, `Δ(f) = disc(f(X, 1))`;
* when `a = 0`, `Δ(f) = b² disc(f(X, 1))`, the fixed-degree discriminant of the binary cubic
  `b X³ + c X² + d X + e` multiplied by `b²`; this is `Δ` of a form vanishing at `[1 : 0]`.

Over a field these combine to the criterion that `Δ(f) ≠ 0` exactly when `f(X, 1)` is separable
of degree at least three; geometrically, `f` has four distinct roots in `ℙ¹` over an algebraic
closure (`TauCeti.BinaryQuartic.disc_ne_zero_iff`). The first identity also gives
`Δ(f) = a⁶ ∏_{i < j} (αᵢ - αⱼ)²` over a domain containing the roots `αᵢ` of `f(X, 1)`
(`TauCeti.BinaryQuartic.algebraMap_disc_eq_pow_mul_prod_roots_sub_sq`). The criterion is the
input for counting nonsingular binary quartics over finite fields through squarefree
polynomials.

## References

* M. Bhargava, A. Shankar, *Binary quartic forms having bounded invariants, and the
  boundedness of the average rank of elliptic curves*, Ann. of Math. 181 (2015), §2, (4)
  and §3.4.
-/

public section

open Polynomial
open scoped Matrix

namespace TauCeti.BinaryQuartic

section Semiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The dehomogenization `f(X, 1) = a X⁴ + b X³ + c X² + d X + e` of the binary quartic
`a x⁴ + b x³ y + c x² y² + d x y³ + e y⁴`. -/
noncomputable def dehomogenize (f : BinaryQuartic R) : R[X] :=
  C (f 0) * X ^ 4 + C (f 1) * X ^ 3 + C (f 2) * X ^ 2 + C (f 3) * X + C (f 4)

/-- The defining formula `f(X, 1) = a X⁴ + b X³ + c X² + d X + e`. -/
theorem dehomogenize_def (f : BinaryQuartic R) :
    f.dehomogenize = C (f 0) * X ^ 4 + C (f 1) * X ^ 3 + C (f 2) * X ^ 2 + C (f 3) * X + C (f 4) :=
  (rfl)

/-- The dehomogenization is Mathlib's `Polynomial.ofFn` of the coefficients of the form in
reverse order. -/
theorem dehomogenize_eq_ofFn [DecidableEq R] (f : BinaryQuartic R) :
    f.dehomogenize = ofFn 5 (f ∘ Fin.rev) := by
  simp [ofFn_eq_sum_monomial, Fin.sum_univ_five, dehomogenize_def, ← C_mul_X_pow_eq_monomial]
  ring

/-- The dehomogenization is the substitution `(x, y) ↦ (X, 1)` in the homogeneous polynomial
represented by the form. -/
theorem aeval_toMvPolynomial (f : BinaryQuartic R) :
    MvPolynomial.aeval ![X, 1] f.toMvPolynomial = f.dehomogenize := by
  simp [toMvPolynomial_def, eval_def, dehomogenize_def]

/-- Homogenizing `f(X, 1)` in degree four recovers the homogeneous polynomial of the form. -/
theorem homogenize_dehomogenize (f : BinaryQuartic R) :
    f.dehomogenize.homogenize 4 = f.toMvPolynomial :=
  homogenize_eq_of_isHomogeneous f.toMvPolynomial_isHomogeneous f.aeval_toMvPolynomial

/-- Dehomogenization turns the substitution `subst M f`, which substitutes the columns of `M`,
into the homogeneous substitution `Polynomial.homogSubst` of degree four by the transpose,
which substitutes rows. -/
theorem dehomogenize_subst (M : Matrix (Fin 2) (Fin 2) R) (f : BinaryQuartic R) :
    (subst M f).dehomogenize = f.dehomogenize.homogSubst 4 Mᵀ := by
  simp only [homogSubst_eq_aeval_linearSubstRep, MvPolynomial.coe_linearSubstRep_apply,
    MulOpposite.unop_op]
  rw [homogenize_dehomogenize, ← aeval_toMvPolynomial, toMvPolynomial_subst,
    polynomialAction_eq_linearSubst_transpose]

/-- The coefficient of `X⁴` in `f(X, 1)` is the leading coefficient `a` of the form. -/
@[simp] theorem coeff_dehomogenize_four (f : BinaryQuartic R) : f.dehomogenize.coeff 4 = f 0 := by
  simp [dehomogenize_def]

/-- The coefficient of `X³` in `f(X, 1)` is `b`. -/
@[simp] theorem coeff_dehomogenize_three (f : BinaryQuartic R) :
    f.dehomogenize.coeff 3 = f 1 := by
  simp [dehomogenize_def]

/-- The coefficient of `X²` in `f(X, 1)` is `c`. -/
@[simp] theorem coeff_dehomogenize_two (f : BinaryQuartic R) : f.dehomogenize.coeff 2 = f 2 := by
  simp [dehomogenize_def]

/-- The coefficient of `X` in `f(X, 1)` is `d`. -/
@[simp] theorem coeff_dehomogenize_one (f : BinaryQuartic R) : f.dehomogenize.coeff 1 = f 3 := by
  simp [dehomogenize_def]

/-- The constant coefficient of `f(X, 1)` is `e`. -/
@[simp] theorem coeff_dehomogenize_zero (f : BinaryQuartic R) : f.dehomogenize.coeff 0 = f 4 := by
  simp [dehomogenize_def]

/-- The dehomogenization has no coefficients above degree four. -/
theorem coeff_dehomogenize_eq_zero (f : BinaryQuartic R) {n : ℕ} (hn : 4 < n) :
    f.dehomogenize.coeff n = 0 := by
  classical
  rw [dehomogenize_eq_ofFn]
  exact ofFn_coeff_eq_zero_of_ge _ hn

/-- The dehomogenization has degree at most four. -/
theorem natDegree_dehomogenize_le (f : BinaryQuartic R) : f.dehomogenize.natDegree ≤ 4 := by
  classical
  rw [dehomogenize_eq_ofFn]
  exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by norm_num) _)

/-- With nonzero leading coefficient `a`, the dehomogenization is a quartic. -/
theorem natDegree_dehomogenize_eq_four {f : BinaryQuartic R} (h : f 0 ≠ 0) :
    f.dehomogenize.natDegree = 4 :=
  natDegree_eq_of_le_of_coeff_ne_zero f.natDegree_dehomogenize_le (by simpa using h)

/-- With nonzero leading coefficient `a`, the leading coefficient of `f(X, 1)` is `a`. -/
theorem leadingCoeff_dehomogenize {f : BinaryQuartic R} (h : f 0 ≠ 0) :
    f.dehomogenize.leadingCoeff = f 0 := by
  rw [leadingCoeff, natDegree_dehomogenize_eq_four h, coeff_dehomogenize_four]

/-- If the form vanishes at `[1 : 0]` (`a = 0`), the dehomogenization has degree at most
three. -/
theorem natDegree_dehomogenize_le_three {f : BinaryQuartic R} (h₀ : f 0 = 0) :
    f.dehomogenize.natDegree ≤ 3 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  obtain rfl | hn := eq_or_lt_of_le (show 4 ≤ n by exact_mod_cast hn)
  · simpa using h₀
  · exact f.coeff_dehomogenize_eq_zero hn

/-- If the form vanishes at `[1 : 0]` to order exactly one (`a = 0` and `b ≠ 0`), the
dehomogenization is a cubic. -/
theorem natDegree_dehomogenize_eq_three {f : BinaryQuartic R} (h₀ : f 0 = 0) (h₁ : f 1 ≠ 0) :
    f.dehomogenize.natDegree = 3 :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_dehomogenize_le_three h₀) (by simpa using h₁)

/-- If the form vanishes at `[1 : 0]` to order at least two (`a = b = 0`), the dehomogenization
has degree at most two. -/
theorem natDegree_dehomogenize_le_two {f : BinaryQuartic R} (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    f.dehomogenize.natDegree ≤ 2 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
  obtain rfl | hn := eq_or_lt_of_le (show 3 ≤ n by exact_mod_cast hn)
  · simpa using h₁
  obtain rfl | hn := eq_or_lt_of_le (show 4 ≤ n by omega)
  · simpa using h₀
  · exact f.coeff_dehomogenize_eq_zero hn

/-- Evaluating the dehomogenization at `x` evaluates the form at `(x, 1)`. -/
@[simp] theorem eval_dehomogenize (f : BinaryQuartic R) (x : R) :
    f.dehomogenize.eval x = f.eval x 1 := by
  simp [dehomogenize_def, eval_def]

/-- Dehomogenization commutes with base change of the coefficients. -/
@[simp] theorem dehomogenize_comp (φ : R →+* S) (f : BinaryQuartic R) :
    dehomogenize (φ ∘ f) = f.dehomogenize.map φ := by
  simp [dehomogenize_def, Polynomial.map_add, Polynomial.map_mul]

/-- Dehomogenization sends the zero form to the zero polynomial. -/
@[simp] theorem dehomogenize_zero : dehomogenize (0 : BinaryQuartic R) = 0 := by
  simp [dehomogenize_def]

/-- Dehomogenization is additive in the form. -/
@[simp] theorem dehomogenize_add (f g : BinaryQuartic R) :
    (f + g).dehomogenize = f.dehomogenize + g.dehomogenize := by
  simp only [dehomogenize_def, Pi.add_apply, C_add]
  ring

/-- Dehomogenization commutes with scalar multiplication. -/
@[simp] theorem dehomogenize_smul (r : R) (f : BinaryQuartic R) :
    (r • f).dehomogenize = C r * f.dehomogenize := by
  simp only [dehomogenize_def, Pi.smul_apply, smul_eq_mul, C_mul]
  ring

/-- A binary quartic is determined by its dehomogenization. -/
theorem dehomogenize_injective : Function.Injective (dehomogenize (R := R)) := by
  classical
  intro f g h
  rw [dehomogenize_eq_ofFn, dehomogenize_eq_ofFn] at h
  exact Fin.rev_surjective.injective_comp_right (injective_ofFn 5 h)

/-- Two binary quartics are equal exactly when their dehomogenizations are. -/
@[simp] theorem dehomogenize_inj {f g : BinaryQuartic R} :
    f.dehomogenize = g.dehomogenize ↔ f = g :=
  dehomogenize_injective.eq_iff

/-- The dehomogenizations of binary quartics are exactly the polynomials of degree at most
four. -/
theorem range_dehomogenize :
    Set.range (dehomogenize (R := R)) = {g : R[X] | g.natDegree ≤ 4} := by
  classical
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr natDegree_dehomogenize_le) fun g hg ↦
    ⟨toFn 5 g ∘ Fin.rev, ?_⟩
  rw [dehomogenize_eq_ofFn, Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id,
    ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le hg)]

end Semiring

variable {R : Type*} [CommRing R]

/-- Dehomogenization commutes with negation of the form. -/
@[simp] theorem dehomogenize_neg (f : BinaryQuartic R) :
    (-f).dehomogenize = -f.dehomogenize := by
  simp only [dehomogenize_def, Pi.neg_apply, C_neg]
  ring

/-- Dehomogenization commutes with subtraction of forms. -/
@[simp] theorem dehomogenize_sub (f g : BinaryQuartic R) :
    (f - g).dehomogenize = f.dehomogenize - g.dehomogenize := by
  simp only [dehomogenize_def, Pi.sub_apply, C_sub]
  ring

/-- The quartic discriminant `Δ(f)` is the binary-form discriminant of degree four of
`f(X, 1)`, with no hypothesis on the leading coefficient. -/
theorem disc_eq_formDiscr_dehomogenize (f : BinaryQuartic R) :
    f.disc = f.dehomogenize.formDiscr 4 := by
  rw [formDiscr_def, universalDiscr_def, discr_of_natDegree_eq_four (natDegree_universalPoly 4)]
  simp [coeff_universalPoly_of_le, disc_def]

/-- **The quartic discriminant is the polynomial discriminant.** If the leading coefficient
`a` is nonzero, then `Δ(f)` is the discriminant of the quartic `f(X, 1)`. -/
theorem disc_eq_discr_dehomogenize {f : BinaryQuartic R} (h : f 0 ≠ 0) :
    f.disc = f.dehomogenize.discr := by
  rw [disc_eq_formDiscr_dehomogenize, formDiscr_of_natDegree_eq (natDegree_dehomogenize_eq_four h)]

/-- **The quartic discriminant as a product over the roots.** If `a ≠ 0` and `r` numbers the
roots of `f(X, 1)` with multiplicity in a domain `L`, then
`Δ(f) = a⁶ ∏_{i < j} (r i - r j)²` in `L`. -/
theorem algebraMap_disc_eq_pow_mul_prod_roots_sub_sq {L : Type*} [CommRing L] [IsDomain L]
    [Algebra R L] {f : BinaryQuartic R} (h : f 0 ≠ 0)
    {r : Fin f.dehomogenize.natDegree → L} (hr : IsRootEnumeration f.dehomogenize r) :
    algebraMap R L f.disc =
      algebraMap R L (f 0) ^ 6 * ∏ i, ∏ j ∈ Finset.Ioi i, (r i - r j) ^ 2 := by
  rw [disc_eq_formDiscr_dehomogenize,
    formDiscr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq_of_natDegree_eq
      (natDegree_dehomogenize_eq_four h) hr (by simp), leadingCoeff_dehomogenize h]

/-- If the leading coefficient `a` vanishes, then `Δ(f)` is `b²` times the discriminant of
`f(X, 1) = b X³ + c X² + d X + e`, computed in the degree that `f(X, 1)` actually has. Both
sides vanish when also `b = 0`. -/
theorem disc_eq_sq_mul_discr_dehomogenize {f : BinaryQuartic R} (h : f 0 = 0) :
    f.disc = f 1 ^ 2 * f.dehomogenize.discr := by
  rw [disc_eq_formDiscr_dehomogenize,
    formDiscr_succ_eq_coeff_sq_mul_discr (n := 3) (by norm_num) (natDegree_dehomogenize_le_three h),
    coeff_dehomogenize_three]

/-- Over a field, a binary quartic has nonzero discriminant exactly when its dehomogenization
`f(X, 1)` is separable of degree at least three: either a separable quartic, or, when the form
vanishes at `[1 : 0]`, a separable cubic. -/
theorem disc_ne_zero_iff {K : Type*} [Field K] {f : BinaryQuartic K} :
    f.disc ≠ 0 ↔ 3 ≤ f.dehomogenize.natDegree ∧ f.dehomogenize.Separable := by
  by_cases h₀ : f 0 = 0
  · by_cases h₁ : f 1 = 0
    · have hle := natDegree_dehomogenize_le_two h₀ h₁
      simp only [disc_eq_sq_mul_discr_dehomogenize h₀, h₁, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_mul, not_true_eq_false, false_iff, not_and]
      omega
    · have hdeg := natDegree_dehomogenize_eq_three h₀ h₁
      rw [disc_eq_sq_mul_discr_dehomogenize h₀, hdeg,
        mul_ne_zero_iff_left (pow_ne_zero 2 h₁),
        discr_ne_zero_iff (ne_zero_of_natDegree_gt (n := 0) (by omega))]
      simp
  · have hdeg := natDegree_dehomogenize_eq_four h₀
    rw [disc_eq_discr_dehomogenize h₀, hdeg,
      discr_ne_zero_iff (ne_zero_of_natDegree_gt (n := 0) (by omega))]
    simp

end TauCeti.BinaryQuartic
