/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.Radical.Basic
public import TauCeti.NumberTheory.LSeries.MonicPolynomial
public import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.NumberTheory.MulChar.PolynomialPower
import TauCeti.NumberTheory.MulChar.Resultant
import TauCeti.NumberTheory.MulChar.LiftNorm
import TauCeti.RingTheory.AdjoinRoot.Minpoly
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues

/-!
# The L-polynomial of a multiplicative character sum

For a character `χ` of a finite field and a polynomial `f`, give each monic modulus `g` the
weight `χ(Res(g,f))`. If `f` is not a constant times a power of order `ord χ`, the resulting
L-series has degree strictly less than the degree of the radical of `f`. Above this bound,
monic polynomials cover the product of the residue fields uniformly, and at least one local
character sum is zero.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Chapter 5, Exponential sums.
-/

public section

open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace TauCeti.Polynomial

/-- The character of the norm of `f` in the quotient by the monic modulus `g`. -/
noncomputable def mulCharResultant {R T : Type*} [CommRing R] [CommMonoidWithZero T]
    (χ : MulChar R T) (f g : R[X]) : T :=
  χ (Algebra.norm R (AdjoinRoot.mk g f))

/-- Evaluation of the weight at an arbitrary modulus. -/
theorem mulCharResultant_apply {R T : Type*} [CommRing R] [CommMonoidWithZero T]
    (χ : MulChar R T) (f g : R[X]) :
    mulCharResultant χ f g = χ (Algebra.norm R (AdjoinRoot.mk g f)) := (rfl)

/-- On a monic modulus the norm character takes the value of the character at the resultant. -/
theorem mulCharResultant_eq_resultant {R T : Type*} [CommRing R] [CommMonoidWithZero T]
    (χ : MulChar R T) (f : R[X]) {g : R[X]} (hg : g.Monic) :
    mulCharResultant χ f g = χ (g.resultant f) := by
  simp only [mulCharResultant, AdjoinRoot.norm_mk_eq_resultant hg]

/-- The resultant character is multiplicative on monic moduli, including repeated factors. -/
theorem isMonicMultiplicative_mulCharResultant {R T : Type*} [CommRing R] [CommMonoidWithZero T]
    (χ : MulChar R T) (f : R[X]) : IsMonicMultiplicative (mulCharResultant χ f) := by
  rw [isMonicMultiplicative_iff]
  constructor
  · simp [mulCharResultant_eq_resultant χ f monic_one]
  · intro g h hg hh
    rw [mulCharResultant_eq_resultant χ f (hg.mul hh), mulCharResultant_eq_resultant χ f hg,
      mulCharResultant_eq_resultant χ f hh, hg.natDegree_mul hh]
    rw [resultant_mul_left _ _ _ _ le_rfl, map_mul]

/-- The character at a linear modulus evaluates the original polynomial at its root. -/
@[simp] theorem mulCharResultant_X_sub_C {R T : Type*} [CommRing R] [CommMonoidWithZero T]
    (χ : MulChar R T) (f : R[X]) (c : R) :
    mulCharResultant χ f (X - C c) = χ (f.eval c) := by
  rcases subsingleton_or_nontrivial R with hs | hs
  · exact congrArg χ (Subsingleton.elim _ _)
  rw [mulCharResultant_eq_resultant χ f (monic_X_sub_C c), natDegree_X_sub_C,
    resultant_X_sub_C_left _ _ _ le_rfl]

/-- Raising the weight of the minimal polynomial of `x` to
`Module.finrank F E / (minpoly F x).natDegree` gives the character of the norm of `f(x)`.
For a finite extension the exponent is `[E : F⟮x⟯]`. For an infinite extension the finrank
and the exponent are zero, and the norm from `E` is one. -/
theorem mulCharResultant_minpoly_pow {F E T : Type*} [Field F] [Field E] [Algebra F E]
    [CommMonoidWithZero T] (χ : MulChar F T) (f : F[X]) (x : E) :
    mulCharResultant χ f (minpoly F x) ^ (Module.finrank F E / (minpoly F x).natDegree) =
      χ (Algebra.norm F (aeval x f)) := by
  rw [mulCharResultant, ← map_pow, AdjoinRoot.norm_mk_minpoly_pow]

open Classical in
/-- The coefficient sums vanish from the degree of the radical on if `f` is not a scalar
multiple of a power of the character order. -/
theorem coeff_lSeries_mulCharResultant_eq_zero {F T : Type*} [Field F] [Finite F]
    [CommSemiring T] [IsRightCancelMulZero T] (χ : MulChar F T) {f : F[X]}
    (hn : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf χ)
    {d : ℕ} (hd : (radical f).natDegree ≤ d) :
    PowerSeries.coeff d (lSeries (mulCharResultant χ f)) = 0 := by
  classical
  let := Fintype.ofFinite F
  have hf : f ≠ 0 := fun h ↦ hn ⟨0, 1, by simp [h]⟩
  let s := primeFactors f
  have hp (i : s) := (Polynomial.mem_normalizedFactors_iff hf).mp (mem_primeFactors.mp i.property)
  let fact (i : s) : Fact (Irreducible (i : F[X])) := ⟨(hp i).1⟩
  let ft (i : s) : Fintype (AdjoinRoot (i : F[X])) :=
    @Fintype.ofFinite _ (AdjoinRoot.finite_of_ne_zero (hp i).2.1.ne_zero)
  let factor (i : s) : f.Factors := ⟨i, hp i⟩
  have hcop : Pairwise (fun i j : s ↦ IsCoprime (i : F[X]) (j : F[X])) := by
    intro i j hij
    apply Factors.isCoprime (p := factor i) (q := factor j)
    exact fun h ↦ hij (Subtype.ext (congrArg (fun x : f.Factors ↦ x.val) h))
  let w (i : s) (x : AdjoinRoot (i : F[X])) :=
    χ (Algebra.norm F x) ^ (normalizedFactors f).count (i : F[X])
  have hz : (∏ i : s, ∑ x, w i x) = 0 := by
    obtain ⟨P, hP, hχ⟩ := MulChar.exists_pow_count_ne_one_of_not_exists_eq_C_mul_pow χ hn
    let i : s := ⟨P, mem_primeFactors.mpr hP⟩
    exact prod_eq_zero (mem_univ i)
      (MulChar.sum_apply_norm_pow_eq_zero (E := AdjoinRoot (i : F[X])) hχ)
  have hrad : (∏ i : s, (i : F[X])) = radical f := prod_coe_sort s id
  rw [← hrad] at hd
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [coeff_lSeries_eq_sum_monicOfCoeff]
  simp_rw [mulCharResultant_eq_resultant χ f (monic_monicOfCoeff _),
    MulChar.apply_resultant_eq_prod_norm, natDegree_monicOfCoeff, toFinset_normalizedFactors]
  rw [← mul_sum]
  have hw (g : F[X]) : (∏ P ∈ s, χ (Algebra.norm F (AdjoinRoot.mk P g)) ^
      (normalizedFactors f).count P) = ∏ i : s, w i (AdjoinRoot.mk (i : F[X]) g) :=
    (prod_coe_sort s _).symm
  dsimp only [s] at hw
  simp_rw [hw]
  rw [sum_monicOfCoeff_prod_adjoinRoot (fun i ↦ (hp i).2.1) hcop n w, hz, smul_zero, mul_zero]

open Classical in
/-- If `f` is not a scalar times an `orderOf χ`-th power, the L-series has degree less than the
number of distinct roots of `f` in an algebraic closure of its finite base field. -/
theorem lSeries_mulCharResultant {F T : Type*} [Field F] [Finite F]
    [CommSemiring T] [IsRightCancelMulZero T]
    (χ : MulChar F T) {f : F[X]} (hn : ¬ ∃ a : F, ∃ q : F[X], f = C a * q ^ orderOf χ) :
    ∃ p : T[X], p.degree < (radical f).natDegree ∧
      (p : PowerSeries T) = lSeries (mulCharResultant χ f) :=
  exists_degree_lt_coe_eq_lSeries _ fun _ ↦ coeff_lSeries_mulCharResultant_eq_zero χ hn

end TauCeti.Polynomial
