/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.Eval
public import TauCeti.Algebra.Polynomial.AdditivePolynomial

/-!
# Additive polynomials in several variables

A polynomial `f` in a family of variables `(x_i)_(i ∈ σ)` over a commutative ring `R` is
*additive* (`MvPolynomial.IsAdditive`) when `f(x + y) = f(x) + f(y)` in the polynomial ring on two
copies `x_i`, `y_i` of the variables. It is then additive in every commutative `R`-algebra
(`MvPolynomial.IsAdditive.aeval_add`). Additive polynomials in the variables `x_1, …, x_n`
describe the homomorphisms `𝔾_aⁿ → 𝔾_a` of vector groups.

For a prime `p`, a *p-polynomial* (`MvPolynomial.IsPPolynomial`) is an `R`-linear combination of
the monomials `x_i ^ p ^ e`. The main theorem is that if `p = 0` in `R`, the additive polynomials
are exactly the p-polynomials (`MvPolynomial.isAdditive_iff_isPPolynomial`). No other hypothesis on
`R` is needed: it may have nilpotents, and `σ` may be infinite.

Additivity makes `f` the sum, over the variables `x_i` it involves, of its restriction
`f(0, …, 0, x_i, 0, …, 0)` to the axis of `x_i` (`MvPolynomial.IsAdditive.sum_aeval_piSingle_X`).
Each restriction is an additive polynomial in one variable
(`MvPolynomial.IsAdditive.aeval_C_X_add_Y_aeval_piSingle`), so the classification of the additive
polynomials in one variable (`Polynomial.aeval_C_X_add_Y_eq_iff_mem_span`) gives the
classification in any number of variables. Conversely `(x_i + y_i) ^ p ^ e = x_i ^ p ^ e +
y_i ^ p ^ e` when `p = 0`. The same reduction shows that over a cancellative semiring without
additive torsion, such as `ℤ` or a `ℚ`-algebra, the additive polynomials are the linear forms
`Σ cᵢ xᵢ`, that is, the polynomials homogeneous of degree `1`
(`MvPolynomial.isAdditive_iff_isHomogeneous_one`, from
`Polynomial.aeval_C_X_add_Y_eq_iff_eq_C_mul_X`).

## Main definitions

* `MvPolynomial.IsAdditive`: `f(x + y) = f(x) + f(y)` in `R[x_i, y_i : i ∈ σ]`.
* `MvPolynomial.IsPPolynomial`: every monomial of `f` is some `x_i ^ p ^ e`.

## Main results

* `MvPolynomial.IsAdditive.aeval_add`: an additive polynomial is additive in every commutative
  `R`-algebra.
* `MvPolynomial.IsAdditive.sum_aeval_piSingle_X`: an additive polynomial is the sum of its
  restrictions to the coordinate axes.
* `MvPolynomial.isAdditive_iff_isPPolynomial`: if `p = 0` in `R`, a polynomial is additive exactly
  when it is a p-polynomial.
* `MvPolynomial.isAdditive_iff_isHomogeneous_one`: over a cancellative semiring without additive
  torsion, a polynomial is additive exactly when it is a linear form.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46, Soc. Math. France (2015), 159–192, Definition 1.5,
  Proposition 1.6 and Exercise U.2.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, Chapter 1.
-/

public section

open scoped Polynomial Polynomial.Bivariate

namespace MvPolynomial

variable {σ R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- A polynomial `f` in the variables `(x_i)_(i ∈ σ)` is *additive* when `f(x + y) = f(x) + f(y)`
in the polynomial ring on two copies `x_i = X (Sum.inl i)` and `y_i = X (Sum.inr i)` of the
variables: substituting `x_i + y_i` for every `x_i` gives the sum of the two copies of `f`. -/
def IsAdditive (f : MvPolynomial σ R) : Prop :=
  aeval (fun i ↦ (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (σ ⊕ σ) R)) f =
    rename Sum.inl f + rename Sum.inr f

/-- A *p-polynomial* is an `R`-linear combination of the monomials `x_i ^ p ^ e`, `e ≥ 0`: every
monomial in its support is a single variable raised to a power of `p`. -/
def IsPPolynomial (p : ℕ) (f : MvPolynomial σ R) : Prop :=
  ∀ m ∈ f.support, ∃ (i : σ) (e : ℕ), m = Finsupp.single i (p ^ e)

theorem isAdditive_def {f : MvPolynomial σ R} :
    f.IsAdditive ↔ aeval (fun i ↦ (X (Sum.inl i) + X (Sum.inr i) : MvPolynomial (σ ⊕ σ) R)) f =
      rename Sum.inl f + rename Sum.inr f :=
  .rfl

theorem isPPolynomial_iff {p : ℕ} {f : MvPolynomial σ R} :
    f.IsPPolynomial p ↔ ∀ m ∈ f.support, ∃ (i : σ) (e : ℕ), m = Finsupp.single i (p ^ e) :=
  .rfl

/-- An additive polynomial satisfies `f(u + v) = f(u) + f(v)` for all points `u`, `v` with values
in any commutative `R`-algebra. -/
theorem IsAdditive.aeval_add {f : MvPolynomial σ R} (hf : f.IsAdditive) {A : Type*}
    [CommSemiring A] [Algebra R A] (u v : σ → A) :
    aeval (u + v) f = aeval u f + aeval v f := by
  have h := congrArg (aeval (Sum.elim u v)) hf
  simp only [comp_aeval_apply, map_add, aeval_rename, aeval_X, Sum.elim_inl, Sum.elim_inr,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  exact h

@[simp]
theorem isAdditive_zero : (0 : MvPolynomial σ R).IsAdditive := by
  simp [IsAdditive]

@[simp]
theorem isAdditive_X (i : σ) : (X i : MvPolynomial σ R).IsAdditive := by
  simp [IsAdditive]

theorem IsAdditive.add {f g : MvPolynomial σ R} (hf : f.IsAdditive) (hg : g.IsAdditive) :
    (f + g).IsAdditive := by
  rw [IsAdditive, map_add, hf, hg, map_add, map_add]
  abel

theorem IsAdditive.smul {f : MvPolynomial σ R} (hf : f.IsAdditive) (c : R) :
    (c • f).IsAdditive := by
  rw [IsAdditive, map_smul, hf, map_smul, map_smul, smul_add]

/-- A linear combination of additive polynomials is additive. -/
theorem isAdditive_of_mem_span {s : Set (MvPolynomial σ R)} (hs : ∀ g ∈ s, g.IsAdditive)
    {f : MvPolynomial σ R} (hf : f ∈ Submodule.span R s) : f.IsAdditive := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hs g hg
  | zero => exact isAdditive_zero
  | add g h _ _ hg hh => exact hg.add hh
  | smul c g _ hg => exact hg.smul c

theorem isPPolynomial_iff_mem_restrictSupport {p : ℕ} {f : MvPolynomial σ R} :
    f.IsPPolynomial p ↔
      f ∈ restrictSupport R (Set.range fun x : σ × ℕ ↦ Finsupp.single x.1 (p ^ x.2)) := by
  simp [IsPPolynomial, mem_restrictSupport_iff, Set.subset_def, eq_comm]

/-- A p-polynomial is an `R`-linear combination of the powers `x_i ^ p ^ e`. -/
theorem isPPolynomial_iff_mem_span {p : ℕ} {f : MvPolynomial σ R} :
    f.IsPPolynomial p ↔ f ∈ Submodule.span R (Set.range fun x : σ × ℕ ↦ X x.1 ^ p ^ x.2) := by
  rw [isPPolynomial_iff_mem_restrictSupport, restrictSupport_eq_span, ← Set.range_comp]
  simp [Function.comp_def, X_pow_eq_monomial]

@[simp]
theorem isPPolynomial_zero (p : ℕ) : (0 : MvPolynomial σ R).IsPPolynomial p := by
  simp [IsPPolynomial]

@[simp]
theorem isPPolynomial_X_pow (p : ℕ) (i : σ) (e : ℕ) :
    (X i ^ p ^ e : MvPolynomial σ R).IsPPolynomial p :=
  isPPolynomial_iff_mem_span.2 (Submodule.subset_span ⟨(i, e), rfl⟩)

@[simp]
theorem isPPolynomial_X (p : ℕ) (i : σ) : (X i : MvPolynomial σ R).IsPPolynomial p := by
  simpa using isPPolynomial_X_pow (R := R) p i 0

theorem IsPPolynomial.add {p : ℕ} {f g : MvPolynomial σ R} (hf : f.IsPPolynomial p)
    (hg : g.IsPPolynomial p) : (f + g).IsPPolynomial p :=
  isPPolynomial_iff_mem_restrictSupport.2 <|
    add_mem (isPPolynomial_iff_mem_restrictSupport.1 hf)
      (isPPolynomial_iff_mem_restrictSupport.1 hg)

theorem IsPPolynomial.smul {p : ℕ} {f : MvPolynomial σ R} (hf : f.IsPPolynomial p) (c : R) :
    (c • f).IsPPolynomial p :=
  isPPolynomial_iff_mem_restrictSupport.2 <|
    Submodule.smul_mem _ c (isPPolynomial_iff_mem_restrictSupport.1 hf)

/-- A p-polynomial has no constant term. -/
theorem IsPPolynomial.constantCoeff_eq_zero {p : ℕ} (hp : p ≠ 0) {f : MvPolynomial σ R}
    (hf : f.IsPPolynomial p) : constantCoeff f = 0 := by
  rw [constantCoeff_eq, ← notMem_support_iff]
  intro h
  obtain ⟨i, e, he⟩ := hf 0 h
  exact (Finsupp.single_ne_zero.2 (pow_ne_zero e hp)) he.symm

/-- An additive polynomial has no constant term. -/
theorem IsAdditive.constantCoeff_eq_zero [IsLeftCancelAdd R] {f : MvPolynomial σ R}
    (hf : f.IsAdditive) : constantCoeff f = 0 := by
  have h := hf.aeval_add (A := R) 0 0
  rw [add_zero, left_eq_add] at h
  simpa using h

/-- An additive polynomial is additive on finite sums of points. -/
theorem IsAdditive.aeval_sum [IsLeftCancelAdd R] {f : MvPolynomial σ R} (hf : f.IsAdditive)
    {A : Type*} [CommSemiring A] [Algebra R A] {ι : Type*} (s : Finset ι) (u : ι → σ → A) :
    aeval (∑ k ∈ s, u k) f = ∑ k ∈ s, aeval (u k) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf.constantCoeff_eq_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, hf.aeval_add, ih]

section Restriction

variable [DecidableEq σ]

/-- The restriction `g(t) = f(0, …, 0, t, 0, …, 0)` of an additive polynomial `f` to the `i`-th
coordinate axis is an additive polynomial in one variable: `g(X + Y) = g(X) + g(Y)`. -/
theorem IsAdditive.aeval_C_X_add_Y_aeval_piSingle {f : MvPolynomial σ R} (hf : f.IsAdditive)
    (i : σ) :
    Polynomial.aeval (Polynomial.C Polynomial.X + Y : R[X][Y])
        (aeval (Pi.single i (Polynomial.X : R[X])) f) =
      Polynomial.C (aeval (Pi.single i (Polynomial.X : R[X])) f) +
        (aeval (Pi.single i (Polynomial.X : R[X])) f).map Polynomial.C := by
  have hC : Polynomial.C (aeval (Pi.single i (Polynomial.X : R[X])) f) =
      aeval (Pi.single i (Polynomial.C Polynomial.X : R[X][Y])) f :=
    comp_aeval_piSingle_apply (Polynomial.CAlgHom (R := R)) f i Polynomial.X
  have hY : (aeval (Pi.single i (Polynomial.X : R[X])) f).map Polynomial.C =
      Polynomial.aeval (Y : R[X][Y]) (aeval (Pi.single i (Polynomial.X : R[X])) f) :=
    (Polynomial.aeval_X_left_eq_map _).symm
  rw [hC, hY, comp_aeval_piSingle_apply, comp_aeval_piSingle_apply,
    Polynomial.aeval_X, Polynomial.aeval_X, Pi.single_add, hf.aeval_add]

/-- An additive polynomial is the sum, over the variables it involves, of its restrictions
`f(0, …, 0, x_i, 0, …, 0)` to the coordinate axes. -/
theorem IsAdditive.sum_aeval_piSingle_X [IsLeftCancelAdd R] {f : MvPolynomial σ R}
    (hf : f.IsAdditive) : ∑ i ∈ f.vars, aeval (Pi.single i (X i)) f = f := by
  rw [← hf.aeval_sum]
  conv_rhs => rw [← aeval_X_left_apply f]
  simp only [aeval_eq_eval₂Hom]
  refine eval₂Hom_congr' rfl (fun j hj _ ↦ ?_) rfl
  simp [Finset.sum_apply, Pi.single_apply, hj]

end Restriction

/-- Over a cancellative semiring without additive torsion, such as `ℤ` or a `ℚ`-algebra, a
polynomial is additive exactly when it is a linear form `Σ cᵢ xᵢ`, that is, homogeneous of
degree `1`. -/
theorem isAdditive_iff_isHomogeneous_one [IsCancelAdd R] [HasUniqueDiv R]
    (f : MvPolynomial σ R) : f.IsAdditive ↔ f.IsHomogeneous 1 := by
  classical
  rw [← mem_homogeneousSubmodule, homogeneousSubmodule_one_eq_span_X]
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · -- Each restriction to a coordinate axis is a multiple `c • x_i` of the variable.
    rw [← hf.sum_aeval_piSingle_X]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi := Polynomial.aeval_C_X_add_Y_eq_iff_eq_C_mul_X.1
      (hf.aeval_C_X_add_Y_aeval_piSingle i)
    have hX := congrArg (Polynomial.aeval (R := R) (X i : MvPolynomial σ R)) hi
    rw [Polynomial.aeval_aeval_piSingle_X] at hX
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq,
      ← smul_eq_C_mul] at hX
    rw [hX]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · exact isAdditive_of_mem_span (by rintro _ ⟨i, rfl⟩; exact isAdditive_X i) hf

end CommSemiring

section CommRing

variable [CommRing R]

/-- **The additive polynomials are the p-polynomials.** If `p = 0` in `R` for a prime `p`, a
polynomial in any family of variables is additive exactly when it is an `R`-linear combination of
the monomials `x_i ^ p ^ e`. -/
theorem isAdditive_iff_isPPolynomial {p : ℕ} [Fact p.Prime] (hp : (p : R) = 0)
    (f : MvPolynomial σ R) : f.IsAdditive ↔ f.IsPPolynomial p := by
  classical
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · -- Each restriction to a coordinate axis is a one-variable p-polynomial.
    rw [← hf.sum_aeval_piSingle_X, isPPolynomial_iff_mem_span]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hi := (Polynomial.aeval_C_X_add_Y_eq_iff_mem_span p hp).1
      (hf.aeval_C_X_add_Y_aeval_piSingle i)
    have hmap := Submodule.mem_map_of_mem (f := (Polynomial.aeval (R := R) (X i :
      MvPolynomial σ R)).toLinearMap) hi
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    rw [AlgHom.toLinearMap_apply, Polynomial.aeval_aeval_piSingle_X] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨e, rfl⟩
    exact ⟨(i, e), by simp⟩
  · -- `(x_i + y_i) ^ p ^ e = x_i ^ p ^ e + y_i ^ p ^ e` since `p = 0`.
    refine isAdditive_of_mem_span ?_ (isPPolynomial_iff_mem_span.1 hf)
    rintro _ ⟨⟨i, e⟩, rfl⟩
    have hpX : (p : MvPolynomial (σ ⊕ σ) R) = 0 := by
      rw [← map_natCast (C : R →+* MvPolynomial (σ ⊕ σ) R), hp, map_zero]
    simp [IsAdditive, add_pow_prime_pow_eq (Fact.out : p.Prime) (X (Sum.inl i)), hpX]

end CommRing

end MvPolynomial
