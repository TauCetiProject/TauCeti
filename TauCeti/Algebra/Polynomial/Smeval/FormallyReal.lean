/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Perfect
public import TauCeti.Algebra.Polynomial.Smeval.Minpoly
public import TauCeti.Algebra.Ring.IsFormallyReal

/-!
# Minimal polynomials in formally real power-associative algebras

Let `A` be a finite-dimensional power-associative, possibly non-associative, algebra over a field
`K` that is formally real: a sum of squares vanishes only when every term does. Polynomial
evaluation at `a : A` is multiplicative, so if `p * p + q * q` vanishes at `a` then so do `p` and
`q` (`TauCeti.NatPowAssoc.smevalRingHom_eq_zero_of_mul_self_add_mul_self`). Applied to factors of
the minimal polynomial `m` of `a` this gives:

* `TauCeti.NatPowAssoc.squarefree_minpoly`: `m` is squarefree. If `m = p * p * g`, then
  `(p * g) * (p * g) = m * g` vanishes at `a`, so `m` divides `p * g`, which forces `p` to be a
  unit.
* `TauCeti.NatPowAssoc.separable_minpoly`: over a perfect field, such as `ℝ`, `m` is separable.
* `TauCeti.NatPowAssoc.splits_minpoly`: over `ℝ`, `m` splits. A non-real complex root `z` of `m`
  gives a factor `(X - Re z)² + (Im z)²` of `m = ((X - Re z)² + (Im z)²) * g`, so
  `((X - Re z) * g)² + (Im z * g)² = m * g` vanishes at `a`, `m` divides `g`, and the quadratic
  factor would be a unit.

So the minimal polynomial of every element of a formally real finite-dimensional power-associative
real algebra, in particular of every element of a Euclidean Jordan algebra, is a product of
distinct real linear factors, and the spectral resolution of
`TauCeti.NatPowAssoc.isCompleteSystem_spectralIdempotent` applies to it.

## References

* Faraut and Korányi, *Analysis on Symmetric Cones*, Theorem III.1.1.
-/

public section

open Polynomial

namespace TauCeti.NatPowAssoc

/-- In a formally real power-associative algebra, a polynomial `p` vanishes at `x` as soon as
`p * p + q * q` does. -/
theorem smevalRingHom_eq_zero_of_mul_self_add_mul_self {S R : Type*} [NonAssocSemiring S]
    [Pow S ℕ] [NatPowAssoc S] [IsFormallyReal S] [Semiring R] [Module R S] [SMulCommClass R S S]
    [IsScalarTower R S S] (x : S) {p q : R[X]} (h : smevalRingHom R x (p * p + q * q) = 0) :
    smevalRingHom R x p = 0 := by
  rw [map_add, map_mul, map_mul] at h
  exact IsFormallyReal.eq_zero_of_mul_self_eq_zero <|
    IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.mul_self _) h

variable {A : Type*} [NonAssocRing A] [Pow A ℕ] [NatPowAssoc A] [IsFormallyReal A]

section Field

variable {K : Type*} [Field K] [Module K A] [SMulCommClass K A A] [IsScalarTower K A A]
  [FiniteDimensional K A]

/-- The minimal polynomial of an element of a finite-dimensional formally real power-associative
algebra is squarefree. -/
theorem squarefree_minpoly (a : A) : Squarefree (minpoly K a) := by
  intro p ⟨g, hg⟩
  have hpg : minpoly K a ∣ p * g := (minpoly_dvd_iff a).mpr <|
    smevalRingHom_eq_zero_of_mul_self_add_mul_self a (q := 0) <| (minpoly_dvd_iff a).mp
      ⟨g, by rw [hg]; ring⟩
  have hpg₀ : p * g ≠ 0 := fun h => (monic_minpoly a).ne_zero (by rw [hg, mul_assoc, h, mul_zero])
  rw [hg, mul_assoc] at hpg
  exact (mul_dvd_right_iff_isUnit hpg₀).mp hpg

/-- Over a perfect field, the minimal polynomial of an element of a finite-dimensional formally
real power-associative algebra is separable. -/
theorem separable_minpoly [PerfectField K] (a : A) : (minpoly K a).Separable :=
  PerfectField.separable_iff_squarefree.mpr (squarefree_minpoly a)

end Field

variable [Module ℝ A] [SMulCommClass ℝ A A] [IsScalarTower ℝ A A] [FiniteDimensional ℝ A]

/-- The minimal polynomial of an element of a finite-dimensional formally real power-associative
real algebra splits over `ℝ`. -/
theorem splits_minpoly (a : A) : (minpoly ℝ a).Splits := by
  have hm := (monic_minpoly (K := ℝ) a).ne_zero
  refine Splits.of_splits_map (algebraMap ℝ ℂ) (IsAlgClosed.splits _) fun z hz => ?_
  rw [mem_roots (map_ne_zero hm), IsRoot, eval_map_algebraMap] at hz
  suffices him : z.im = 0 from ⟨z.re, Complex.ext (by simp) (by simp [him])⟩
  by_contra him
  -- `m = q * g` with `q = (X - Re z)² + (Im z)²`.
  obtain ⟨g, hg⟩ := quadratic_dvd_of_aeval_eq_zero_im_ne_zero _ hz him
  have hq : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) =
      (X - C z.re) * (X - C z.re) + C z.im * C z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [map_add, map_mul, map_ofNat]
    ring
  -- `(Im z * g)² + ((X - Re z) * g)² = m * g` vanishes at `a`, so `m ∣ g`.
  have hdvd : minpoly ℝ a ∣ C z.im * g := (minpoly_dvd_iff a).mpr <|
    smevalRingHom_eq_zero_of_mul_self_add_mul_self a (q := (X - C z.re) * g) <|
      (minpoly_dvd_iff a).mp ⟨g, by rw [hg, hq]; ring⟩
  rw [(isUnit_C.mpr (Ne.isUnit him)).dvd_mul_left, hg] at hdvd
  have hg₀ : g ≠ 0 := fun h => hm (by rw [hg, h, mul_zero])
  have hunit := (mul_dvd_right_iff_isUnit hg₀).mp hdvd
  have hdeg : (X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) : ℝ[X]).natDegree = 2 := by
    compute_degree!
  exact two_ne_zero (hdeg.symm.trans (natDegree_eq_zero_of_isUnit hunit))

end TauCeti.NatPowAssoc
