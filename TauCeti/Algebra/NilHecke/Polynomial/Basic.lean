/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.NilHecke.Basic
public import TauCeti.RingTheory.MvPolynomial.Demazure.Basic
public import Mathlib.Algebra.Algebra.Tower
public import TauCeti.Algebra.MvPolynomial.AevalOfCommute
public import TauCeti.RingTheory.MvPolynomial.OrderedEval

import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The polynomial representation of the nilHecke algebra

The presented nilHecke algebra acts on multivariate polynomials: dots multiply by variables
and crossings act by Demazure divided differences. Both operators are linear over symmetric
polynomials, so `NilHeckeAlgebra.polynomialRepresentation` takes values in their endomorphism
algebra. This is the map used in the matrix-algebra description of the nilHecke algebra.

The dot generators give an injective map `NilHeckeAlgebra.polynomialMap` from the polynomial
ring into the presented algebra. Its composite with the representation is multiplication by
the original polynomial. These constructions work over every commutative ring, including the
zero ring, and for every number of strands.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.2, for the nilHecke polynomial representation and its symmetric-polynomial linearity.
-/

public section

noncomputable section

namespace TauCeti.NilHeckeAlgebra

open MvPolynomial

variable (R : Type*) [CommRing R] (n : ℕ)

private theorem polynomialRelations :
    Relations
      (fun i : Fin n ↦ LinearMap.mulLeft (symmetricSubalgebra (Fin n) R) (X i))
      (fun r : Fin (n - 1) ↦
        demazureSymmetric R (i := (⟨r, by omega⟩ : Fin n))
          (j := ⟨r + 1, by omega⟩) (mt Fin.mk.inj (by omega))) where
  dots i j := by
    ext1 f
    simp [mul_left_comm]
  square r := by
    ext1 f
    simp
  distant {r s} hrs := by
    ext1 f
    simp only [mul_apply_eq_comp, demazureSymmetric_apply]
    exact DFunLike.congr_fun (demazure_comm
      (i := (⟨r, by omega⟩ : Fin n)) (j := ⟨r + 1, by omega⟩)
      (k := ⟨s, by omega⟩) (l := ⟨s + 1, by omega⟩) (by simp) (by simp)
      (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega))).eq f
  braid {r s} hrs := by
    have hs : (⟨s, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ := Fin.ext (by simpa using hrs.symm)
    ext1 f
    simp only [mul_apply_eq_comp, demazureSymmetric_apply, hs]
    exact DFunLike.congr_fun (demazure_braid
      (i := (⟨r, by omega⟩ : Fin n)) (j := ⟨r + 1, by omega⟩)
      (k := ⟨s + 1, by omega⟩) (by simp)
      (mt Fin.mk.inj (by omega))
      (mt Fin.mk.inj (by omega))) f
  commute_d_x r i h₀ h₁ := by
    ext1 f
    simpa using demazure_X_mul_of_ne (R := R)
      (i := (⟨r, by omega⟩ : Fin n)) (j := ⟨r + 1, by omega⟩) (by simp)
      (by intro h; exact h₀ (congrArg Fin.val h))
      (by intro h; exact h₁ (congrArg Fin.val h)) f
  x_mul_d r := by
    ext1 f
    simp only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self,
      LinearMap.mulLeft_apply, demazureSymmetric_apply, demazure_X_right_mul]
    abel
  d_mul_x r := by
    ext1 f
    simp [demazure_X_left_mul, add_comm]

/-- The polynomial representation, with values in endomorphisms over symmetric polynomials.
Dots act by multiplication and crossings by the positive Demazure divided difference. -/
def polynomialRepresentation : NilHeckeAlgebra R n →ₐ[R]
    Module.End (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) :=
  lift _ _ (polynomialRelations R n)

/-- A dot acts by multiplication by its variable. -/
@[simp]
theorem polynomialRepresentation_x (i : Fin n) :
    polynomialRepresentation R n (x i) =
      LinearMap.mulLeft (symmetricSubalgebra (Fin n) R) (X i) :=
  lift_x _ i

/-- A crossing acts by the divided difference in its two adjacent variables. -/
@[simp]
theorem polynomialRepresentation_d (r : Fin (n - 1)) :
    polynomialRepresentation R n (d r) =
      demazureSymmetric R (i := (⟨r, by omega⟩ : Fin n))
        (j := ⟨r + 1, by omega⟩) (mt Fin.mk.inj (by omega)) :=
  lift_d _ r

/-- The polynomial module of the presented nilHecke algebra. -/
instance : Module (NilHeckeAlgebra R n) (MvPolynomial (Fin n) R) :=
  Module.compHom _ (polynomialRepresentation R n).toRingHom

/-- Scalar multiplication by a nilHecke element is its polynomial operator. -/
@[simp]
theorem smul_eq_polynomialRepresentation (a : NilHeckeAlgebra R n)
    (p : MvPolynomial (Fin n) R) : a • p = polynomialRepresentation R n a p := (rfl)

/-- The nilHecke action agrees with the coefficient-ring action on scalars. -/
instance : IsScalarTower R (NilHeckeAlgebra R n) (MvPolynomial (Fin n) R) :=
  IsScalarTower.of_algebraMap_smul fun r p ↦ by
    simp [Algebra.algebraMap_eq_smul_one]

/-- NilHecke operators commute with scalar multiplication by symmetric polynomials. -/
instance : SMulCommClass (NilHeckeAlgebra R n) (symmetricSubalgebra (Fin n) R)
    (MvPolynomial (Fin n) R) where
  smul_comm a s p := by
    simpa only [smul_eq_polynomialRepresentation] using
      (polynomialRepresentation R n a).map_smul s p

/-- Evaluation at the commuting dot generators inside the presented nilHecke algebra. -/
def polynomialMap : MvPolynomial (Fin n) R →ₐ[R] NilHeckeAlgebra R n :=
  aevalOfCommute x commute_x

/-- Evaluation at dots sends each polynomial variable to the corresponding dot. -/
@[simp]
theorem polynomialMap_X (i : Fin n) : polynomialMap R n (X i) = x i := by
  simp [polynomialMap]

/-- Evaluation at dots is the ordered evaluation at the dots. -/
theorem polynomialMap_eq_orderedProdEval (p : MvPolynomial (Fin n) R) :
    polynomialMap R n p = orderedProdEval x p := by
  conv_lhs => rw [← aeval_X_left_apply p, ← orderedProdEval_eq_aeval, AlgHom.map_orderedProdEval]
  simp only [Function.comp_def, polynomialMap_X]

/-- Composing dot evaluation with the polynomial representation gives the regular
multiplication action of the polynomial ring. -/
theorem polynomialRepresentation_comp_polynomialMap :
    (polynomialRepresentation R n).comp (polynomialMap R n) =
      Algebra.lsmul R (symmetricSubalgebra (Fin n) R) (MvPolynomial (Fin n) R) := by
  apply MvPolynomial.algHom_ext
  intro i
  ext1 f
  simp [Algebra.lsmul_apply, smul_eq_mul]

/-- A polynomial in dots acts by multiplication by that polynomial. -/
@[simp]
theorem polynomialRepresentation_polynomialMap_apply (p : MvPolynomial (Fin n) R)
    (f : MvPolynomial (Fin n) R) :
    polynomialRepresentation R n (polynomialMap R n p) f = p * f := by
  exact DFunLike.congr_fun
    (DFunLike.congr_fun (polynomialRepresentation_comp_polynomialMap R n) p) f

/-- The dot-polynomial subalgebra embeds in the presented nilHecke algebra. -/
theorem polynomialMap_injective : Function.Injective (polynomialMap R n) := by
  intro p q h
  have := congrArg (fun a ↦ polynomialRepresentation R n a 1) h
  simpa using this

/-- The image of dot evaluation is exactly the subalgebra generated by the dots. -/
theorem range_polynomialMap :
    (polynomialMap R n).range = Algebra.adjoin R (Set.range (x (R := R) (n := n))) := by
  have hx : x (R := R) (n := n) = polynomialMap R n ∘ X := by
    funext i
    simp
  rw [hx, Set.range_comp,
    Algebra.adjoin_image_eq_range _ MvPolynomial.adjoin_range_X]

variable {R n}

/-- Dot evaluation makes the nilHecke algebra a left module over the polynomial ring. -/
instance polynomialDotModule : Module (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
  Module.compHom (NilHeckeAlgebra R n) (polynomialMap R n).toRingHom

/-- Polynomial scalars act by left multiplication by their dot evaluations. -/
theorem polynomial_smul_def (p : MvPolynomial (Fin n) R) (a : NilHeckeAlgebra R n) :
    p • a = polynomialMap R n p * a := (rfl)

/-- The dot-polynomial action extends the original coefficient-ring action. -/
instance polynomial_isScalarTower :
    IsScalarTower R (MvPolynomial (Fin n) R) (NilHeckeAlgebra R n) :=
  IsScalarTower.of_algebraMap_smul fun r a => by
    simp [polynomial_smul_def, Algebra.smul_def]

/-- The presented nilHecke algebra over a nonzero ring is nonzero. -/
instance [Nontrivial R] : Nontrivial (NilHeckeAlgebra R n) :=
  Function.Injective.nontrivial (polynomialMap_injective R n)

end TauCeti.NilHeckeAlgebra
