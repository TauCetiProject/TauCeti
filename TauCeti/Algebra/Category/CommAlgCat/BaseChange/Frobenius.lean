/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange
import TauCeti.Algebra.CharP.Lemmas

/-!
# Frobenius base change of commutative algebras

The Frobenius twist of an algebra over a ring of prime characteristic is its extension of
scalars along the Frobenius of the base. Relative Frobenius is the natural map from this twist
to the original algebra, obtained by linearizing the power map. On polynomial algebras the
twist is again polynomial over the new base, and relative Frobenius sends each variable to
its `p`-th power.

## References

* B. Bhatt, *p-adic derived de Rham cohomology*, Notation 3.1.
-/

public noncomputable section

open CategoryTheory

open scoped TensorProduct

universe u v

namespace CommAlgCat

variable (A : Type u) [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- Extension of scalars along the Frobenius of `A`. -/
noncomputable abbrev frobeniusTwist : CommAlgCat.{v} A ⥤ CommAlgCat.{max u v} A :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  extendScalars A A

/-- A pure tensor in the Frobenius twist, with the new scalar on the left. -/
noncomputable abbrev frobeniusTwistTmul (B : CommAlgCat.{v} A) (a : A) (b : B) :
    (frobeniusTwist A p).obj B :=
  @TensorProduct.tmul A _ A B _ _ (frobenius A p).toAlgebra.toModule _ a b

variable {A}

/-- The Frobenius power map as a morphism to the algebra with restricted scalars. -/
private def frobeniusToRestrict (B : CommAlgCat.{v} A) :
    B ⟶ restrictScalarsObj (frobenius A p) B := by
  let C := restrictScalarsObj (frobenius A p) B
  let F : B →+* C :=
    { toFun := fun b ↦ b ^ p
      map_one' := one_pow _
      map_mul' := fun x y ↦ mul_pow x y _
      map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
      map_add' := fun x y ↦ TauCeti.add_pow_eq_pow_add_pow_of_natCast_mul_eq_zero
        Fact.out (by simp [← map_natCast (algebraMap A B) p, CharP.cast_eq_zero]) }
  have h (a : A) : F (@algebraMap A B _ _ B.algebra a) = @algebraMap A C _ _ C.algebra a :=
    (map_pow (algebraMap A B) a p).symm.trans
      (algebraMap_restrictScalarsObj (frobenius A p) B a).symm
  exact @ofHom A _ B C _ B.algebra _ C.algebra
    (@AlgHom.mk A B C _ _ _ B.algebra C.algebra F h fun a b ↦ by
      rw [@Algebra.smul_def A B _ _ B.algebra, @Algebra.smul_def A C _ _ C.algebra]
      exact (F.map_mul _ _).trans (congrArg (· * F b) (h a)))

/-- Relative Frobenius on an ordinary commutative algebra, as a map of algebras over the new
base. -/
def relativeFrobenius (B : CommAlgCat.{max u v} A) :
    (frobeniusTwist A p).obj B ⟶ B :=
  (@extendScalarsHomEquiv A A _ _ (frobenius A p).toAlgebra B B).symm (frobeniusToRestrict p B)

/-- Relative Frobenius sends `a ⊗ b` to `a • b ^ p`. -/
@[simp] theorem relativeFrobenius_tmul (B : CommAlgCat.{max u v} A) (a : A) (b : B) :
    (B.relativeFrobenius p).hom (frobeniusTwistTmul A p B a b) = a • b ^ p := by
  exact @extendScalarsHomEquiv_symm_tmul A A _ _ (frobenius A p).toAlgebra
    B B (frobeniusToRestrict p B) a b

variable (A)

/-- Relative Frobenius is natural in the algebra. -/
def relativeFrobeniusNatTrans : frobeniusTwist.{u, max u v} A p ⟶ 𝟭 _ where
  app B := B.relativeFrobenius p
  naturality B C f := by
    apply hom_ext
    rw [hom_comp, hom_comp, Functor.id_map]
    let T := (frobeniusTwist A p).obj B
    refine @AlgHom.ext A T C _ _ _ T.algebra C.algebra _ _ (fun t ↦ ?_)
    refine @TensorProduct.inductionOn A _ A B _ _ (frobenius A p).toAlgebra.toModule _
      (fun x ↦ (C.relativeFrobenius p).hom (((frobeniusTwist A p).map f).hom x) =
        f.hom ((B.relativeFrobenius p).hom x)) t ?_ ?_
    · intro a b
      simp only [ConcreteCategory.hom_ofHom, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
        id_eq]
      rw [relativeFrobenius_tmul, relativeFrobenius_tmul, map_smul, map_pow]
    · intro x y hx hy
      simp only [map_add, hx, hy]

/-- The component of relative Frobenius at an algebra is its relative Frobenius map. -/
@[simp] theorem relativeFrobeniusNatTrans_app (B : CommAlgCat.{max u v} A) :
    (relativeFrobeniusNatTrans A p).app B = B.relativeFrobenius p :=
  (rfl)

/-- The Frobenius twist of a polynomial algebra is polynomial on the same variables. -/
def frobeniusTwistMvPolynomialIso (σ : Type v) :
    (frobeniusTwist A p).obj (of A (MvPolynomial σ A)) ≅ of A (MvPolynomial σ A) :=
  letI : Algebra A A := (frobenius A p).toAlgebra
  isoMk (MvPolynomial.algebraTensorAlgEquiv A A)

/-- The forward map applies Frobenius to the coefficients of the polynomial. -/
@[simp] theorem frobeniusTwistMvPolynomialIso_hom_tmul (σ : Type v) (a : A)
    (f : MvPolynomial σ A) :
    (frobeniusTwistMvPolynomialIso A p σ).hom.hom
      (frobeniusTwistTmul A p (of A (MvPolynomial σ A)) a f) =
        a • MvPolynomial.map (frobenius A p) f := by
  exact @MvPolynomial.algebraTensorAlgEquiv_tmul A _ σ A _ (frobenius A p).toAlgebra a f

/-- A variable in the polynomial algebra over the new base comes from the same variable in
the second tensor factor. -/
@[simp] theorem frobeniusTwistMvPolynomialIso_inv_X (σ : Type v) (i : σ) :
    (frobeniusTwistMvPolynomialIso A p σ).inv.hom (MvPolynomial.X i) =
      frobeniusTwistTmul A p (of A (MvPolynomial σ A)) 1 (MvPolynomial.X i) := by
  exact @MvPolynomial.algebraTensorAlgEquiv_symm_X A _ σ A _ (frobenius A p).toAlgebra i

/-- Relative Frobenius raises each polynomial coordinate to its `p`-th power. -/
theorem relativeFrobenius_frobeniusTwistMvPolynomialIso_inv_X (σ : Type v) (i : σ) :
    ((of A (MvPolynomial σ A)).relativeFrobenius p).hom
      ((frobeniusTwistMvPolynomialIso A p σ).inv.hom (MvPolynomial.X i)) =
        MvPolynomial.X i ^ p := by
  rw [frobeniusTwistMvPolynomialIso_inv_X, relativeFrobenius_tmul, one_smul]

end CommAlgCat
