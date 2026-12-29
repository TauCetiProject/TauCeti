/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.RingTheory.TensorProduct.GroupCompletion

import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Commutative rings as a reflective subcategory of commutative semirings

The forgetful functor from commutative rings to commutative semirings is fully faithful, since
semiring homomorphisms between rings preserve negation. It has a left adjoint, the group completion
`A ↦ ℤ ⊗[ℕ] A`, so commutative rings form a reflective subcategory of commutative semirings, and
the counit `ℤ ⊗[ℕ] R ⟶ R` is an isomorphism for every commutative ring `R`. In geometric terms,
`Spec` of the completion is the base change of an affine semiring scheme from `ℕ` to `ℤ`.

There is no right adjoint: `ℤ` is initial among commutative rings but not among commutative
semirings.

## Main definitions

* `CommRingCat.fullyFaithfulForget₂ToCommSemiRingCat`: the forgetful functor is fully faithful.
* `CommSemiRingCat.groupCompletion`: the functor `A ↦ ℤ ⊗[ℕ] A`.
* `CommSemiRingCat.groupCompletionAdj`: it is left adjoint to the forgetful functor. The resulting
  `Reflective` instance makes the counit an isomorphism.

## Main results

* `CommRingCat.not_isLeftAdjoint_forget₂_commSemiRingCat`: the forgetful functor from commutative
  rings to commutative semirings has no right adjoint.

## References

* J. Borger, J. Jun, *Facets of module theory over semirings*,
  [arXiv:2405.18645](https://arxiv.org/abs/2405.18645), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace CommRingCat

/-- The forgetful functor from commutative rings to commutative semirings is fully faithful. -/
def fullyFaithfulForget₂ToCommSemiRingCat :
    (forget₂ CommRingCat.{u} CommSemiRingCat.{u}).FullyFaithful where
  preimage f := ofHom f.hom

instance : (forget₂ CommRingCat.{u} CommSemiRingCat.{u}).Full :=
  fullyFaithfulForget₂ToCommSemiRingCat.full

end CommRingCat

namespace CommSemiRingCat

/-- **Group completion** of commutative semirings, the functor `A ↦ ℤ ⊗[ℕ] A` to commutative
rings. -/
@[expose, simps obj map]
def groupCompletion : CommSemiRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := .of (ℤ ⊗[ℕ] A)
  map f := CommRingCat.ofHom
    (Algebra.TensorProduct.map (.id ℕ ℤ) f.hom.toNatAlgHom).toRingHom
  map_id A := CommRingCat.hom_ext <| Algebra.TensorProduct.int_ringHom_ext fun a ↦ by simp
  map_comp f g := CommRingCat.hom_ext <| Algebra.TensorProduct.int_ringHom_ext fun a ↦ by simp

/-- **Group completion is left adjoint to the forgetful functor** from commutative rings to
commutative semirings. The unit is `a ↦ 1 ⊗ a` and the counit is `n ⊗ r ↦ n * r`. -/
def groupCompletionAdj : groupCompletion.{u} ⊣ forget₂ CommRingCat.{u} CommSemiRingCat.{u} :=
  .mkOfHomEquiv
    { homEquiv _ R :=
        { toFun g := ofHom ((Algebra.TensorProduct.intLift (R := R)).symm g.hom)
          invFun f := CommRingCat.ofHom (Algebra.TensorProduct.intLift (R := R) f.hom)
          left_inv g := CommRingCat.hom_ext <|
            (Algebra.TensorProduct.intLift (R := R)).apply_symm_apply g.hom
          right_inv f := hom_ext <|
            (Algebra.TensorProduct.intLift (R := R)).symm_apply_apply f.hom }
      homEquiv_naturality_left_symm {_ _ R} f g := CommRingCat.hom_ext <|
        Algebra.TensorProduct.intLift_comp (R := R) g.hom f.hom
      homEquiv_naturality_right f g := hom_ext <|
        Algebra.TensorProduct.intLift_symm_comp g.hom f.hom }

@[simp]
theorem groupCompletionAdj_unit_app_apply (A : CommSemiRingCat.{u}) (a : A) :
    Hom.hom (R := A) (S := (forget₂ CommRingCat CommSemiRingCat).obj (groupCompletion.obj A))
      (groupCompletionAdj.unit.app A) a = 1 ⊗ₜ[ℕ] a := by
  rw [groupCompletionAdj, Adjunction.mkOfHomEquiv_unit_app]
  -- What remains is `intLift.symm` applied to `(𝟙 _).hom`, which is the identity map by
  -- definition of the category structures.
  exact Algebra.TensorProduct.intLift_symm_apply (.id _) a

@[simp]
theorem groupCompletionAdj_counit_app_tmul (R : CommRingCat.{u}) (n : ℤ) (r : R) :
    CommRingCat.Hom.hom (S := R)
      (R := groupCompletion.obj ((forget₂ CommRingCat CommSemiRingCat).obj R))
      (groupCompletionAdj.counit.app R) (n ⊗ₜ[ℕ] r) = (n * r : R) := by
  rw [groupCompletionAdj, Adjunction.mkOfHomEquiv_counit_app]
  -- What remains is `intLift` applied to `(𝟙 _).hom`, which is the identity map by
  -- definition of the category structures.
  exact Algebra.TensorProduct.intLift_tmul (.id R) n r

/-- **Commutative rings are a reflective subcategory of commutative semirings**, with reflector the
group completion. -/
instance instReflectiveForget₂ : Reflective (forget₂ CommRingCat.{u} CommSemiRingCat.{u}) where
  L := groupCompletion
  adj := groupCompletionAdj

end CommSemiRingCat

/-- **The forgetful functor from commutative rings to commutative semirings has no right
adjoint.** -/
theorem CommRingCat.not_isLeftAdjoint_forget₂_commSemiRingCat :
    ¬ (forget₂ CommRingCat.{u} CommSemiRingCat.{u}).IsLeftAdjoint := by
  -- A right adjoint would send the semiring `ℕ` to a ring `R`, and the ring homomorphism `ℤ → R`
  -- would correspond to a semiring homomorphism `ℤ → ℕ`, which does not exist: `-1` has no image.
  intro h
  let f : ULift.{u} ℤ →+* ULift.{u} ℕ :=
    (((Adjunction.ofIsLeftAdjoint (forget₂ CommRingCat.{u} CommSemiRingCat.{u})).homEquiv
      (.of (ULift.{u} ℤ)) (.of (ULift.{u} ℕ))).symm (CommRingCat.isInitial.to _)).hom
  have h0 : f (-1) + f 1 = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have h1 := congrArg ULift.down h0
  simp at h1
