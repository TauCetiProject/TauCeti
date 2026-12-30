/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.Reflective
public import TauCeti.RingTheory.TensorProduct.GroupCompletion

/-!
# Commutative groups as a reflective and coreflective subcategory of commutative monoids

The forgetful functor from commutative groups to commutative monoids, in additive notation, is fully
faithful and has adjoints on both sides. The left adjoint is the group completion `M ↦ ℤ ⊗[ℕ] M`.
The right adjoint sends `M` to its group of additive units `AddUnits M`, which is the group of
additive maps `ℤ → M` by `AddUnits.intHomEquiv`. So commutative groups form a subcategory of
commutative monoids that is both reflective and coreflective.

The multiplicative form of the right adjoint is Mathlib's `CommGrpCat.forget₂CommMonAdj`.

## Main definitions

* `AddCommGrpCat.fullyFaithfulForget₂ToAddCommMonCat`: the forgetful functor is fully faithful.
* `AddCommMonCat.groupCompletion`, `AddCommMonCat.groupCompletionAdj`: the left adjoint
  `M ↦ ℤ ⊗[ℕ] M`.
* `AddCommMonCat.addUnits`, `AddCommGrpCat.forget₂AddCommMonAdj`: the right adjoint
  `M ↦ AddUnits M`.

## References

* J. Borger, J. Jun, *Facets of module theory over semirings*,
  [arXiv:2405.18645](https://arxiv.org/abs/2405.18645), §2.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AddCommGrpCat

/-- The forgetful functor from commutative groups to commutative monoids is fully faithful. -/
def fullyFaithfulForget₂ToAddCommMonCat :
    (forget₂ AddCommGrpCat.{u} AddCommMonCat.{u}).FullyFaithful where
  preimage f := ofHom f.hom

instance : (forget₂ AddCommGrpCat.{u} AddCommMonCat.{u}).Full :=
  fullyFaithfulForget₂ToAddCommMonCat.full

end AddCommGrpCat

namespace AddCommMonCat

/-- **Group completion** of commutative monoids, the functor `M ↦ ℤ ⊗[ℕ] M` to commutative
groups. -/
@[expose, simps obj map]
def groupCompletion : AddCommMonCat.{u} ⥤ AddCommGrpCat.{u} where
  obj M := .of (ℤ ⊗[ℕ] M)
  map f := AddCommGrpCat.ofHom (f.hom.toNatLinearMap.lTensor ℤ).toAddMonoidHom
  map_id M := AddCommGrpCat.hom_ext <| TensorProduct.int_addHom_ext fun m ↦ by simp
  map_comp f g := AddCommGrpCat.hom_ext <| TensorProduct.int_addHom_ext fun m ↦ by simp

/-- **Group completion is left adjoint to the forgetful functor** from commutative groups to
commutative monoids. The unit is `m ↦ 1 ⊗ m` and the counit is `n ⊗ x ↦ n • x`. -/
def groupCompletionAdj :
    groupCompletion.{u} ⊣ forget₂ AddCommGrpCat.{u} AddCommMonCat.{u} :=
  .mkOfHomEquiv
    { homEquiv _ G :=
        { toFun g := ofHom ((TensorProduct.intLift (G := G)).symm g.hom)
          invFun f := AddCommGrpCat.ofHom (TensorProduct.intLift (G := G) f.hom)
          left_inv g := AddCommGrpCat.hom_ext <|
            (TensorProduct.intLift (G := G)).apply_symm_apply g.hom
          right_inv f := hom_ext <|
            (TensorProduct.intLift (G := G)).symm_apply_apply f.hom }
      homEquiv_naturality_left_symm {_ _ G} f g := AddCommGrpCat.hom_ext <|
        TensorProduct.intLift_comp (G := G) g.hom f.hom
      homEquiv_naturality_right f g := hom_ext <|
        TensorProduct.intLift_symm_comp g.hom f.hom }

@[simp]
theorem groupCompletionAdj_unit_app_apply (M : AddCommMonCat.{u}) (m : M) :
    Hom.hom (X := M) (Y := (forget₂ AddCommGrpCat AddCommMonCat).obj (groupCompletion.obj M))
      (groupCompletionAdj.unit.app M) m = 1 ⊗ₜ[ℕ] m := by
  rw [groupCompletionAdj, Adjunction.mkOfHomEquiv_unit_app]
  -- What remains is `intLift.symm` applied to `(𝟙 _).hom`, which is the identity map by
  -- definition of the category structures.
  exact TensorProduct.intLift_symm_apply (.id _) m

@[simp]
theorem groupCompletionAdj_counit_app_tmul (G : AddCommGrpCat.{u}) (n : ℤ) (x : G) :
    AddCommGrpCat.Hom.hom (Y := G)
      (X := groupCompletion.obj ((forget₂ AddCommGrpCat AddCommMonCat).obj G))
      (groupCompletionAdj.counit.app G) (n ⊗ₜ[ℕ] x) = n • x := by
  rw [groupCompletionAdj, Adjunction.mkOfHomEquiv_counit_app]
  -- What remains is `intLift` applied to `(𝟙 _).hom`, which is the identity map by
  -- definition of the category structures.
  exact TensorProduct.intLift_tmul (.id G) n x

/-- **Commutative groups are a reflective subcategory of commutative monoids**, with reflector the
group completion. -/
instance instReflectiveForget₂ : Reflective (forget₂ AddCommGrpCat.{u} AddCommMonCat.{u}) where
  L := groupCompletion
  adj := groupCompletionAdj

/-- The functor taking a commutative monoid to its group of additive units. -/
@[expose, simps obj map]
def addUnits : AddCommMonCat.{u} ⥤ AddCommGrpCat.{u} where
  obj M := .of (AddUnits M)
  map f := AddCommGrpCat.ofHom (AddUnits.map f.hom)

end AddCommMonCat

namespace AddCommGrpCat

/-- **The group of additive units is right adjoint to the forgetful functor** from commutative
groups to commutative monoids. -/
def forget₂AddCommMonAdj :
    forget₂ AddCommGrpCat.{u} AddCommMonCat.{u} ⊣ AddCommMonCat.addUnits.{u} :=
  .mkOfUnitCounit
    { unit :=
        { app _ := ofHom toAddUnits.toAddMonoidHom
          naturality _ _ _ := AddCommGrpCat.ext fun _ ↦ AddUnits.ext rfl }
      counit :=
        { app M := AddCommMonCat.ofHom (AddUnits.coeHom M)
          naturality _ _ _ := AddCommMonCat.ext fun _ ↦ rfl }
      left_triangle := NatTrans.ext <| funext fun _ ↦ AddCommMonCat.ext fun _ ↦ rfl
      right_triangle := NatTrans.ext <| funext fun _ ↦ AddCommGrpCat.ext fun _ ↦ AddUnits.ext rfl }

@[simp]
theorem val_forget₂AddCommMonAdj_unit_app_apply (G : AddCommGrpCat.{u}) (x : G) :
    (Hom.hom (X := G)
      (Y := AddCommMonCat.addUnits.obj ((forget₂ AddCommGrpCat AddCommMonCat).obj G))
      (forget₂AddCommMonAdj.unit.app G) x : AddUnits G).val = x :=
  (rfl)

@[simp]
theorem forget₂AddCommMonAdj_counit_app_apply (M : AddCommMonCat.{u}) (x : AddUnits M) :
    AddCommMonCat.Hom.hom (Y := M)
      (X := (forget₂ AddCommGrpCat AddCommMonCat).obj (AddCommMonCat.addUnits.obj M))
      (forget₂AddCommMonAdj.counit.app M) x = x.val :=
  (rfl)

/-- **Commutative groups are a coreflective subcategory of commutative monoids**, with coreflector
the group of additive units. -/
instance instCoreflectiveForget₂ : Coreflective (forget₂ AddCommGrpCat.{u} AddCommMonCat.{u}) where
  R := AddCommMonCat.addUnits
  adj := forget₂AddCommMonAdj

end AddCommGrpCat
