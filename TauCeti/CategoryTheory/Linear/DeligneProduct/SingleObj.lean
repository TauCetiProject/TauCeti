/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Basic
public import TauCeti.CategoryTheory.Preadditive.SingleObj

/-!
# Linear tensor products of one-object categories

The linear tensor product of the one-object categories of two algebras is the one-object
category of the tensor product algebra. The equivalence acts on morphisms by the canonical
identification of the tensor product of the two endomorphism modules with the underlying module
of the tensor product algebra.

The composition formula is the one in B. Mitchell, *Rings with several objects*,
Adv. Math. 8 (1972), §2, p. 13. In Mathlib's `SingleObj`, composition is `f ≫ g = g * f`
in both factors and in the target.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.LinearTensor

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

private theorem singleObj_homEquiv_comp {X Y Z : LinearTensor R (SingleObj A) (SingleObj B)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X Z (f ≫ g) = (homEquiv Y Z g : A ⊗[R] B) * homEquiv X Y f := by
  have h : (compₗ X Y Z : A ⊗[R] B →ₗ[R] A ⊗[R] B →ₗ[R] A ⊗[R] B) =
      (Algebra.TensorProduct.mul (R := R) (A := A) (B := B)).flip := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro c d
    simp only [compₗ, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
      Linear.comp_apply, Linear.leftComp_apply, SingleObj.comp_as_mul, LinearMap.flip_apply,
      Algebra.TensorProduct.mul_apply]
  -- The tensor algebra's multiplication is defined by this bilinear map.
  simp only [comp_def, homEquiv, LinearEquiv.refl_apply, h, LinearMap.flip_apply]
  rfl

private theorem singleObj_homEquiv_id (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    homEquiv X X (𝟙 X) = (1 : A ⊗[R] B) := by
  rcases X with ⟨X₁, X₂⟩
  rw [← tmul_id_id (k := R) X₁ X₂, homEquiv_tmul, SingleObj.id_as_one A X₁,
    SingleObj.id_as_one B X₂, Algebra.TensorProduct.one_def]

private def singleObjEndMulEquiv (P : LinearTensor R (SingleObj A) (SingleObj B)) :
    End P ≃* (A ⊗[R] B) where
  toEquiv := End.homEquiv.trans (homEquiv P P).toEquiv
  map_mul' f g := by
    simpa only [Equiv.toFun_as_coe, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
      End.homEquiv_apply, End.mul_asHom] using
      singleObj_homEquiv_comp g.asHom f.asHom

variable (R A B) in
/-- The `R`-linear equivalence between the tensor of the one-object categories of `A` and
`B` and the one-object category of their tensor product algebra. -/
noncomputable def singleObjEquiv :
    LinearTensor R (SingleObj A) (SingleObj B) ≌ SingleObj (A ⊗[R] B) where
  functor :=
    { obj _ := SingleObj.star _
      map {X Y} f := homEquiv X Y f
      map_id X := by
        rw [singleObj_homEquiv_id, SingleObj.id_as_one]
      map_comp f g := by
        rw [SingleObj.comp_as_mul, singleObj_homEquiv_comp] }
  inverse := SingleObj.functor
    (singleObjEndMulEquiv (R := R) ⟨SingleObj.star A, SingleObj.star B⟩).symm.toMonoidHom
  unitIso := by
    let P : LinearTensor R (SingleObj A) (SingleObj B) := ⟨SingleObj.star A, SingleObj.star B⟩
    have hP (X : LinearTensor R (SingleObj A) (SingleObj B)) : X = P := by
      rcases X with ⟨x, y⟩
      exact congrArg₂ LinearTensor.mk (Subsingleton.elim x _) (Subsingleton.elim y _)
    refine NatIso.ofComponents (fun X ↦ eqToIso (hP X)) ?_
    intro X Y f
    obtain rfl := hP X
    obtain rfl := hP Y
    simp only [eqToIso.hom, eqToHom_refl]
    -- Display the composite map so the linear equivalence inverse law applies.
    change f ≫ 𝟙 P = 𝟙 P ≫ (homEquiv P P).symm (homEquiv P P f)
    simp only [Category.comp_id, Category.id_comp, LinearEquiv.symm_apply_apply]
  counitIso := NatIso.ofComponents (fun X ↦ eqToIso (Subsingleton.elim _ X)) fun {X Y} f ↦ by
    obtain rfl : X = SingleObj.star (A ⊗[R] B) := Subsingleton.elim _ _
    obtain rfl : Y = SingleObj.star (A ⊗[R] B) := Subsingleton.elim _ _
    simp only [eqToIso.hom, eqToHom_refl]
    let P : LinearTensor R (SingleObj A) (SingleObj B) := ⟨SingleObj.star A, SingleObj.star B⟩
    -- Reduce the composite map so the inverse law sees both applications at `P`.
    change homEquiv P P ((homEquiv P P).symm f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    simp only [Category.comp_id, Category.id_comp, LinearEquiv.apply_symm_apply]

/-- The forward comparison sends every object to the unique object of the tensor product algebra. -/
@[simp]
theorem singleObjEquiv_functor_obj (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).functor.obj X = SingleObj.star (A ⊗[R] B) := (rfl)

/-- The inverse comparison sends the unique object to the pair of the two unique objects. -/
@[simp]
theorem singleObjEquiv_inverse_obj (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).inverse.obj X = ⟨SingleObj.star A, SingleObj.star B⟩ := (rfl)

/-- At each object, the unit transports to the pair of the two unique objects. -/
@[simp]
theorem singleObjEquiv_unitIso_hom_app (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).unitIso.hom.app X =
      eqToHom ((congrArg₂ (LinearTensor.mk (k := R)) (Subsingleton.elim X.fst _)
        (Subsingleton.elim X.snd _)).trans (singleObjEquiv_inverse_obj _).symm) := (rfl)

/-- At each object, the inverse of the unit transports back from the pair of unique objects. -/
@[simp]
theorem singleObjEquiv_unitIso_inv_app (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).unitIso.inv.app X =
      eqToHom (((congrArg₂ (LinearTensor.mk (k := R)) (Subsingleton.elim X.fst _)
        (Subsingleton.elim X.snd _)).trans (singleObjEquiv_inverse_obj _).symm).symm) := (rfl)

/-- At each object, the counit is transport along the equality of the target objects. -/
@[simp]
theorem singleObjEquiv_counitIso_hom_app (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).counitIso.hom.app X = eqToHom (Subsingleton.elim _ _) := (rfl)

/-- At each object, the inverse of the counit is transport along the reverse equality. -/
@[simp]
theorem singleObjEquiv_counitIso_inv_app (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).counitIso.inv.app X = eqToHom (Subsingleton.elim _ _) := (rfl)

/-- The forward comparison sends a morphism to the underlying element of the tensor product. -/
theorem singleObjEquiv_functor_map {X Y : LinearTensor R (SingleObj A) (SingleObj B)} (f : X ⟶ Y) :
    (singleObjEquiv R A B).functor.map f = homEquiv X Y f := (rfl)

/-- The inverse comparison views an element of the tensor product as a morphism of the pair. -/
theorem singleObjEquiv_inverse_map {X Y : SingleObj (A ⊗[R] B)} (f : X ⟶ Y) :
    (singleObjEquiv R A B).inverse.map f = (homEquiv _ _).symm f := (rfl)

/-- The forward comparison sends a pure tensor of morphisms to the pure tensor in the algebra. -/
@[simp]
theorem singleObjEquiv_functor_map_tmul {X X' : SingleObj A} {Y Y' : SingleObj B}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    (singleObjEquiv R A B).functor.map (tmul a b) = a ⊗ₜ[R] b := by
  rw [singleObjEquiv_functor_map, homEquiv_tmul]

/-- The inverse comparison sends a pure tensor in the algebra to the pure tensor of morphisms. -/
@[simp]
theorem singleObjEquiv_inverse_map_tmul {X Y : SingleObj (A ⊗[R] B)} (a : A) (b : B) :
    (singleObjEquiv R A B).inverse.map (X := X) (Y := Y) (a ⊗ₜ[R] b) =
      tmul (X := SingleObj.star A) (X' := SingleObj.star A)
        (Y := SingleObj.star B) (Y' := SingleObj.star B) a b := by
  rw [singleObjEquiv_inverse_map, homEquiv_symm_tmul]

/-- The forward comparison is additive on morphisms. -/
instance singleObjEquiv_additive : (singleObjEquiv R A B).functor.Additive where
  map_add {_ _ f g} := (homEquiv _ _).map_add f g

/-- The forward comparison preserves the scalar action on morphisms. -/
instance singleObjEquiv_linear : (singleObjEquiv R A B).functor.Linear R where
  map_smul f r := (homEquiv _ _).map_smul r f

end TauCeti.LinearTensor
