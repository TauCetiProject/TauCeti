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

The modules over `SingleObj Aᵐᵒᵖ ⊗_R (SingleObj Bᵐᵒᵖ)ᵒᵖ` are the `R`-central `(A, B)`-bimodules.
This category is equivalent to the one-object category of `(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ`
(`TauCeti.LinearTensor.singleObjMulOppositeEquiv`), whose modules are the left
`A ⊗[R] Bᵐᵒᵖ`-modules; the pure tensor of `a : Aᵐᵒᵖ` and `b` corresponds to
`op (unop a ⊗ₜ unop b)`.
-/

public section

open CategoryTheory TensorProduct

namespace TauCeti.LinearTensor

variable {R A B : Type*} [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]

private theorem singleObj_homEquiv_comp {X Y Z : LinearTensor R (SingleObj A) (SingleObj B)}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv X Z (f ≫ g) = (homEquiv Y Z g : A ⊗[R] B) * homEquiv X Y f := by
  rcases X with ⟨⟨⟩, ⟨⟩⟩
  rcases Y with ⟨⟨⟩, ⟨⟩⟩
  rcases Z with ⟨⟨⟩, ⟨⟩⟩
  induction f using hom_induction_on with
  | add f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf', mul_add]
  | tmul a b =>
    induction g using hom_induction_on with
    | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg', add_mul]
    | tmul c d =>
      rw [tmul_comp_tmul, homEquiv_tmul, homEquiv_tmul, homEquiv_tmul, SingleObj.comp_as_mul,
        SingleObj.comp_as_mul, Algebra.TensorProduct.tmul_mul_tmul]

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

private theorem singleObjEndMulEquiv_symm_asHom (P : LinearTensor R (SingleObj A) (SingleObj B))
    (a : A ⊗[R] B) :
    ((singleObjEndMulEquiv P).symm a).asHom = (homEquiv P P).symm a :=
  rfl

omit [CommSemiring R] [Ring A] [Ring B] [Algebra R A] [Algebra R B] in
/-- Every object is the pair of the unique objects of the two factors. -/
private theorem singleObj_eq_star (P : LinearTensor R (SingleObj A) (SingleObj B)) :
    P = ⟨SingleObj.star A, SingleObj.star B⟩ := by
  rcases P with ⟨X, Y⟩
  congr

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
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
    obtain rfl := singleObj_eq_star X
    obtain rfl := singleObj_eq_star Y
    simp [singleObjEndMulEquiv_symm_asHom]
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun {X Y} f ↦ by
    obtain rfl : X = SingleObj.star _ := Subsingleton.elim _ _
    obtain rfl : Y = SingleObj.star _ := Subsingleton.elim _ _
    simp [singleObjEndMulEquiv_symm_asHom]
  functor_unitIso_comp X := by
    obtain rfl := singleObj_eq_star X
    simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, Category.comp_id]
    dsimp only [Functor.comp_obj, SingleObj.functor_obj]
    rw [singleObj_homEquiv_id, SingleObj.id_as_one]

/-- The forward comparison sends every object to the unique object of the tensor product algebra. -/
@[simp]
theorem singleObjEquiv_functor_obj (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).functor.obj X = SingleObj.star (A ⊗[R] B) := (rfl)

/-- The inverse comparison sends the unique object to the pair of the two unique objects. -/
@[simp]
theorem singleObjEquiv_inverse_obj (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).inverse.obj X = ⟨SingleObj.star A, SingleObj.star B⟩ := by
  simp [singleObjEquiv]

/-- The unit component is the identity of the pair. -/
@[simp]
theorem singleObjEquiv_unitIso_hom_app (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).unitIso.hom.app X = 𝟙 X := (rfl)

/-- The inverse unit component is the identity of the pair. -/
@[simp]
theorem singleObjEquiv_unitIso_inv_app (X : LinearTensor R (SingleObj A) (SingleObj B)) :
    (singleObjEquiv R A B).unitIso.inv.app X = 𝟙 X := (rfl)

/-- The counit component is the identity of the unique target object. -/
@[simp]
theorem singleObjEquiv_counitIso_hom_app (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).counitIso.hom.app X = 𝟙 X := (rfl)

/-- The inverse counit component is the identity of the unique target object. -/
@[simp]
theorem singleObjEquiv_counitIso_inv_app (X : SingleObj (A ⊗[R] B)) :
    (singleObjEquiv R A B).counitIso.inv.app X = 𝟙 X := (rfl)

/-- The forward comparison sends a morphism to the underlying element of the tensor product. -/
theorem singleObjEquiv_functor_map {X Y : LinearTensor R (SingleObj A) (SingleObj B)} (f : X ⟶ Y) :
    (singleObjEquiv R A B).functor.map f = homEquiv X Y f := (rfl)

/-- The inverse comparison views an element of the tensor product as a morphism of the pair. -/
theorem singleObjEquiv_inverse_map {X Y : SingleObj (A ⊗[R] B)} (f : X ⟶ Y) :
    (singleObjEquiv R A B).inverse.map f = (homEquiv _ _).symm f := by
  simp [singleObjEquiv, singleObjEndMulEquiv_symm_asHom]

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

/-! ### The one-object category of bimodules -/

section MulOpposite

open Opposite

/-- The morphisms of the opposite of `SingleObj Bᵐᵒᵖ` are the elements of `Bᵐᵒᵖ`. -/
private def opHomLinearEquiv (X Y : (SingleObj Bᵐᵒᵖ)ᵒᵖ) : (X ⟶ Y) ≃ₗ[R] Bᵐᵒᵖ where
  toFun g := g.unop
  invFun b := Quiver.Hom.op b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable (R A B) in
/-- The morphisms of `SingleObj Aᵐᵒᵖ ⊗_R (SingleObj Bᵐᵒᵖ)ᵒᵖ` are the elements of
`(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ`: the pure tensor of `a : Aᵐᵒᵖ` and `b` corresponds to
`op (unop a ⊗ₜ unop b)`. -/
def singleObjMulOppositeHomEquiv (X Y : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ) :
    (X ⟶ Y) ≃ₗ[R] (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ :=
  (homEquiv X Y).trans <| (TensorProduct.congr (MulOpposite.opLinearEquiv R).symm
    (opHomLinearEquiv X.snd Y.snd)).trans (MulOpposite.opLinearEquiv R)

/-- `singleObjMulOppositeHomEquiv` sends the pure tensor of `a` and `b` to
`op (unop a ⊗ₜ unop b)`. -/
@[simp]
theorem singleObjMulOppositeHomEquiv_tmul {X X' : SingleObj Aᵐᵒᵖ} {Y Y' : (SingleObj Bᵐᵒᵖ)ᵒᵖ}
    (a : X ⟶ X') (b : Y ⟶ Y') :
    singleObjMulOppositeHomEquiv R A B _ _ (tmul a b) =
      MulOpposite.op (MulOpposite.unop (α := A) a ⊗ₜ[R] (b.unop : Bᵐᵒᵖ)) :=
  (rfl)

/-- The inverse of `singleObjMulOppositeHomEquiv` sends `op (a ⊗ₜ b)` to the pure tensor of
`op a` and `b`. -/
@[simp]
theorem singleObjMulOppositeHomEquiv_symm_op_tmul
    (X Y : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ) (a : A) (b : Bᵐᵒᵖ) :
    (singleObjMulOppositeHomEquiv R A B X Y).symm (MulOpposite.op (a ⊗ₜ[R] b)) =
      tmul (X := X.fst) (X' := Y.fst) (Y := X.snd) (Y' := Y.snd) (MulOpposite.op a)
        (Quiver.Hom.op (X := Y.snd.unop) (Y := X.snd.unop) b) :=
  (rfl)

/-- `singleObjMulOppositeHomEquiv` turns composition into multiplication in the reverse order,
matching composition in `SingleObj`. -/
theorem singleObjMulOppositeHomEquiv_comp
    {X Y Z : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singleObjMulOppositeHomEquiv R A B X Z (f ≫ g) =
      singleObjMulOppositeHomEquiv R A B Y Z g * singleObjMulOppositeHomEquiv R A B X Y f := by
  rcases X with ⟨⟨⟩, ⟨⟨⟩⟩⟩
  rcases Y with ⟨⟨⟩, ⟨⟨⟩⟩⟩
  rcases Z with ⟨⟨⟩, ⟨⟨⟩⟩⟩
  induction f using hom_induction_on with
  | add f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf', mul_add]
  | tmul a b =>
    induction g using hom_induction_on with
    | add g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg', add_mul]
    | tmul c d =>
      rw [tmul_comp_tmul, singleObjMulOppositeHomEquiv_tmul, singleObjMulOppositeHomEquiv_tmul,
        singleObjMulOppositeHomEquiv_tmul]
      -- Composition is reversed multiplication in `Aᵐᵒᵖ`, in `(SingleObj Bᵐᵒᵖ)ᵒᵖ` it is
      -- multiplication in `Bᵐᵒᵖ`, and multiplication in the target is reversed again.
      exact congrArg MulOpposite.op (Algebra.TensorProduct.tmul_mul_tmul (R := R) (A := A)
        (B := Bᵐᵒᵖ) (MulOpposite.unop a) (MulOpposite.unop c) b.unop d.unop).symm

/-- `singleObjMulOppositeHomEquiv` sends identities to `1`. -/
@[simp]
theorem singleObjMulOppositeHomEquiv_id
    (X : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ) :
    singleObjMulOppositeHomEquiv R A B X X (𝟙 X) = 1 := by
  rcases X with ⟨X₁, X₂⟩
  rw [← tmul_id_id (k := R) X₁ X₂, singleObjMulOppositeHomEquiv_tmul]
  rfl

variable (R A B) in
-- Exposed so that the inverse sends the unique object to the pair
-- `⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star Bᵐᵒᵖ)⟩` definitionally: a module restricted along this
-- equivalence then has the value of the original module at that pair as its underlying group.
/-- The `R`-linear equivalence between `SingleObj Aᵐᵒᵖ ⊗_R (SingleObj Bᵐᵒᵖ)ᵒᵖ`, whose modules are
the `R`-central `(A, B)`-bimodules, and the one-object category of `(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ`, whose
modules are the left `A ⊗[R] Bᵐᵒᵖ`-modules. -/
@[expose] noncomputable def singleObjMulOppositeEquiv :
    LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ ≌ SingleObj (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ where
  functor :=
    { obj _ := SingleObj.star _
      map {X Y} f := singleObjMulOppositeHomEquiv R A B X Y f
      map_id X := by
        rw [singleObjMulOppositeHomEquiv_id, SingleObj.id_as_one]
      map_comp f g := by
        rw [SingleObj.comp_as_mul, singleObjMulOppositeHomEquiv_comp] }
  inverse :=
    { obj _ := ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star Bᵐᵒᵖ)⟩
      map f := (singleObjMulOppositeHomEquiv R A B _ _).symm f
      map_id _ := (singleObjMulOppositeHomEquiv R A B _ _).symm_apply_eq.2
        (singleObjMulOppositeHomEquiv_id _).symm
      map_comp f g := (singleObjMulOppositeHomEquiv R A B _ _).injective <| by
        rw [singleObjMulOppositeHomEquiv_comp, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, SingleObj.comp_as_mul] }
  -- Every object is definitionally the pair of the two unique objects, by eta for structures.
  unitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    dsimp
    rw [Category.comp_id, Category.id_comp]
    exact ((singleObjMulOppositeHomEquiv R A B _ _).symm_apply_apply f).symm
  counitIso := NatIso.ofComponents (fun X ↦ Iso.refl X) fun f ↦ by
    dsimp
    rw [LinearEquiv.apply_symm_apply]
    exact (Category.comp_id f).trans (Category.id_comp f).symm
  functor_unitIso_comp X := by
    dsimp
    exact (Category.comp_id _).trans (singleObjMulOppositeHomEquiv_id X)

/-- The forward comparison sends every object to the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_functor_obj
    (X : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).functor.obj X = SingleObj.star (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ :=
  (rfl)

/-- The inverse comparison sends the unique object to the pair of the unique object and the
opposite of the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_inverse_obj (X : SingleObj (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).inverse.obj X =
      ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star Bᵐᵒᵖ)⟩ :=
  (rfl)

/-- The forward comparison sends a morphism to the corresponding element of
`(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ`. -/
theorem singleObjMulOppositeEquiv_functor_map
    {X Y : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj Bᵐᵒᵖ)ᵒᵖ} (f : X ⟶ Y) :
    (singleObjMulOppositeEquiv R A B).functor.map f = singleObjMulOppositeHomEquiv R A B X Y f :=
  (rfl)

/-- The inverse comparison views an element of `(A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ` as a morphism of the pair. -/
theorem singleObjMulOppositeEquiv_inverse_map {X Y : SingleObj (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ} (f : X ⟶ Y) :
    (singleObjMulOppositeEquiv R A B).inverse.map f =
      (singleObjMulOppositeHomEquiv R A B _ _).symm f :=
  (rfl)

/-- The forward comparison sends the pure tensor of `a` and `b` to `op (unop a ⊗ₜ unop b)`. -/
@[simp]
theorem singleObjMulOppositeEquiv_functor_map_tmul {X X' : SingleObj Aᵐᵒᵖ}
    {Y Y' : (SingleObj Bᵐᵒᵖ)ᵒᵖ} (a : X ⟶ X') (b : Y ⟶ Y') :
    (singleObjMulOppositeEquiv R A B).functor.map (tmul a b) =
      MulOpposite.op (MulOpposite.unop (α := A) a ⊗ₜ[R] (b.unop : Bᵐᵒᵖ)) :=
  (rfl)

/-- The inverse comparison sends `op (a ⊗ₜ b)` to the pure tensor of `op a` and `b`. -/
@[simp]
theorem singleObjMulOppositeEquiv_inverse_map_op_tmul {X Y : SingleObj (A ⊗[R] Bᵐᵒᵖ)ᵐᵒᵖ}
    (a : A) (b : Bᵐᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).inverse.map (X := X) (Y := Y) (MulOpposite.op (a ⊗ₜ[R] b)) =
      tmul (X := SingleObj.star Aᵐᵒᵖ) (X' := SingleObj.star Aᵐᵒᵖ)
        (Y := op (SingleObj.star Bᵐᵒᵖ)) (Y' := op (SingleObj.star Bᵐᵒᵖ)) (MulOpposite.op a)
        (Quiver.Hom.op b) :=
  (rfl)

/-- The forward comparison is additive on morphisms. -/
instance singleObjMulOppositeEquiv_additive :
    (singleObjMulOppositeEquiv R A B).functor.Additive where
  map_add {_ _ f g} := (singleObjMulOppositeHomEquiv R A B _ _).map_add f g

/-- The forward comparison preserves the scalar action on morphisms. -/
instance singleObjMulOppositeEquiv_linear :
    (singleObjMulOppositeEquiv R A B).functor.Linear R where
  map_smul f r := (singleObjMulOppositeHomEquiv R A B _ _).map_smul r f

end MulOpposite

end TauCeti.LinearTensor
