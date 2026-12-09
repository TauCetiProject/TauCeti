/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import TauCeti.CategoryTheory.Equivalence.Trans
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Functoriality
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.SingleObj

/-!
# Linear tensor products of one-object categories

Let `A` and `B` be rings with `R`-algebra structures over a commutative semiring `R`. The
`R`-linear tensor product of the one-object categories of `A` and `B` is the one-object category of
the tensor product algebra `A ⊗[R] B`. The equivalence acts on morphisms by the canonical
identification of the tensor product of the two endomorphism modules with the underlying module
of the tensor product algebra.

The composition formula is the one in B. Mitchell, *Rings with several objects*,
Adv. Math. 8 (1972), §2, p. 13. In Mathlib's `SingleObj`, composition is `f ≫ g = g * f`
in both factors and in the target.

For such rings, `SingleObj Aᵐᵒᵖ ⊗_R (SingleObj B)ᵒᵖ` is equivalent to the one-object category of
`(A ⊗[R] B)ᵐᵒᵖ` (`TauCeti.LinearTensor.singleObjMulOppositeEquiv`); the pure tensor of `a : Aᵐᵒᵖ`
and `b : op ∗ ⟶ op ∗` corresponds to `op (MulOpposite.unop a ⊗ₜ Quiver.Hom.unop b)`. At `Bᵐᵒᵖ` in
place of `B`, the modules over the source are the `R`-central `(A, B)`-bimodules and those over the
target are the left `A ⊗[R] Bᵐᵒᵖ`-modules. The equivalence is the composite of
`TauCeti.LinearTensor.congr` along `CategoryTheory.SingleObj.mulOppositeEquiv`,
`TauCeti.LinearTensor.singleObjEquiv` and Mathlib's `Algebra.TensorProduct.opAlgEquiv`.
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

/-! ### The one-object category underlying the bimodule comparison -/

section MulOpposite

open Opposite

variable (R A B) in
/-- The `R`-linear equivalence between `SingleObj Aᵐᵒᵖ ⊗_R (SingleObj B)ᵒᵖ` and the one-object
category of `(A ⊗[R] B)ᵐᵒᵖ`. At `Bᵐᵒᵖ` in place of `B`, the modules over the source are the
`R`-central `(A, B)`-bimodules and those over the target are the left `A ⊗[R] Bᵐᵒᵖ`-modules. It
adapts `TauCeti.LinearTensor.singleObjEquiv` to the opposite second factor: it replaces
`(SingleObj B)ᵒᵖ` by `SingleObj Bᵐᵒᵖ` along `CategoryTheory.SingleObj.mulOppositeEquiv` (by
`TauCeti.LinearTensor.congr`), applies `TauCeti.LinearTensor.singleObjEquiv`, and identifies
`Aᵐᵒᵖ ⊗[R] Bᵐᵒᵖ` with `(A ⊗[R] B)ᵐᵒᵖ` by Mathlib's `Algebra.TensorProduct.opAlgEquiv`. -/
noncomputable def singleObjMulOppositeEquiv :
    LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj B)ᵒᵖ ≌ SingleObj (A ⊗[R] B)ᵐᵒᵖ :=
  (congr R (CategoryTheory.Equivalence.refl : SingleObj Aᵐᵒᵖ ≌ _)
    (SingleObj.mulOppositeEquiv B)).symm.trans <|
    (singleObjEquiv R Aᵐᵒᵖ Bᵐᵒᵖ).trans
      (RingEquiv.ofClass (Algebra.TensorProduct.opAlgEquiv R R A B)).toMulEquiv.toSingleObjEquiv

/-- The forward comparison sends every object to the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_functor_obj
    (X : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj B)ᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).functor.obj X = SingleObj.star (A ⊗[R] B)ᵐᵒᵖ :=
  (rfl)

/-- The inverse comparison sends the unique object to the pair of the unique object and the
opposite of the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_inverse_obj (X : SingleObj (A ⊗[R] B)ᵐᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).inverse.obj X =
      ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star B)⟩ :=
  (rfl)

/-- The forward comparison sends the pure tensor of `a : Aᵐᵒᵖ` and `b : op ∗ ⟶ op ∗` to
`op (MulOpposite.unop a ⊗ₜ Quiver.Hom.unop b)`. -/
@[simp]
theorem singleObjMulOppositeEquiv_functor_map_tmul {X X' : SingleObj Aᵐᵒᵖ}
    {Y Y' : (SingleObj B)ᵒᵖ} (a : X ⟶ X') (b : Y ⟶ Y') :
    (singleObjMulOppositeEquiv R A B).functor.map (tmul a b) =
      MulOpposite.op (MulOpposite.unop (α := A) a ⊗ₜ[R] (b.unop : B)) := by
  simp only [singleObjMulOppositeEquiv, Equivalence.trans_functor, Equivalence.symm_functor,
    Functor.comp_map, congr_inverse, map_map_tmul, Equivalence.refl_inverse, Functor.id_map,
    SingleObj.mulOppositeEquiv_inverse_map, singleObjEquiv_functor_map_tmul,
    MulEquiv.toSingleObjEquiv_functor_map]
  -- The coercion of `opAlgEquiv` here goes through `RingEquiv.ofClass`, so its `simp` lemma does
  -- not fire; the two sides agree up to that coercion.
  exact Algebra.TensorProduct.opAlgEquiv_tmul R R A B a (MulOpposite.op b.unop)

/-- The inverse comparison sends `op (a ⊗ₜ b)` to the pure tensor of `MulOpposite.op a` and
`Quiver.Hom.op b`. -/
@[simp]
theorem singleObjMulOppositeEquiv_inverse_map_op_tmul {X Y : SingleObj (A ⊗[R] B)ᵐᵒᵖ}
    (a : A) (b : B) :
    (singleObjMulOppositeEquiv R A B).inverse.map (X := X) (Y := Y) (MulOpposite.op (a ⊗ₜ[R] b)) =
      tmul (X := SingleObj.star Aᵐᵒᵖ) (X' := SingleObj.star Aᵐᵒᵖ)
        (Y := op (SingleObj.star B)) (Y' := op (SingleObj.star B)) (MulOpposite.op a)
        (Quiver.Hom.op b) := by
  have h : (RingEquiv.ofClass (Algebra.TensorProduct.opAlgEquiv R R A B)).symm
      (MulOpposite.op (a ⊗ₜ[R] b)) = MulOpposite.op a ⊗ₜ MulOpposite.op b :=
    Algebra.TensorProduct.opAlgEquiv_symm_tmul R R A B a b
  simp [singleObjMulOppositeEquiv, h]

/-- The unit component is the identity of the pair. -/
@[simp]
theorem singleObjMulOppositeEquiv_unitIso_hom_app
    (X : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj B)ᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).unitIso.hom.app X = 𝟙 X := by
  obtain ⟨X₁, X₂⟩ := X
  -- The unit of the composite at `X` is the inverse counit of `congr` followed by its functor
  -- applied to the units of the other two factors; all of these components are identities.
  rw [singleObjMulOppositeEquiv, ← Equivalence.unit, Equivalence.trans_unit_app,
    Equivalence.trans_unit_app, Equivalence.symm_unit]
  -- These rewrites reduce the goal to `tmul (𝟙 X₁) (𝟙 X₂) = 𝟙 _`. A plain `simp` reaches the same
  -- goal but cannot close it, since its target object is the image of the pair under the
  -- composite rather than the pair itself; `tmul_id_id` closes it up to that unfolding.
  simp only [Functor.id_obj, RingEquiv.toMulEquiv_eq_coe, Equivalence.trans_functor,
    Equivalence.symm_functor, congr_inverse, Equivalence.refl_inverse, Equivalence.trans_inverse,
    Equivalence.symm_inverse, congr_functor, Equivalence.refl_functor, Functor.comp_obj, map_obj,
    MulEquiv.toSingleObjEquiv_functor_obj, MulEquiv.toSingleObjEquiv_inverse_obj,
    congr_counitIso_inv_app, Equivalence.refl_counitIso, Iso.refl_inv, NatTrans.id_app,
    SingleObj.mulOppositeEquiv_counitIso_inv_app, singleObjEquiv_unitIso_hom_app,
    MulEquiv.toSingleObjEquiv_unitIso_hom_app, CategoryTheory.Functor.map_id, Category.comp_id]
  exact tmul_id_id (k := R) X₁ X₂

/-- The inverse unit component is the identity of the pair. -/
@[simp]
theorem singleObjMulOppositeEquiv_unitIso_inv_app
    (X : LinearTensor R (SingleObj Aᵐᵒᵖ) (SingleObj B)ᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).unitIso.inv.app X = 𝟙 X := by
  rw [← Iso.app_inv]
  exact Iso.inv_ext (by
    rw [Iso.app_hom, singleObjMulOppositeEquiv_unitIso_hom_app]
    exact Category.id_comp (𝟙 X))

/-- The counit component is the identity of the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_counitIso_hom_app (X : SingleObj (A ⊗[R] B)ᵐᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).counitIso.hom.app X = 𝟙 X := by
  -- `SingleObj` has a single object, so `X` is definitionally the image of the unique pair, where
  -- the counit is the image of the inverse unit, an identity.
  have h := (singleObjMulOppositeEquiv R A B).counit_app_functor
    ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star B)⟩
  rw [singleObjMulOppositeEquiv_unitIso_inv_app] at h
  exact h.trans ((singleObjMulOppositeEquiv R A B).functor.map_id _)

/-- The inverse counit component is the identity of the unique object. -/
@[simp]
theorem singleObjMulOppositeEquiv_counitIso_inv_app (X : SingleObj (A ⊗[R] B)ᵐᵒᵖ) :
    (singleObjMulOppositeEquiv R A B).counitIso.inv.app X = 𝟙 X := by
  -- As for the counit: `X` is definitionally the image of the unique pair, where the inverse
  -- counit is the image of the unit, an identity.
  have h := (singleObjMulOppositeEquiv R A B).counitInv_app_functor
    ⟨SingleObj.star Aᵐᵒᵖ, op (SingleObj.star B)⟩
  rw [singleObjMulOppositeEquiv_unitIso_hom_app] at h
  exact h.trans ((singleObjMulOppositeEquiv R A B).functor.map_id _)

/-- The forward comparison is additive on morphisms. -/
instance singleObjMulOppositeEquiv_additive :
    (singleObjMulOppositeEquiv R A B).functor.Additive := by
  dsimp only [singleObjMulOppositeEquiv, Equivalence.trans_functor, Equivalence.symm_functor]
  infer_instance

/-- The forward comparison preserves the scalar action on morphisms. -/
instance singleObjMulOppositeEquiv_linear :
    (singleObjMulOppositeEquiv R A B).functor.Linear R := by
  dsimp only [singleObjMulOppositeEquiv, Equivalence.trans_functor, Equivalence.symm_functor]
  infer_instance

end MulOpposite

end TauCeti.LinearTensor
