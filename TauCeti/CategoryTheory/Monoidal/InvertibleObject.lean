/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Conj
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Discrete
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
public import TauCeti.CategoryTheory.Monoidal.Scalar
public import TauCeti.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# Invertible objects of a monoidal category

An object `X` of a monoidal category `C` is *invertible*
(`CategoryTheory.MonoidalCategory.IsInvertible`) when tensoring on the left with `X` is an
equivalence of categories. Invertible objects are the objects of `C` that have a tensor inverse,
an object `Y` with `X ⊗ Y ≅ 𝟙_ C` and `Y ⊗ X ≅ 𝟙_ C`, and their isomorphism classes are the units
of the monoid structure of Mathlib's `CategoryTheory.Skeleton C`, through whose group of units
Mathlib defines the Picard group `CommRing.Pic` of a commutative ring. Examples are line bundles
among quasicoherent sheaves, and the shifts `𝟙[n]` of the unit in a derived category with its
derived tensor product.

## Tensoring with an object with a tensor inverse

Let `e₁ : L ⊗ M ≅ 𝟙_ C` and `e₂ : M ⊗ L ≅ 𝟙_ C`. Tensoring on the right with `L` is then inverse to
tensoring on the right with `M`, up to the natural isomorphisms
`X ≅ X ⊗ 𝟙_ C ≅ X ⊗ (L ⊗ M) ≅ (X ⊗ L) ⊗ M` and `(X ⊗ M) ⊗ L ≅ X ⊗ (M ⊗ L) ≅ X ⊗ 𝟙_ C ≅ X`, so it
is an autoequivalence of `C`; on the left this is Tau Ceti's
`CategoryTheory.MonoidalCategory.MonoidalLeftAction.actionLeftEquivOfIso` for the action of `C` on
itself.  In particular `L` can be moved across a morphism: `(X ⟶ Y ⊗ M) ≃ (X ⊗ L ⟶ Y)`, and this
bijection is `R`-linear when `C` is a monoidal `R`-linear category.

The typical example is a pair of one-dimensional representations whose characters multiply to the
trivial character, such as the sign representation of a symmetric group paired with itself:
twisting by the sign moves between the two sides of a space of intertwiners.

No compatibility between `e₁`, `e₂` and the associator is needed:
`CategoryTheory.Equivalence.mk` corrects the unit so that the triangle identities hold.  This is
what distinguishes the bijection from Mathlib's `CategoryTheory.tensorRightHomEquiv`, which needs
an exact pairing of `L` with `M`, that is, evaluation and coevaluation satisfying the zigzag
identities.  For the same reason only the counit has a closed form; the unit is Mathlib's
`CategoryTheory.Equivalence.adjointifyη` of `e₁`, and the inverse bijection is read through it
(`CategoryTheory.MonoidalCategory.tensorRightHomEquivOfIso_symm_apply`).

## Invertible objects

Invertibility is equivalently the existence of a tensor inverse
(`CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`), and equivalently says that
tensoring on the right with `X` is an equivalence
(`CategoryTheory.MonoidalCategory.isInvertible_iff_isEquivalence_tensorRight`). The unit is
invertible, invertible objects are closed under tensor products and isomorphisms, and strong
monoidal functors preserve them.

A tensor inverse is a dual: from `e₁ : X ⊗ Y ≅ 𝟙_ C` and `e₂ : Y ⊗ X ≅ 𝟙_ C` the adjoint
equivalences of Mathlib's bicategories, applied to the one-object bicategory of `C`, correct
`e₂` into the evaluation of an exact pairing of `X` with `Y` whose coevaluation is `e₁⁻¹`
(`CategoryTheory.exactPairingOfIso`). In particular, in a closed monoidal category, Tau Ceti's
`TauCeti.ihomUnitIso` applied to the pairing `exactPairingOfIso e₂ e₁` identifies the internal hom
`(X ⟶[C] 𝟙_ C)` with the inverse `Y` (`CategoryTheory.ihomUnitIsoOfIso`).

Tensoring `X` on the right and on the left with a morphism `s : 𝟙_ C ⟶ X` gives two morphisms
`X ⟶ X ⊗ X`, which are different in general. For `s ⊗ s` in place of `s` they agree if `X` is
invertible, in the sense of
`CategoryTheory.MonoidalCategory.rightUnitor_inv_comp_whiskerLeft_tensorHom_self`.

The endomorphisms of an invertible object `X` are the scalars `𝟙_ C ⟶ 𝟙_ C` acting on it
(`CategoryTheory.MonoidalCategory.endTensorUnitMulEquiv`). So in a braided monoidal category the
self-braiding `β_ X X` is the action of a unique scalar on the invertible object `X ⊗ X`
(`CategoryTheory.MonoidalCategory.selfBraidingScalar`). In a symmetric monoidal category this
scalar squares to the identity, and it is multiplicative in `X`. In a derived category of modules
with the Koszul sign rule it is `-1` on the shift `𝟙[1]` of the unit
(`CategoryTheory.MonoidalCategory.selfBraidingScalar_shift_one_tensorUnit`, in
`TauCeti.CategoryTheory.Monoidal.Braided.Shift`).

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorRightEquivalenceOfIso`: the autoequivalence `- ⊗ L`,
  with inverse `- ⊗ M`.
* `CategoryTheory.MonoidalCategory.tensorRightHomEquivOfIso`: the bijection
  `(X ⟶ Y ⊗ M) ≃ (X ⊗ L ⟶ Y)`.
* `CategoryTheory.MonoidalCategory.tensorRightHomLinearEquivOfIso`: the same bijection, as an
  `R`-linear equivalence.
* `CategoryTheory.MonoidalCategory.IsInvertible`: invertible objects.
* `CategoryTheory.exactPairingOfIso`: the exact pairing of an object with its tensor inverse.
* `CategoryTheory.ihomUnitIsoOfIso`: in a closed monoidal category, `(X ⟶[C] 𝟙_ C) ≅ Y` for a
  tensor inverse `Y` of `X`.
* `CategoryTheory.MonoidalCategory.endTensorUnitMulEquiv`: the isomorphism `End (𝟙_ C) ≃* End X`
  for an invertible object `X`.
* `CategoryTheory.MonoidalCategory.selfBraidingScalar`: the scalar by which the self-braiding of
  an invertible object acts.

## Main results

* `CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`: invertible objects are the
  objects with a tensor inverse;
* `CategoryTheory.MonoidalCategory.isInvertible_iff_isUnit_toSkeleton`: invertible objects are the
  objects whose isomorphism class is a unit of the monoid `Skeleton C`;
* `CategoryTheory.MonoidalCategory.IsInvertible.isIso_ihom_ev_app`: in a closed monoidal category,
  evaluation `X ⊗ (X ⟶[C] Y) ⟶ Y` is an isomorphism for `X` invertible;
* `CategoryTheory.MonoidalCategory.not_isInvertible_of_isZero` and
  `CategoryTheory.MonoidalCategory.not_isInvertible_biprod_self`: unless the unit is zero, zero
  objects and biproducts `X ⊞ X` are not invertible, since a scalar acts on an invertible
  biproduct `X ⊞ Y` as the identity of `X` and as zero on `Y`
  (`CategoryTheory.MonoidalCategory.IsInvertible.exists_scalarRightHom_biprod`);
* `CategoryTheory.MonoidalCategory.IsInvertible.simple`: an invertible object is simple when the
  unit is; so biproducts of nonzero objects are then not invertible
  (`CategoryTheory.MonoidalCategory.not_isInvertible_biprod`);
* `CategoryTheory.ExactPairing.isInvertible_iff`: in an exact pairing, one object is invertible
  exactly when the other is; in particular for chosen duals
  (`CategoryTheory.MonoidalCategory.isInvertible_rightDual_iff`);
* `CategoryTheory.MonoidalCategory.isIso_monoidalClosed_id`: for a closed object `D`,
  the internal identity is an isomorphism if left tensoring by `D` is fully faithful;
* `CategoryTheory.isIso_curry_of_iso`: in a closed monoidal category, an isomorphism
  `X ⊗ Y ≅ 𝟙_ C` with an invertible object `X` is a perfect pairing;
* `CategoryTheory.MonoidalCategory.eq_selfBraidingScalar_iff`: uniqueness of the scalar acting as
  the self-braiding;
* `CategoryTheory.MonoidalCategory.selfBraidingScalar_eq_of_iso`: isomorphic invertible objects have
  the same scalar;
* `CategoryTheory.MonoidalCategory.selfBraidingScalar_comp_self` and
  `CategoryTheory.MonoidalCategory.selfBraidingScalar_tensorObj`: in a symmetric monoidal category
  the scalar squares to the identity, and the scalar of `X ⊗ Y` is the product of those of `X` and
  `Y`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §2.11.
* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Remark 2.7.
-/

public section

namespace CategoryTheory

namespace MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {L M : C}

/-- **Tensoring on the right with an object `L` with inverse `M` is an autoequivalence of `C`,
with inverse `- ⊗ M`.**  The counit is `(X ⊗ M) ⊗ L ≅ X ⊗ (M ⊗ L) ≅ X ⊗ 𝟙_ C ≅ X`, and the unit
is the adjointification of `X ≅ X ⊗ 𝟙_ C ≅ X ⊗ (L ⊗ M) ≅ (X ⊗ L) ⊗ M`.

The body is exposed so that `functor` and `inverse` reduce to `tensorRight L` and
`tensorRight M` outside this file: the unit and counit lemmas below only typecheck after that
reduction. -/
@[expose]
noncomputable def tensorRightEquivalenceOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) : C ≌ C :=
  Equivalence.mk (tensorRight L) (tensorRight M)
    ((tensorRightTensor L M).symm ≪≫ (tensoringRight C).mapIso e₁ ≪≫ rightUnitorNatIso C).symm
    ((tensorRightTensor M L).symm ≪≫ (tensoringRight C).mapIso e₂ ≪≫ rightUnitorNatIso C)

@[simp]
theorem tensorRightEquivalenceOfIso_functor (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) :
    (tensorRightEquivalenceOfIso e₁ e₂).functor = tensorRight L :=
  (rfl)

@[simp]
theorem tensorRightEquivalenceOfIso_inverse (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) :
    (tensorRightEquivalenceOfIso e₁ e₂).inverse = tensorRight M :=
  (rfl)

/-- The counit of `tensorRightEquivalenceOfIso` is `(X ⊗ M) ⊗ L ≅ X ⊗ (M ⊗ L) ≅ X ⊗ 𝟙_ C ≅ X`. -/
@[simp]
theorem tensorRightEquivalenceOfIso_counitIso_hom_app (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X : C) :
    (tensorRightEquivalenceOfIso e₁ e₂).counitIso.hom.app X =
      (α_ X M L).hom ≫ X ◁ e₂.hom ≫ (ρ_ X).hom := by
  simp [tensorRightEquivalenceOfIso, Equivalence.mk]

/-- The inverse counit of `tensorRightEquivalenceOfIso` is
`X ≅ X ⊗ 𝟙_ C ≅ X ⊗ (M ⊗ L) ≅ (X ⊗ M) ⊗ L`. -/
@[simp]
theorem tensorRightEquivalenceOfIso_counitIso_inv_app (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X : C) :
    (tensorRightEquivalenceOfIso e₁ e₂).counitIso.inv.app X =
      (ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X M L).inv := by
  simp [tensorRightEquivalenceOfIso, Equivalence.mk]

/-- **An invertible object `L` with inverse `M` moves across a morphism**: `f : X ⟶ Y ⊗ M`
corresponds to `f ▷ L` followed by `(Y ⊗ M) ⊗ L ≅ Y`. -/
noncomputable def tensorRightHomEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) (X Y : C) :
    (X ⟶ Y ⊗ M) ≃ (X ⊗ L ⟶ Y) :=
  ((tensorRightEquivalenceOfIso e₁ e₂).fullyFaithfulFunctor.homEquiv).trans
    (((tensorRightEquivalenceOfIso e₁ e₂).counitIso.app Y).homToEquiv)

theorem tensorRightHomEquivOfIso_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (f : X ⟶ Y ⊗ M) :
    tensorRightHomEquivOfIso e₁ e₂ X Y f = f ▷ L ≫ (α_ Y M L).hom ≫ Y ◁ e₂.hom ≫ (ρ_ Y).hom := by
  simp [tensorRightHomEquivOfIso, Iso.homToEquiv, tensorRightEquivalenceOfIso,
    Functor.FullyFaithful.homEquiv, Equivalence.mk]

/-- The inverse of `tensorRightHomEquivOfIso` sends `g : X ⊗ L ⟶ Y` to the preimage under
`- ⊗ L` of `g` followed by the inverse counit `Y ≅ (Y ⊗ M) ⊗ L`, read through the unit of
`tensorRightEquivalenceOfIso`. -/
theorem tensorRightHomEquivOfIso_symm_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (g : X ⊗ L ⟶ Y) :
    (tensorRightHomEquivOfIso e₁ e₂ X Y).symm g =
      (tensorRightEquivalenceOfIso e₁ e₂).unitIso.hom.app X ≫
        (g ≫ (ρ_ Y).inv ≫ Y ◁ e₂.inv ≫ (α_ Y M L).inv) ▷ M ≫
          (tensorRightEquivalenceOfIso e₁ e₂).unitIso.inv.app (Y ⊗ M) := by
  simp [tensorRightHomEquivOfIso, Iso.homToEquiv, tensorRightEquivalenceOfIso,
    Functor.FullyFaithful.homEquiv, Equivalence.mk, Equivalence.fullyFaithfulFunctor]

section Linear

variable (R : Type*) [Semiring R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]
  [MonoidalLinear R C]

/-- **The bijection `(X ⟶ Y ⊗ M) ≃ (X ⊗ L ⟶ Y)` of `tensorRightHomEquivOfIso` is `R`-linear** in a
monoidal `R`-linear category. -/
noncomputable def tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) : (X ⟶ Y ⊗ M) ≃ₗ[R] (X ⊗ L ⟶ Y) where
  __ := tensorRightHomEquivOfIso e₁ e₂ X Y
  map_add' f g := by simp [tensorRightHomEquivOfIso_apply]
  map_smul' r f := by simp [tensorRightHomEquivOfIso_apply]

@[simp]
theorem coe_tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) (X Y : C) :
    ⇑(tensorRightHomLinearEquivOfIso R e₁ e₂ X Y) = tensorRightHomEquivOfIso e₁ e₂ X Y :=
  (rfl)

@[simp]
theorem coe_tensorRightHomLinearEquivOfIso_symm (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) :
    ⇑(tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).symm =
      (tensorRightHomEquivOfIso e₁ e₂ X Y).symm :=
  (rfl)

@[simp]
theorem toEquiv_tensorRightHomLinearEquivOfIso (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    (X Y : C) :
    (tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).toEquiv = tensorRightHomEquivOfIso e₁ e₂ X Y :=
  (rfl)

theorem tensorRightHomLinearEquivOfIso_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C) {X Y : C}
    (f : X ⟶ Y ⊗ M) :
    tensorRightHomLinearEquivOfIso R e₁ e₂ X Y f =
      f ▷ L ≫ (α_ Y M L).hom ≫ Y ◁ e₂.hom ≫ (ρ_ Y).hom :=
  tensorRightHomEquivOfIso_apply e₁ e₂ f

theorem tensorRightHomLinearEquivOfIso_symm_apply (e₁ : L ⊗ M ≅ 𝟙_ C) (e₂ : M ⊗ L ≅ 𝟙_ C)
    {X Y : C} (g : X ⊗ L ⟶ Y) :
    (tensorRightHomLinearEquivOfIso R e₁ e₂ X Y).symm g =
      (tensorRightEquivalenceOfIso e₁ e₂).unitIso.hom.app X ≫
        (g ≫ (ρ_ Y).inv ≫ Y ◁ e₂.inv ≫ (α_ Y M L).inv) ▷ M ≫
          (tensorRightEquivalenceOfIso e₁ e₂).unitIso.inv.app (Y ⊗ M) :=
  tensorRightHomEquivOfIso_symm_apply e₁ e₂ g

end Linear

/-! ### Invertible objects -/

/-- An object `X` of a monoidal category is *invertible* if tensoring on the left with `X` is an
equivalence of categories. Equivalently `X` has a tensor inverse
(`CategoryTheory.MonoidalCategory.isInvertible_iff_exists_tensorIso`), and equivalently
tensoring on the right with `X` is an equivalence
(`CategoryTheory.MonoidalCategory.isInvertible_iff_isEquivalence_tensorRight`). -/
class IsInvertible (X : C) : Prop where
  /-- Tensoring on the left with an invertible object is an equivalence. -/
  isEquivalence_tensorLeft : (tensorLeft X).IsEquivalence

attribute [instance] IsInvertible.isEquivalence_tensorLeft

variable {X Y : C}

/-- An object with a tensor inverse on both sides is invertible. -/
theorem IsInvertible.of_tensorIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) : IsInvertible X where
  isEquivalence_tensorLeft := by
    -- `X ⊗ -` is the action functor of `X` in the action of `C` on itself
    have := (MonoidalLeftAction.actionLeftEquivOfIso C e₂ e₁).isEquivalence_functor
    rwa [MonoidalLeftAction.actionLeftEquivOfIso_functor] at this

/-- An invertible object has a tensor inverse on both sides. -/
theorem IsInvertible.exists_tensorIso (X : C) [IsInvertible X] :
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) := by
  -- take for `Y` a preimage of the unit under `X ⊗ -`; then `Y ⊗ X ≅ 𝟙_ C` because both sides
  -- become isomorphic to `X` after tensoring with `X` on the left, which is fully faithful
  let e₁ := (tensorLeft X).objObjPreimageIso (𝟙_ C)
  refine ⟨_, ⟨e₁⟩, ⟨(tensorLeft X).preimageIso ?_⟩⟩
  exact (α_ _ _ _).symm ≪≫ whiskerRightIso e₁ X ≪≫ λ_ X ≪≫ (ρ_ X).symm

/-- An object is invertible exactly when it has a tensor inverse on both sides. -/
theorem isInvertible_iff_exists_tensorIso :
    IsInvertible X ↔ ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  ⟨fun _ ↦ IsInvertible.exists_tensorIso X, fun ⟨_, ⟨e₁⟩, ⟨e₂⟩⟩ ↦ .of_tensorIso e₁ e₂⟩

/-- Tensoring on the right with an invertible object is an equivalence. -/
instance IsInvertible.isEquivalence_tensorRight [IsInvertible X] :
    (tensorRight X).IsEquivalence := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact (tensorRightEquivalenceOfIso e₁ e₂).isEquivalence_functor

/-- For an invertible object `X` of a closed monoidal category, evaluation
`X ⊗ (X ⟶[C] Y) ⟶ Y` is an isomorphism. -/
instance IsInvertible.isIso_ihom_ev_app (X : C) [Closed X] [IsInvertible X] (Y : C) :
    IsIso ((ihom.ev X).app Y) := by
  rw [← ihom.ihom_adjunction_counit]
  infer_instance

/-- The tensor adjunction unit is invertible when tensoring on the left is fully faithful. -/
instance isIso_ihom_coev_app (D : C) [Closed D] [(tensorLeft D).Full]
    [(tensorLeft D).Faithful] (X : C) : IsIso ((ihom.coev D).app X) := by
  rw [← ihom.ihom_adjunction_unit]
  infer_instance

/-- If left tensoring by a closed object `D` is fully faithful, its internal identity
`𝟙_ C ⟶ (D ⟶[C] D)` is an isomorphism. -/
instance isIso_monoidalClosed_id (D : C) [Closed D] [(tensorLeft D).Full]
    [(tensorLeft D).Faithful] : IsIso (MonoidalClosed.id D) := by
  rw [MonoidalClosed.id_eq, MonoidalClosed.curry_eq]
  infer_instance

/-- An object is invertible exactly when tensoring on the right with it is an equivalence. -/
theorem isInvertible_iff_isEquivalence_tensorRight :
    IsInvertible X ↔ (tensorRight X).IsEquivalence := by
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  -- take a preimage of the unit under `- ⊗ X`, and argue as in `IsInvertible.exists_tensorIso`
  let e₂ := (tensorRight X).objObjPreimageIso (𝟙_ C)
  refine .of_tensorIso ((tensorRight X).preimageIso ?_) e₂
  exact α_ _ _ _ ≪≫ whiskerLeftIso X e₂ ≪≫ ρ_ X ≪≫ (λ_ X).symm

/-- The unit is invertible. -/
instance IsInvertible.tensorUnit : IsInvertible (𝟙_ C) where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm

/-- A tensor product of invertible objects is invertible. -/
instance IsInvertible.tensorObj [IsInvertible X] [IsInvertible Y] : IsInvertible (X ⊗ Y) where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso (tensorLeftTensor X Y).symm

/-- An object isomorphic to an invertible object is invertible. -/
theorem IsInvertible.of_iso (e : X ≅ Y) [IsInvertible X] : IsInvertible Y where
  isEquivalence_tensorLeft := Functor.isEquivalence_of_iso ((tensoringLeft C).mapIso e)

/-- Invertibility is invariant under isomorphism. -/
theorem isInvertible_iff_of_iso (e : X ≅ Y) : IsInvertible X ↔ IsInvertible Y :=
  ⟨fun _ ↦ .of_iso e, fun _ ↦ .of_iso e.symm⟩

/-- **Invertible objects are the units of the skeleton.** An object is invertible exactly when its
isomorphism class is a unit of the monoid `Skeleton C`, whose multiplication is the tensor
product. -/
theorem isInvertible_iff_isUnit_toSkeleton (X : C) :
    IsInvertible X ↔ IsUnit (toSkeleton X) := by
  rw [isInvertible_iff_exists_tensorIso, isUnit_iff_exists]
  constructor
  · rintro ⟨Y, h₁, h₂⟩
    refine ⟨toSkeleton Y, ?_, ?_⟩ <;>
      rwa [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq, toSkeleton_eq_toSkeleton_iff]
  · rintro ⟨y, h₁, h₂⟩
    rw [← toSkeleton_fromSkeleton_obj y, ← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq,
      toSkeleton_eq_toSkeleton_iff] at h₁ h₂
    exact ⟨_, h₁, h₂⟩

/-- A strong monoidal functor sends invertible objects to invertible objects. -/
instance isInvertible_obj {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (X : C) [IsInvertible X] : IsInvertible (F.obj X) := by
  rw [isInvertible_iff_isUnit_toSkeleton, ← Skeleton.monoidHom_toSkeleton]
  exact ((isInvertible_iff_isUnit_toSkeleton X).mp ‹_›).map _

/-- A monoidal functor `G` preserves the invertibility of a value of a functor `F`, which need not
be monoidal. -/
instance isInvertible_comp_obj {J D : Type*} [Category* J] [Category* D] [MonoidalCategory D]
    (F : J ⥤ C) (G : C ⥤ D) [G.Monoidal] (j : J) [IsInvertible (F.obj j)] :
    IsInvertible ((F ⋙ G).obj j) := by
  rw [Functor.comp_obj]
  infer_instance

/-- Every object of the discrete monoidal category on a group is invertible. -/
@[to_additive isInvertible_discrete_addGroup
/-- Every object of the discrete monoidal category on an additive group is invertible. -/]
instance isInvertible_discrete {G : Type*} [Group G] (X : Discrete G) : IsInvertible X :=
  .of_tensorIso (Y := ⟨X.as⁻¹⟩) (Discrete.eqToIso (mul_inv_cancel X.as))
    (Discrete.eqToIso (inv_mul_cancel X.as))

/-! ### The endomorphisms of an invertible object -/

/-- The endomorphisms of an invertible object `X` are the scalars `𝟙_ C ⟶ 𝟙_ C`, acting on `X` from
the right (`TauCeti.scalarRightHom`): the monoid isomorphism
`End (𝟙_ C) ≃* End (X ⊗ 𝟙_ C) ≃* End X`. -/
noncomputable def endTensorUnitMulEquiv (X : C) [IsInvertible X] : End (𝟙_ C) ≃* End X :=
  ((Functor.FullyFaithful.ofFullyFaithful (tensorLeft X)).mulEquivEnd (𝟙_ C)).trans (ρ_ X).conj

/-- The isomorphism `CategoryTheory.MonoidalCategory.endTensorUnitMulEquiv` is the action of the
scalars. The priority is low, so that `simp` cancels the isomorphism with its inverse first. -/
@[simp low]
theorem endTensorUnitMulEquiv_apply (X : C) [IsInvertible X] (r : End (𝟙_ C)) :
    endTensorUnitMulEquiv X r = TauCeti.scalarRightHom X r := by
  ext
  rw [endTensorUnitMulEquiv, MulEquiv.trans_apply, Iso.conj_apply_asHom,
    Functor.FullyFaithful.mulEquivEnd_apply_asHom, curriedTensor_obj_map,
    TauCeti.scalarRightHom_apply_asHom]

/-- The scalar given by an endomorphism `f` of an invertible object acts as `f`. -/
@[simp]
theorem scalarRightHom_endTensorUnitMulEquiv_symm (X : C) [IsInvertible X] (f : End X) :
    TauCeti.scalarRightHom X ((endTensorUnitMulEquiv X).symm f) = f := by
  rw [← endTensorUnitMulEquiv_apply, MulEquiv.apply_symm_apply]

/-- The scalar given by the action of a scalar `r` on an invertible object is `r`. -/
@[simp]
theorem endTensorUnitMulEquiv_symm_scalarRightHom (X : C) [IsInvertible X] (r : End (𝟙_ C)) :
    (endTensorUnitMulEquiv X).symm (TauCeti.scalarRightHom X r) = r := by
  rw [← endTensorUnitMulEquiv_apply, MulEquiv.symm_apply_apply]

/-- A scalar is determined by its action on an invertible object. -/
theorem scalarRightHom_injective (X : C) [IsInvertible X] :
    Function.Injective (TauCeti.scalarRightHom X) :=
  Function.LeftInverse.injective (endTensorUnitMulEquiv_symm_scalarRightHom X)

/-! ### Zero objects and biproducts -/

section Zero

open Limits ZeroObject

/-- A zero object is not invertible unless the tensor unit is zero: tensoring with a tensor inverse
is an equivalence, so it takes the zero object to a zero object isomorphic to the unit. -/
theorem not_isInvertible_of_isZero (h : ¬ IsZero (𝟙_ C)) (hX : IsZero X) : ¬ IsInvertible X :=
  fun _ ↦ by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  have : IsInvertible Y := .of_tensorIso e₂ e₁
  have hYX : IsZero (Y ⊗ X) := IsZero.of_full_of_faithful_of_isZero (tensorLeft Y).inv _
    (hX.of_iso ((tensorLeft Y).asEquivalence.unitIso.app X).symm)
  exact h (hYX.of_iso e₂.symm)

/-- The zero object is not invertible unless the tensor unit is zero. -/
@[simp]
theorem not_isInvertible_zero [HasZeroObject C] (h : ¬ IsZero (𝟙_ C)) :
    ¬ IsInvertible (0 : C) :=
  not_isInvertible_of_isZero h (isZero_zero C)

variable [HasZeroMorphisms C]

/-- If a biproduct `X ⊞ Y` is invertible, some scalar acts on `X` as the identity and on `Y` as
zero: the scalar acting on `X ⊞ Y` as the projection onto `X`. -/
theorem IsInvertible.exists_scalarRightHom_biprod [HasBinaryBiproduct X Y] [IsInvertible (X ⊞ Y)] :
    ∃ r : End (𝟙_ C), (TauCeti.scalarRightHom X r).asHom = 𝟙 X ∧
      (TauCeti.scalarRightHom Y r).asHom = 0 := by
  refine ⟨(endTensorUnitMulEquiv (X ⊞ Y)).symm (.of (biprod.fst ≫ biprod.inl)), ?_, ?_⟩
  · rw [← cancel_mono (biprod.inl : X ⟶ X ⊞ Y), End.scalarRightHom_naturality,
      scalarRightHom_endTensorUnitMulEquiv_symm]
    simp
  · rw [← cancel_mono (biprod.inr : Y ⟶ X ⊞ Y), End.scalarRightHom_naturality,
      scalarRightHom_endTensorUnitMulEquiv_symm]
    simp

/-- The biproduct of an object with itself is not invertible unless the tensor unit is zero. -/
@[simp]
theorem not_isInvertible_biprod_self (h : ¬ IsZero (𝟙_ C)) (X : C) [HasBinaryBiproduct X X] :
    ¬ IsInvertible (X ⊞ X) := fun _ ↦ by
  obtain ⟨r, h₁, h₀⟩ := IsInvertible.exists_scalarRightHom_biprod (X := X) (Y := X)
  have hX : IsZero X := (IsZero.iff_id_eq_zero X).2 (h₁.symm.trans h₀)
  exact not_isInvertible_of_isZero h ((biprod_isZero_iff X X).2 ⟨hX, hX⟩) ‹_›

variable [Simple (𝟙_ C)]

/-- An invertible object is simple when the tensor unit is simple. -/
theorem IsInvertible.simple (X : C) [IsInvertible X] : Simple X := by
  let h : Simple ((tensorLeft X).obj (𝟙_ C)) := simple_obj (tensorLeft X) (𝟙_ C)
  exact @Simple.of_iso C _ _ X (X ⊗ 𝟙_ C) h (ρ_ X).symm

/-- A biproduct of two nonzero objects is not invertible when the tensor unit is simple. -/
theorem not_isInvertible_biprod [HasBinaryBiproduct X Y] (hX : ¬ IsZero X) (hY : ¬ IsZero Y) :
    ¬ IsInvertible (X ⊞ Y) := fun _ ↦ by
  have := IsInvertible.simple (X ⊞ Y)
  -- `biprod.inl` is a nonzero monomorphism into a simple object, so an isomorphism; then
  -- `biprod.snd` is an epimorphism killing it, so `Y` is zero.
  have := isIso_of_mono_of_ne_zero fun h ↦ hX (IsZero.of_mono_eq_zero (biprod.inl : X ⟶ X ⊞ Y) h)
  exact hY (IsZero.of_epi_eq_zero (biprod.snd : X ⊞ Y ⟶ Y)
    (zero_of_epi_comp biprod.inl biprod.inl_snd))

end Zero

/-! ### The two actions of a morphism from the unit on its target -/

/-- Let `s : 𝟙_ C ⟶ U` be a morphism to an invertible object. Tensoring `U` with `s ⊗ s` on the
right is the same as tensoring it with `s` on the left twice. For `s` itself this fails: the
morphisms `U ⟶ U ⊗ U` that tensor with `s` on the right and on the left are different in
general. -/
theorem rightUnitor_inv_comp_whiskerLeft_tensorHom_self {U : C} [IsInvertible U] (s : 𝟙_ C ⟶ U) :
    (ρ_ U).inv ≫ U ◁ ((λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s)) =
      (λ_ U).inv ≫ s ▷ U ≫ U ◁ ((λ_ U).inv ≫ s ▷ U) := by
  -- Tensoring with `s` on the left is tensoring with some `b` on the right.
  obtain ⟨b, hb⟩ : ∃ b : 𝟙_ C ⟶ U, U ◁ b = (ρ_ U).hom ≫ (λ_ U).inv ≫ s ▷ U :=
    (tensorLeft U).map_surjective _
  have hs : (λ_ (𝟙_ C)).inv ≫ (s ⊗ₘ s) = b ≫ (λ_ U).inv ≫ s ▷ U := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange, hb, tensorHom_def']
    simp [← unitors_equal]
  rw [hs, whiskerLeft_comp, hb]
  simp

/-! ### The self-braiding of an invertible object -/

section Braided

variable [BraidedCategory C] (X : C) [IsInvertible X]

/-- The scalar by which the self-braiding `β_ X X` of an invertible object acts: the unique
`ε : 𝟙_ C ⟶ 𝟙_ C` with `(β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ ε ≫ (ρ_ (X ⊗ X)).hom`
(`CategoryTheory.MonoidalCategory.eq_selfBraidingScalar_iff`). It exists and is unique because the
endomorphisms of the invertible object `X ⊗ X` are the scalars
(`CategoryTheory.MonoidalCategory.endTensorUnitMulEquiv`). -/
noncomputable def selfBraidingScalar : 𝟙_ C ⟶ 𝟙_ C :=
  ((endTensorUnitMulEquiv (X ⊗ X)).symm (.of (β_ X X).hom)).asHom

/-- The self-braiding of an invertible object is the action of `selfBraidingScalar`. -/
theorem braiding_eq_selfBraidingScalar :
    (β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ selfBraidingScalar X ≫ (ρ_ (X ⊗ X)).hom := by
  rw [selfBraidingScalar, ← TauCeti.scalarRightHom_apply_asHom,
    scalarRightHom_endTensorUnitMulEquiv_symm]

/-- The defining property of `selfBraidingScalar`, read through the right unitor. -/
theorem whiskerLeft_selfBraidingScalar :
    (X ⊗ X) ◁ selfBraidingScalar X = (ρ_ (X ⊗ X)).hom ≫ (β_ X X).hom ≫ (ρ_ (X ⊗ X)).inv := by
  simp [braiding_eq_selfBraidingScalar]

/-- `selfBraidingScalar X` is the only scalar acting on `X ⊗ X` as the self-braiding. -/
theorem eq_selfBraidingScalar_iff (ε : 𝟙_ C ⟶ 𝟙_ C) :
    ε = selfBraidingScalar X ↔
      (β_ X X).hom = (ρ_ (X ⊗ X)).inv ≫ (X ⊗ X) ◁ ε ≫ (ρ_ (X ⊗ X)).hom := by
  refine ⟨fun h ↦ h ▸ braiding_eq_selfBraidingScalar X, fun h ↦ ?_⟩
  refine congrArg End.asHom (a₁ := .of ε) (a₂ := .of (selfBraidingScalar X))
    (scalarRightHom_injective (X ⊗ X) (End.ext ?_))
  rw [TauCeti.scalarRightHom_apply_asHom, TauCeti.scalarRightHom_apply_asHom, ← h,
    braiding_eq_selfBraidingScalar]

/-- The self-braiding of the unit is the identity, so its scalar is the identity. -/
@[simp]
theorem selfBraidingScalar_tensorUnit : selfBraidingScalar (𝟙_ C) = 𝟙 _ := by
  rw [eq_comm, eq_selfBraidingScalar_iff]
  simp [unitors_inv_equal]

variable {X} in
/-- Isomorphic invertible objects have the same self-braiding scalar. -/
theorem selfBraidingScalar_eq_of_iso {Y : C} [IsInvertible Y] (e : X ≅ Y) :
    selfBraidingScalar X = selfBraidingScalar Y := by
  rw [eq_selfBraidingScalar_iff, ← cancel_epi (e.hom ⊗ₘ e.hom),
    BraidedCategory.braiding_naturality, braiding_eq_selfBraidingScalar X]
  have h := End.scalarRightHom_naturality (.of (selfBraidingScalar X)) (e.hom ⊗ₘ e.hom)
  simpa only [TauCeti.scalarRightHom_apply_asHom] using h

end Braided

/-- In a symmetric monoidal category the self-braiding of an invertible object squares to the
identity, hence so does its scalar. -/
@[simp]
theorem selfBraidingScalar_comp_self {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X : C) [IsInvertible X] :
    selfBraidingScalar X ≫ selfBraidingScalar X = 𝟙 _ := by
  apply (tensorLeft (X ⊗ X)).map_injective
  dsimp
  rw [whiskerLeft_comp, whiskerLeft_selfBraidingScalar]
  simp

/-- In a symmetric monoidal category, the self-braiding scalar is multiplicative. This fails in a
braided category, where the double braiding of `X` and `Y` also contributes. -/
@[simp]
theorem selfBraidingScalar_tensorObj {C : Type*} [Category* C] [MonoidalCategory C]
    [SymmetricCategory C] (X Y : C) [IsInvertible X] [IsInvertible Y] :
    selfBraidingScalar (X ⊗ Y) = selfBraidingScalar X ≫ selfBraidingScalar Y := by
  symm
  have hβ (Z : C) [IsInvertible Z] :
      (β_ Z Z).hom = (TauCeti.scalarRightHom (Z ⊗ Z) (.of (selfBraidingScalar Z))).asHom := by
    rw [TauCeti.scalarRightHom_apply_asHom, braiding_eq_selfBraidingScalar Z]
  have : IsIso (tensorμ X X Y Y) := ⟨tensorδ X X Y Y, by simp, by simp⟩
  -- The middle interchange takes the product of the two self-braidings to the one of `X ⊗ Y`.
  rw [eq_selfBraidingScalar_iff, ← cancel_epi (tensorμ X X Y Y),
    SymmetricCategory.tensorμ_braid_swap, hβ X, hβ Y, tensorHom_def',
    End.scalarRightHom_whiskerRight, End.whiskerLeft_scalarRightHom, Category.assoc,
    End.scalarRightHom_naturality, Category.assoc, End.scalarRightHom_naturality_assoc]
  simp [TauCeti.scalarRightHom_apply_asHom]

end MonoidalCategory

/-! ### Tensor inverses are duals -/

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- **An object with a tensor inverse is dualizable.** Isomorphisms `e₁ : X ⊗ Y ≅ 𝟙_ C` and
`e₂ : Y ⊗ X ≅ 𝟙_ C` give an exact pairing of `X` with `Y` whose coevaluation is `e₁⁻¹`. Its
evaluation is `e₂` corrected by the zigzag of `e₂⁻¹` and `e₁` (the inverse of the zigzag of `e₁⁻¹`
and `e₂`), so that the zigzag identities hold; this is Mathlib's
`CategoryTheory.Bicategory.adjointifyCounit` in the one-object bicategory of `C`.

Not an instance: `Y` and both isomorphisms are choices. -/
@[instance_reducible]
noncomputable def exactPairingOfIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    ExactPairing X Y where
  coevaluation' := e₁.inv
  evaluation' :=
    Y ◁ ((ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X Y X).inv ≫ e₁.hom ▷ X ≫ (λ_ X).hom) ≫ e₂.hom
  coevaluation_evaluation' := by
    have h := (Bicategory.Equivalence.mkOfAdjointifyCounit (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) (f := X) (g := Y) e₁.symm e₂).right_triangle_hom
    dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit] at h
    rw [Bicategory.rightZigzag_eq, Bicategory.adjointifyCounit_hom] at h
    -- `h` is the claim in the one-object bicategory of `C`, whose whiskerings, associator and
    -- unitors are by definition those of `C`
    exact h
  evaluation_coevaluation' := by
    have h := (Bicategory.Equivalence.mkOfAdjointifyCounit (a := MonoidalSingleObj.star C)
      (b := MonoidalSingleObj.star C) (f := X) (g := Y) e₁.symm e₂).left_triangle_hom
    dsimp only [Bicategory.Equivalence.mkOfAdjointifyCounit] at h
    rw [Bicategory.leftZigzag_eq, Bicategory.adjointifyCounit_hom] at h
    -- `h` is the claim in the one-object bicategory of `C`, whose whiskerings, associator and
    -- unitors are by definition those of `C`
    exact h

/-- The coevaluation of the exact pairing of an object with its tensor inverse is `e₁⁻¹`. -/
@[simp]
theorem exactPairingOfIso_coevaluation (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    @ExactPairing.coevaluation C _ _ X Y (exactPairingOfIso e₁ e₂) = e₁.inv :=
  (rfl)

/-- The evaluation of the exact pairing of an object with its tensor inverse is `e₂`, corrected
by the zigzag of `e₂⁻¹` and `e₁` (the inverse of the zigzag of `e₁⁻¹` and `e₂`). -/
@[simp]
theorem exactPairingOfIso_evaluation (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) :
    @ExactPairing.evaluation C _ _ X Y (exactPairingOfIso e₁ e₂) =
      Y ◁ ((ρ_ X).inv ≫ X ◁ e₂.inv ≫ (α_ X Y X).inv ≫ e₁.hom ▷ X ≫ (λ_ X).hom) ≫ e₂.hom :=
  (rfl)

/-- In a closed monoidal category, the internal hom from an object with a tensor inverse into the
unit is the inverse: Tau Ceti's `TauCeti.ihomUnitIso` for the exact pairing
`exactPairingOfIso e₂ e₁` of `Y` with `X`. -/
noncomputable def ihomUnitIsoOfIso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) [Closed X] :
    (X ⟶[C] 𝟙_ C) ≅ Y :=
  letI := exactPairingOfIso e₂ e₁
  TauCeti.ihomUnitIso Y X

/-- The comparison `Y ⟶ (X ⟶[C] 𝟙_ C)` is the transpose of the evaluation of the exact pairing
`exactPairingOfIso e₂ e₁`. -/
theorem ihomUnitIsoOfIso_inv (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) [Closed X] :
    (ihomUnitIsoOfIso e₁ e₂).inv =
      MonoidalClosed.curry
        (X ◁ ((ρ_ Y).inv ≫ Y ◁ e₁.inv ≫ (α_ Y X Y).inv ≫ e₂.hom ▷ Y ≫ (λ_ Y).hom) ≫ e₁.hom) :=
  letI := exactPairingOfIso e₂ e₁
  TauCeti.ihomUnitIso_inv Y X

/-- For an object `X` with tensor inverse `Y`, the transpose `Y ⟶ (X ⟶[C] 𝟙_ C)` of a given
isomorphism `X ⊗ Y ≅ 𝟙_ C` is an isomorphism. It need not be the inverse of `ihomUnitIsoOfIso`,
which is the transpose of `e₁` corrected by an automorphism of `Y`. -/
theorem isIso_curry_of_iso (e₁ : X ⊗ Y ≅ 𝟙_ C) (e₂ : Y ⊗ X ≅ 𝟙_ C) [Closed X] :
    IsIso (MonoidalClosed.curry e₁.hom) := by
  let c : Y ⟶ Y := (ρ_ Y).inv ≫ Y ◁ e₁.inv ≫ (α_ Y X Y).inv ≫ e₂.hom ▷ Y ≫ (λ_ Y).hom
  have : IsIso (c ≫ MonoidalClosed.curry e₁.hom) := by
    rw [← MonoidalClosed.curry_natural_left, ← ihomUnitIsoOfIso_inv]
    infer_instance
  exact IsIso.of_isIso_comp_left c _

/-- In an exact pairing of `X` with `Y`, the object `Y` is invertible exactly when `X` is. A tensor
inverse of either object is a dual of that same object, hence isomorphic to the other object; the
proof transports the equivalence across the adjunction `tensorLeft Y ⊣ tensorLeft X`. -/
theorem ExactPairing.isInvertible_iff (X Y : C) [ExactPairing X Y] :
    IsInvertible Y ↔ IsInvertible X :=
  let adj := tensorLeftAdjunction X Y
  ⟨fun _ ↦ ⟨adj.isEquivalence_right_of_isEquivalence_left⟩,
    fun _ ↦ ⟨adj.isEquivalence_left_of_isEquivalence_right⟩⟩

/-- The chosen right dual of an object is invertible exactly when the object is. -/
@[simp]
theorem MonoidalCategory.isInvertible_rightDual_iff (X : C) [HasRightDual X] :
    IsInvertible Xᘁ ↔ IsInvertible X :=
  ExactPairing.isInvertible_iff X Xᘁ

/-- The chosen left dual of an object is invertible exactly when the object is. -/
@[simp]
theorem MonoidalCategory.isInvertible_leftDual_iff (X : C) [HasLeftDual X] :
    IsInvertible (ᘁX) ↔ IsInvertible X :=
  (ExactPairing.isInvertible_iff (ᘁX) X).symm

/-- An invertible object has a right dual: an exact pairing with some object. -/
theorem MonoidalCategory.IsInvertible.nonempty_hasRightDual (X : C) [IsInvertible X] :
    Nonempty (HasRightDual X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact ⟨@HasRightDual.mk _ _ _ X Y (exactPairingOfIso e₁ e₂)⟩

/-- An invertible object has a left dual: an exact pairing with some object. -/
theorem MonoidalCategory.IsInvertible.nonempty_hasLeftDual (X : C) [IsInvertible X] :
    Nonempty (HasLeftDual X) := by
  obtain ⟨Y, ⟨e₁⟩, ⟨e₂⟩⟩ := IsInvertible.exists_tensorIso X
  exact ⟨@HasLeftDual.mk _ _ _ X Y (exactPairingOfIso e₂ e₁)⟩

end CategoryTheory
