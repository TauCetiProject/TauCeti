/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport.Basic
public import TauCeti.CategoryTheory.Limits.Preserves.Finite
import TauCeti.CategoryTheory.GradedObject.Monoidal

/-!
# The monoidal category of finitely supported graded objects

Let `C` be a monoidal category with zero morphisms and finite coproducts, whose tensor product
preserves finite coproducts in each variable, for instance a preadditive monoidal category with
finite biproducts whose tensor product is additive in each variable (`MonoidalPreadditive`). Let `I`
be an additive monoid. The finitely supported `I`-graded objects of `C` form a monoidal category,
with `(X ⊗ Y) n = ∐_{i + j = n} X i ⊗ Y j`.

Mathlib's monoidal structure on all graded objects needs the coproducts over the fibres of the
addition of `I`, which are infinite for an infinite group `I`. For finitely supported objects only
finitely many summands are nonzero, so finite coproducts suffice. The associator, the unitors and
their coherence are those of `CategoryTheory.GradedObject.Monoidal`.

## Main definitions

* `CategoryTheory.GradedObject.finiteSupportMonoidalCategory`: the monoidal structure on
  `CategoryTheory.GradedObject.FinitelySupported I C`.
* `CategoryTheory.GradedObject.finiteSupportMonoidalCategory.ι` and
  `CategoryTheory.GradedObject.finiteSupportMonoidalCategory.desc`: the inclusions of the summands
  `X i ⊗ Y j` and the morphisms out of a component of `X ⊗ Y`.

## Main results

In the namespace `CategoryTheory.GradedObject.finiteSupportMonoidalCategory`:

* `hom_ext`, `hom_ext₃` and `hom_ext₃'`: morphisms out of `X ⊗ Y`, `X ⊗ (Y ⊗ Z)` and
  `(X ⊗ Y) ⊗ Z` are determined by their restrictions to the summands.
* `ι_tensorHom`, `ι_associator_hom`, `ι_associator_inv`, `ι_leftUnitor_hom` and
  `ι_rightUnitor_hom`: the structure morphisms on the summands. The `simp` lemmas
  `ι_associator_hom_rfl` and `ι_associator_inv_rfl` are the forms that match `hom_ext₃'` and
  `hom_ext₃`.
* `leftUnitor_inv_apply` and `rightUnitor_inv_apply`: the components of the inverses of the
  unitors.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

namespace GradedObject

variable {I C : Type*} [Category* C]

private theorem fact_obj (X : FinitelySupported I C) : Fact X.obj.HasFiniteSupport := ⟨X.property⟩

variable [AddMonoid I] [MonoidalCategory C] [HasZeroMorphisms C] [HasFiniteCoproducts C]

private theorem fact_tensorUnit [DecidableEq I] :
    Fact (Monoidal.tensorUnit : GradedObject I C).HasFiniteSupport :=
  ⟨hasFiniteSupport_single 0 _⟩

-- With the zero object, Mathlib finds that the tensor product preserves zero morphisms.
attribute [local instance] fact_obj fact_tensorUnit hasZeroObject_of_hasInitial_object

variable [∀ A : C, PreservesFiniteCoproducts (tensorLeft A)]
  [∀ A : C, PreservesFiniteCoproducts (tensorRight A)]

section Hypotheses

/-! The conditions under which Mathlib constructs the associator and proves the coherence laws, for
finitely supported objects. The assumption of finite support is found by instance search. -/

variable (X Y Z W : GradedObject I C) [hX : Fact X.HasFiniteSupport] [hY : Fact Y.HasFiniteSupport]
  [hZ : Fact Z.HasFiniteSupport] [hW : Fact W.HasFiniteSupport]

private theorem hasTensor_of_fact : HasTensor X Y := hX.out.hasTensor hY.out

attribute [local instance] hasTensor_of_fact

private theorem fact_tensorObj : Fact (Monoidal.tensorObj X Y).HasFiniteSupport :=
  ⟨hX.out.tensorObj hY.out⟩

attribute [local instance] fact_tensorObj

omit hZ in
private theorem hasGoodTensor₁₂Tensor_of_fact : HasGoodTensor₁₂Tensor X Y Z := fun _ _ ↦
  preservesColimit_of_finite_setOf_not_isZero _ _
    ((hX.out.mapBifunctor (curriedTensor C) hY.out).finite_setOf_not_isZero_comp
      Subtype.val_injective)

omit hX in
private theorem hasGoodTensorTensor₂₃_of_fact : HasGoodTensorTensor₂₃ X Y Z := fun _ _ ↦
  preservesColimit_of_finite_setOf_not_isZero _ _
    ((hY.out.mapBifunctor (curriedTensor C) hZ.out).finite_setOf_not_isZero_comp
      Subtype.val_injective)

omit hX in
private theorem hasTensor₄ObjExt_of_fact : HasTensor₄ObjExt X Y Z W := fun _ _ ↦
  preservesColimit_of_finite_setOf_not_isZero _ _
    ((hY.out.mapBifunctor (curriedTensor C)
      (hZ.out.mapBifunctor (curriedTensor C) hW.out)).finite_setOf_not_isZero_comp
        Subtype.val_injective)

attribute [local instance] hasGoodTensor₁₂Tensor_of_fact hasGoodTensorTensor₂₃_of_fact
  hasTensor₄ObjExt_of_fact

variable [DecidableEq I]

/-- **The finitely supported `I`-graded objects of `C` form a monoidal category**, with
`(X ⊗ Y) n = ∐_{i + j = n} X i ⊗ Y j`, if the tensor product of `C` preserves finite coproducts in
each variable. No coproducts over the fibres of the addition of `I` are assumed.

If `GradedObject I C` is itself monoidal, for instance if `I` is finite, then the finitely supported
objects should not be given a second monoidal structure as a full subcategory of it. -/
@[no_expose]
noncomputable instance finiteSupportMonoidalCategory :
    MonoidalCategory (FinitelySupported I C) where
  tensorObj X Y := ⟨Monoidal.tensorObj X.obj Y.obj, (fact_tensorObj X.obj Y.obj).out⟩
  tensorHom f g := ObjectProperty.homMk (Monoidal.tensorHom f.hom g.hom)
  tensorHom_def f g := ObjectProperty.hom_ext _ (Monoidal.tensorHom_def f.hom g.hom)
  whiskerLeft X _ _ g := ObjectProperty.homMk (Monoidal.whiskerLeft X.obj g.hom)
  whiskerRight f Y := ObjectProperty.homMk (Monoidal.whiskerRight f.hom Y.obj)
  tensorUnit := ⟨Monoidal.tensorUnit, fact_tensorUnit.out⟩
  associator X Y Z := ObjectProperty.isoMk _ (Monoidal.associator X.obj Y.obj Z.obj)
  associator_naturality f g h :=
    ObjectProperty.hom_ext _ (Monoidal.associator_naturality f.hom g.hom h.hom)
  leftUnitor X := ObjectProperty.isoMk _ (Monoidal.leftUnitor X.obj)
  leftUnitor_naturality f := ObjectProperty.hom_ext _ (Monoidal.leftUnitor_naturality f.hom)
  rightUnitor X := ObjectProperty.isoMk _ (Monoidal.rightUnitor X.obj)
  rightUnitor_naturality f := ObjectProperty.hom_ext _ (Monoidal.rightUnitor_naturality f.hom)
  id_tensorHom_id X Y := ObjectProperty.hom_ext _ (Monoidal.id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ObjectProperty.hom_ext _ (Monoidal.tensorHom_comp_tensorHom f₁.hom g₁.hom f₂.hom g₂.hom)
  pentagon X Y Z W := ObjectProperty.hom_ext _ (Monoidal.pentagon X.obj Y.obj Z.obj W.obj)
  triangle X Y := ObjectProperty.hom_ext _ (Monoidal.triangle X.obj Y.obj)

namespace finiteSupportMonoidalCategory

variable (X Y Z : FinitelySupported I C)

/-- The inclusion of the summand `X i ⊗ Y j` into the component of `X ⊗ Y` of degree `n = i + j`. -/
noncomputable def ι (i j n : I) (h : i + j = n) : X.obj i ⊗ Y.obj j ⟶ (X ⊗ Y).obj n :=
  Monoidal.ιTensorObj X.obj Y.obj i j n h

variable {X Y Z} in
/-- Morphisms from a component of `X ⊗ Y` are determined by their restrictions to the summands. -/
@[ext]
theorem hom_ext {A : C} {n : I} {f g : (X ⊗ Y).obj n ⟶ A}
    (h : ∀ (i j : I) (hij : i + j = n), ι X Y i j n hij ≫ f = ι X Y i j n hij ≫ g) : f = g :=
  Monoidal.tensorObj_ext f g h

variable {X Y} in
/-- The morphism from a component of `X ⊗ Y` given by morphisms from the summands. -/
noncomputable def desc {A : C} {n : I} (f : ∀ i j : I, i + j = n → (X.obj i ⊗ Y.obj j ⟶ A)) :
    (X ⊗ Y).obj n ⟶ A :=
  Monoidal.tensorObjDesc f

@[reassoc (attr := simp)]
theorem ι_desc {A : C} {n : I} (f : ∀ i j : I, i + j = n → (X.obj i ⊗ Y.obj j ⟶ A)) (i j : I)
    (h : i + j = n) : ι X Y i j n h ≫ desc f = f i j h :=
  Monoidal.ι_tensorObjDesc f i j h

@[reassoc (attr := simp)]
theorem ι_tensorHom {X X' Y Y' : FinitelySupported I C}
    (f : X ⟶ X') (g : Y ⟶ Y') (i j n : I) (h : i + j = n) :
    ι X Y i j n h ≫ (f ⊗ₘ g).hom n = (f.hom i ⊗ₘ g.hom j) ≫ ι X' Y' i j n h :=
  Monoidal.ι_tensorHom f.hom g.hom i j n h

variable {Y Z} in
@[reassoc (attr := simp)]
theorem ι_whiskerLeft (g : Y ⟶ Z) (i j n : I) (h : i + j = n) :
    ι X Y i j n h ≫ (X ◁ g).hom n = X.obj i ◁ g.hom j ≫ ι X Z i j n h := by
  simpa using ι_tensorHom (𝟙 X) g i j n h

variable {X Y} in
@[reassoc (attr := simp)]
theorem ι_whiskerRight (f : X ⟶ Y) (i j n : I) (h : i + j = n) :
    ι X Z i j n h ≫ (f ▷ Z).hom n = f.hom i ▷ Z.obj j ≫ ι Y Z i j n h := by
  simpa using ι_tensorHom f (𝟙 Z) i j n h

/-- On the summand `(X i₁ ⊗ Y i₂) ⊗ Z i₃` the associator is the associator of `C`. -/
@[reassoc]
theorem ι_associator_hom (i₁ i₂ i₃ i₁₂ i₂₃ n : I) (h₁₂ : i₁ + i₂ = i₁₂) (h₂₃ : i₂ + i₃ = i₂₃)
    (h : i₁₂ + i₃ = n) :
    ι X Y i₁ i₂ i₁₂ h₁₂ ▷ Z.obj i₃ ≫ ι (X ⊗ Y) Z i₁₂ i₃ n h ≫ (α_ X Y Z).hom.hom n =
      (α_ _ _ _).hom ≫ X.obj i₁ ◁ ι Y Z i₂ i₃ i₂₃ h₂₃ ≫
        ι X (Y ⊗ Z) i₁ i₂₃ n (by rw [← h₂₃, ← add_assoc, h₁₂, h]) := by
  subst h₁₂ h₂₃
  exact (Category.assoc _ _ _).symm.trans
    (Monoidal.ιTensorObj₃'_associator_hom X.obj Y.obj Z.obj i₁ i₂ i₃ n h)

/-- On the summand `X i₁ ⊗ (Y i₂ ⊗ Z i₃)` the inverse of the associator is the inverse of the
associator of `C`. -/
@[reassoc]
theorem ι_associator_inv (i₁ i₂ i₃ i₁₂ i₂₃ n : I) (h₁₂ : i₁ + i₂ = i₁₂) (h₂₃ : i₂ + i₃ = i₂₃)
    (h : i₁₂ + i₃ = n) :
    X.obj i₁ ◁ ι Y Z i₂ i₃ i₂₃ h₂₃ ≫ ι X (Y ⊗ Z) i₁ i₂₃ n (by rw [← h₂₃, ← add_assoc, h₁₂, h]) ≫
        (α_ X Y Z).inv.hom n =
      (α_ _ _ _).inv ≫ ι X Y i₁ i₂ i₁₂ h₁₂ ▷ Z.obj i₃ ≫ ι (X ⊗ Y) Z i₁₂ i₃ n h := by
  subst h₁₂ h₂₃
  exact (Category.assoc _ _ _).symm.trans
    (Monoidal.ιTensorObj₃_associator_inv X.obj Y.obj Z.obj i₁ i₂ i₃ n h)

/-- The case of `ι_associator_hom` in which the intermediate degrees are the sums `i₁ + i₂` and
`i₂ + i₃`, as in `hom_ext₃'`. -/
@[reassoc (attr := simp)]
theorem ι_associator_hom_rfl (i₁ i₂ i₃ n : I) (h : i₁ + i₂ + i₃ = n) :
    ι X Y i₁ i₂ (i₁ + i₂) rfl ▷ Z.obj i₃ ≫ ι (X ⊗ Y) Z (i₁ + i₂) i₃ n h ≫ (α_ X Y Z).hom.hom n =
      (α_ _ _ _).hom ≫ X.obj i₁ ◁ ι Y Z i₂ i₃ (i₂ + i₃) rfl ≫
        ι X (Y ⊗ Z) i₁ (i₂ + i₃) n (by rw [← add_assoc, h]) :=
  ι_associator_hom X Y Z i₁ i₂ i₃ _ _ n rfl rfl h

/-- The case of `ι_associator_inv` in which the intermediate degrees are the sums `i₁ + i₂` and
`i₂ + i₃`, as in `hom_ext₃`. -/
@[reassoc (attr := simp)]
theorem ι_associator_inv_rfl (i₁ i₂ i₃ n : I) (h : i₁ + (i₂ + i₃) = n) :
    X.obj i₁ ◁ ι Y Z i₂ i₃ (i₂ + i₃) rfl ≫ ι X (Y ⊗ Z) i₁ (i₂ + i₃) n h ≫ (α_ X Y Z).inv.hom n =
      (α_ _ _ _).inv ≫ ι X Y i₁ i₂ (i₁ + i₂) rfl ▷ Z.obj i₃ ≫
        ι (X ⊗ Y) Z (i₁ + i₂) i₃ n (by rw [add_assoc, h]) :=
  ι_associator_inv X Y Z i₁ i₂ i₃ _ _ n rfl rfl (by rw [add_assoc, h])

variable {X Y Z} in
/-- Morphisms from a component of `X ⊗ (Y ⊗ Z)` are determined by their restrictions to the summands
`X i₁ ⊗ (Y i₂ ⊗ Z i₃)`. -/
@[ext (iff := false)]
theorem hom_ext₃ {A : C} {n : I} {f g : (X ⊗ (Y ⊗ Z)).obj n ⟶ A}
    (h : ∀ (i₁ i₂ i₃ : I) (hi : i₁ + (i₂ + i₃) = n),
      X.obj i₁ ◁ ι Y Z i₂ i₃ _ rfl ≫ ι X (Y ⊗ Z) i₁ (i₂ + i₃) n hi ≫ f =
        X.obj i₁ ◁ ι Y Z i₂ i₃ _ rfl ≫ ι X (Y ⊗ Z) i₁ (i₂ + i₃) n hi ≫ g) : f = g :=
  Monoidal.tensorObj₃_ext (X₁ := X.obj) (X₂ := Y.obj) (X₃ := Z.obj) f g fun i₁ i₂ i₃ hi ↦
    (Category.assoc _ _ _).trans
      ((h i₁ i₂ i₃ (by rw [← add_assoc, hi])).trans (Category.assoc _ _ _).symm)

variable {X Y Z} in
/-- Morphisms from a component of `(X ⊗ Y) ⊗ Z` are determined by their restrictions to the summands
`(X i₁ ⊗ Y i₂) ⊗ Z i₃`. -/
@[ext (iff := false)]
theorem hom_ext₃' {A : C} {n : I} {f g : ((X ⊗ Y) ⊗ Z).obj n ⟶ A}
    (h : ∀ (i₁ i₂ i₃ : I) (hi : i₁ + i₂ + i₃ = n),
      ι X Y i₁ i₂ _ rfl ▷ Z.obj i₃ ≫ ι (X ⊗ Y) Z (i₁ + i₂) i₃ n hi ≫ f =
        ι X Y i₁ i₂ _ rfl ▷ Z.obj i₃ ≫ ι (X ⊗ Y) Z (i₁ + i₂) i₃ n hi ≫ g) : f = g :=
  Monoidal.tensorObj₃'_ext (X₁ := X.obj) (X₂ := Y.obj) (X₃ := Z.obj) f g fun i₁ i₂ i₃ hi ↦
    (Category.assoc _ _ _).trans ((h i₁ i₂ i₃ hi).trans (Category.assoc _ _ _).symm)

variable (I C) in
/-- The component of degree `0` of the unit object is the unit object of `C`. -/
noncomputable def unitIso :
    (𝟙_ (FinitelySupported I C)).obj 0 ≅ 𝟙_ C :=
  Monoidal.tensorUnit₀

/-- The components of nonzero degree of the unit object are zero. -/
theorem isZero_tensorUnit_obj {i : I} (hi : i ≠ 0) :
    IsZero ((𝟙_ (FinitelySupported I C)).obj i) :=
  (Monoidal.isInitialTensorUnitApply i hi).isZero

@[reassoc (attr := simp)]
theorem ι_leftUnitor_hom (i : I) :
    ι (𝟙_ _) X 0 i i (zero_add i) ≫ (λ_ X).hom.hom i =
      (unitIso I C).hom ▷ X.obj i ≫ (λ_ (X.obj i)).hom :=
  Monoidal.ιTensorObj_leftUnitor_hom X.obj i

/-- The inverse of the left unitor in degree `i` is the inclusion of the summand of degree
`(0, i)`. -/
@[reassoc]
theorem leftUnitor_inv_apply (i : I) :
    (λ_ X).inv.hom i =
      (λ_ (X.obj i)).inv ≫ (unitIso I C).inv ▷ X.obj i ≫ ι (𝟙_ _) X 0 i i (zero_add i) :=
  Monoidal.leftUnitor_inv_apply X.obj i

@[reassoc (attr := simp)]
theorem ι_rightUnitor_hom (i : I) :
    ι X (𝟙_ _) i 0 i (add_zero i) ≫ (ρ_ X).hom.hom i =
      X.obj i ◁ (unitIso I C).hom ≫ (ρ_ (X.obj i)).hom :=
  Monoidal.ιTensorObj_rightUnitor_hom X.obj i

/-- The inverse of the right unitor in degree `i` is the inclusion of the summand of degree
`(i, 0)`. -/
@[reassoc]
theorem rightUnitor_inv_apply (i : I) :
    (ρ_ X).inv.hom i =
      (ρ_ (X.obj i)).inv ≫ X.obj i ◁ (unitIso I C).inv ≫ ι X (𝟙_ _) i 0 i (add_zero i) :=
  Monoidal.rightUnitor_inv_apply X.obj i

end finiteSupportMonoidalCategory

end Hypotheses

/-- The assumptions hold for a preadditive monoidal category with finite biproducts and an additive
tensor product (`MonoidalPreadditive`). -/
noncomputable example {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C] : MonoidalCategory (FinitelySupported ℤ C) :=
  inferInstance

end GradedObject

end CategoryTheory
