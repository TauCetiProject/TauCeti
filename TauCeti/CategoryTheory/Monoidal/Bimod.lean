/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Bicategory.End

/-!
# The tensor product of bimodules: universal property and monoidal structure

Let `R`, `S` and `T` be monoid objects in a monoidal category `C` with coequalizers. Mathlib's
tensor product `Bimod.tensorBimod P Q` of an `R`-`S`-bimodule `P` and an `S`-`T`-bimodule `Q` is
the coequalizer `P ⊗_S Q` of the two actions of `S` on `P ⊗ S ⊗ Q`. This file records its
universal property: when tensoring on either side preserves (universe-`0` small) colimits,
morphisms of `R`-`T`-bimodules `P ⊗_S Q ⟶ W` correspond to `S`-balanced morphisms
`P ⊗ Q ⟶ W` that are compatible with the outer actions of `R` and `T`. The correspondence is
natural in `P`, `Q` and `W`.

When `R = S = T`, Mathlib's bicategory `Bimod.monBicategory` of monoids and bimodules makes the
category `Bimod R R` of endomorphisms of `R` a monoidal category, under `Bimod.tensorBimod`. This
file records that instance and describes its structure maps on representatives in the tensor
products of the underlying objects.

For bimodules in `ModuleCat R`, import `Mathlib.Algebra.Category.ModuleCat.Colimits`,
`Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed` and
`Mathlib.CategoryTheory.Monoidal.Closed.Braided`. Mathlib then supplies coequalizers and
preservation of colimits by tensoring on both sides, so `Bimod.monoidalCategory` can be
synthesized without a separate module-category tensor-right instance.

## Main definitions

* `Bimod.outerTensor P Q`: the tensor product `P ⊗ Q` of an `R`-`S`-bimodule and an
  `S'`-`T`-bimodule as an `R`-`T`-bimodule, not balanced over the inner monoids.
* `Bimod.actLeftHom`, `Bimod.actRightHom`: the actions on a bimodule `P` as morphisms of bimodules
  `R ⊗ P ⟶ P` and `P ⊗ S ⟶ P` out of outer tensor products with regular bimodules.
* `Bimod.tensorBimodπ P Q`: the quotient map `P ⊗ Q ⟶ P ⊗_S Q` as a morphism of bimodules.
* `Bimod.tensorπ P Q : P.X ⊗ Q.X ⟶ (P.tensorBimod Q).X`: the quotient map onto `P ⊗_S Q`, and
  `Bimod.tensorDesc`, the factorization of a balanced morphism through it.
* `Bimod.whiskerLeftTensorDesc X`: the factorization through `X ⊗ (P ⊗_S Q)` of a morphism out of
  `X ⊗ (P ⊗ Q)` that is balanced over `S`.
* `Bimod.BalancedHom P Q W`: the `S`-balanced morphisms `P ⊗ Q ⟶ W` compatible with the left
  action of `R` and the right action of `T`.
* `Bimod.tensorBimodHomEquiv`: the universal property
  `(P.tensorBimod Q ⟶ W) ≃ Bimod.BalancedHom P Q W`, with inverse `Bimod.tensorBimodDesc`.
* `Bimod.monoidalCategory`: the monoidal category of `R`-`R`-bimodules under the tensor product of
  bimodules.

## Main statements

* `Bimod.tensorBimodHomEquiv_comp`, `Bimod.tensorBimodHomEquiv_whiskerLeft_comp` and
  `Bimod.tensorBimodHomEquiv_whiskerRight_comp`: naturality of the universal property.
* `Bimod.tensorπ_whiskerLeft_hom`, `Bimod.tensorπ_whiskerRight_hom`,
  `Bimod.tensorπ_associatorBimod_hom_hom`, `Bimod.tensorπ_leftUnitorBimod_hom_hom` and
  `Bimod.tensorπ_rightUnitorBimod_hom_hom`: whiskering, the associator and the unitors on
  representatives, for bimodules over mixed monoids.
* `Bimod.whiskerLeft_def` and `Bimod.whiskerRight_def`: the monoidal whiskerings of bimodules are
  `Bimod.whiskerLeft` and `Bimod.whiskerRight`.
* `Bimod.tensorπ_associator_hom_hom`, `Bimod.tensorπ_leftUnitor_hom_hom` and
  `Bimod.tensorπ_rightUnitor_hom_hom`: the same descriptions of the associator and unitors,
  stated in the monoidal category of `R`-`R`-bimodules.
* `Bimod.monBicategory_comp`, `Bimod.monBicategory_id`, `Bimod.monBicategory_whiskerLeft`,
  `Bimod.monBicategory_whiskerRight`, `Bimod.monBicategory_associator_hom`,
  `Bimod.monBicategory_leftUnitor_hom` and `Bimod.monBicategory_rightUnitor_hom`: the composition,
  identities, whiskerings, associator and unitors of Mathlib's bicategory `Bimod.monBicategory`
  are the tensor product, regular bimodules, whiskerings, associator and unitors of bimodules.
* `Bimod.tensorBimod_actRight_eq`: in a braided category, the tensor product of bimodules whose
  right actions are their left actions moved through the braiding again has this property.

## References

* P. Etingof, S. Gelaki, D. Nikshych and V. Ostrik, *Tensor categories*, Mathematical Surveys
  and Monographs 205, American Mathematical Society, 2015, Sections 7.8 and 7.11.
-/

public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory Limits

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism of bimodules is determined by its underlying morphism. -/
instance forget_faithful {A B : Mon C} : (forget A (B := B)).Faithful where
  map_injective h := hom_ext _ _ h

section OuterTensor

variable {P Q Q' R : Mon C}

/-- The tensor product `M ⊗ N` of a `P`-`Q`-bimodule `M` and a `Q'`-`R`-bimodule `N` as a
`P`-`R`-bimodule, with `P` acting on `M` and `R` acting on `N`. Unlike `Bimod.tensorBimod`, it is
not balanced over the inner monoids. -/
@[expose, implicit_reducible, simps X actLeft actRight]
def outerTensor (M : Bimod P Q) (N : Bimod Q' R) : Bimod P R where
  X := M.X ⊗ N.X
  actLeft := (α_ P.X M.X N.X).inv ≫ M.actLeft ▷ N.X
  one_actLeft := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, one_actLeft]
    monoidal
  left_assoc := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, left_assoc,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]
    monoidal
  actRight := (α_ M.X N.X R.X).hom ≫ M.X ◁ N.actRight
  actRight_one := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, actRight_one]
    monoidal
  right_assoc := by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, right_assoc,
      comp_whiskerRight_assoc, associator_naturality_middle_assoc]
    monoidal
  middle_assoc := by
    rw [comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange]
    monoidal

/-- The left action on a `P`-`Q`-bimodule `M`, as a morphism of bimodules `P ⊗ M ⟶ M` out of the
outer tensor product with the regular bimodule of `P`. -/
def actLeftHom (M : Bimod P Q) : (regular P).outerTensor M ⟶ M where
  hom := M.actLeft
  left_act_hom := (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 M.left_assoc)
  right_act_hom := (Category.assoc _ _ _).trans M.middle_assoc.symm

/-- The underlying morphism of `Bimod.actLeftHom` is the left action. -/
@[simp]
theorem actLeftHom_hom (M : Bimod P Q) : M.actLeftHom.hom = M.actLeft := (rfl)

/-- The right action on a `P`-`Q`-bimodule `M`, as a morphism of bimodules `M ⊗ Q ⟶ M` out of the
outer tensor product with the regular bimodule of `Q`. -/
def actRightHom (M : Bimod P Q) : M.outerTensor (regular Q) ⟶ M where
  hom := M.actRight
  left_act_hom := (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 M.middle_assoc)
  right_act_hom := (Category.assoc _ _ _).trans ((Iso.eq_inv_comp _).1 M.right_assoc)

/-- The underlying morphism of `Bimod.actRightHom` is the right action. -/
@[simp]
theorem actRightHom_hom (M : Bimod P Q) : M.actRightHom.hom = M.actRight := (rfl)

end OuterTensor

section UniversalProperty

variable {R S T : Mon C}

/-- An `S`-balanced morphism `P ⊗ Q ⟶ W` from an `R`-`S`-bimodule and an `S`-`T`-bimodule to an
`R`-`T`-bimodule: it identifies the right action of `S` on `P` with its left action on `Q`, and it
is compatible with the left action of `R` and the right action of `T`. These are the morphisms
that factor through the tensor product `P ⊗_S Q` as morphisms of bimodules
(`Bimod.tensorBimodHomEquiv`). -/
@[ext]
structure BalancedHom (P : Bimod R S) (Q : Bimod S T) (W : Bimod R T) where
  /-- The underlying morphism `P ⊗ Q ⟶ W`. -/
  hom : P.X ⊗ Q.X ⟶ W.X
  /-- The right action of `S` on `P` and its left action on `Q` have the same effect. -/
  balanced : P.actRight ▷ Q.X ≫ hom = (α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ hom
  /-- The morphism is compatible with the left actions of `R` on `P` and on `W`. -/
  left_act_hom : (α_ R.X P.X Q.X).inv ≫ P.actLeft ▷ Q.X ≫ hom = R.X ◁ hom ≫ W.actLeft
  /-- The morphism is compatible with the right actions of `T` on `Q` and on `W`. -/
  right_act_hom : (α_ P.X Q.X T.X).hom ≫ P.X ◁ Q.actRight ≫ hom = hom ▷ T.X ≫ W.actRight

attribute [reassoc] BalancedHom.balanced BalancedHom.left_act_hom BalancedHom.right_act_hom

namespace BalancedHom

variable {P P' : Bimod R S} {Q Q' : Bimod S T} {W W' : Bimod R T}

/-- Postcompose a balanced morphism with a morphism of bimodules. -/
def comp (f : BalancedHom P Q W) (g : W ⟶ W') : BalancedHom P Q W' where
  hom := f.hom ≫ g.hom
  balanced := by rw [f.balanced_assoc]
  left_act_hom := by simp [f.left_act_hom_assoc]
  right_act_hom := by simp [f.right_act_hom_assoc]

@[simp]
theorem comp_hom (f : BalancedHom P Q W) (g : W ⟶ W') : (f.comp g).hom = f.hom ≫ g.hom :=
  (rfl)

/-- Precompose a balanced morphism with a morphism of bimodules in the first factor. -/
def precompLeft (a : P' ⟶ P) (f : BalancedHom P Q W) : BalancedHom P' Q W where
  hom := a.hom ▷ Q.X ≫ f.hom
  balanced := by
    rw [← comp_whiskerRight_assoc, Hom.right_act_hom, comp_whiskerRight_assoc, f.balanced,
      associator_naturality_left_assoc, whisker_exchange_assoc]
  left_act_hom := by
    rw [← comp_whiskerRight_assoc, Hom.left_act_hom, comp_whiskerRight_assoc,
      ← associator_inv_naturality_middle_assoc, f.left_act_hom, whiskerLeft_comp_assoc]
  right_act_hom := by
    rw [comp_whiskerRight, Category.assoc, ← f.right_act_hom, associator_naturality_left_assoc,
      whisker_exchange_assoc]

@[simp]
theorem precompLeft_hom (a : P' ⟶ P) (f : BalancedHom P Q W) :
    (f.precompLeft a).hom = a.hom ▷ Q.X ≫ f.hom :=
  (rfl)

/-- Precompose a balanced morphism with a morphism of bimodules in the second factor. -/
def precompRight (b : Q' ⟶ Q) (f : BalancedHom P Q W) : BalancedHom P Q' W where
  hom := P.X ◁ b.hom ≫ f.hom
  balanced := by
    rw [← whisker_exchange_assoc, f.balanced, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, ← Hom.left_act_hom, whiskerLeft_comp_assoc]
  left_act_hom := by
    rw [whiskerLeft_comp, Category.assoc, ← f.left_act_hom, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
  right_act_hom := by
    rw [← whiskerLeft_comp_assoc, Hom.right_act_hom, whiskerLeft_comp_assoc,
      ← associator_naturality_middle_assoc,
      f.right_act_hom, comp_whiskerRight_assoc]

@[simp]
theorem precompRight_hom (b : Q' ⟶ Q) (f : BalancedHom P Q W) :
    (f.precompRight b).hom = P.X ◁ b.hom ≫ f.hom :=
  (rfl)

end BalancedHom

variable [HasCoequalizers C]

/-- The quotient map `P ⊗ Q ⟶ P ⊗_S Q` onto the tensor product of bimodules. -/
noncomputable def tensorπ (P : Bimod R S) (Q : Bimod S T) : P.X ⊗ Q.X ⟶ TensorBimod.X P Q :=
  coequalizer.π _ _

/-- The quotient map onto `P ⊗_S Q` identifies the right action of `S` on `P` with its left
action on `Q`. -/
@[reassoc]
theorem tensorπ_condition (P : Bimod R S) (Q : Bimod S T) :
    P.actRight ▷ Q.X ≫ tensorπ P Q = (α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ tensorπ P Q :=
  (coequalizer.condition _ _).trans (Category.assoc _ _ _)

instance (P : Bimod R S) (Q : Bimod S T) : Epi (tensorπ P Q) :=
  inferInstanceAs (Epi (coequalizer.π _ _))

/-- Morphisms out of `P ⊗_S Q` are determined by their composites with the quotient map. -/
@[ext]
theorem tensor_hom_ext {P : Bimod R S} {Q : Bimod S T} {Z : C} {f g : TensorBimod.X P Q ⟶ Z}
    (h : tensorπ P Q ≫ f = tensorπ P Q ≫ g) : f = g :=
  (cancel_epi _).1 h

/-- A morphism out of `P ⊗ Q` identifying the right action of `S` on `P` with its left action on
`Q` factors through `P ⊗_S Q`. -/
noncomputable def tensorDesc {P : Bimod R S} {Q : Bimod S T} {Z : C} (f : P.X ⊗ Q.X ⟶ Z)
    (hf : P.actRight ▷ Q.X ≫ f = (α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ f) :
    TensorBimod.X P Q ⟶ Z :=
  coequalizer.desc f (hf.trans (Category.assoc _ _ _).symm)

/-- The factorization through `P ⊗_S Q` restricts to the given morphism. -/
@[reassoc (attr := simp)]
theorem tensorπ_tensorDesc {P : Bimod R S} {Q : Bimod S T} {Z : C} (f : P.X ⊗ Q.X ⟶ Z)
    (hf : P.actRight ▷ Q.X ≫ f = (α_ P.X S.X Q.X).hom ≫ P.X ◁ Q.actLeft ≫ f) :
    tensorπ P Q ≫ tensorDesc f hf = f :=
  coequalizer.π_desc _ _

/-- Whiskering on the left acts on representatives in `P.X ⊗ Q.X` by whiskering on the left. -/
@[reassoc]
theorem tensorπ_whiskerLeft_hom [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (P : Bimod R S) {Q Q' : Bimod S T} (g : Q ⟶ Q') :
    tensorπ P Q ≫ (whiskerLeft P g).hom = P.X ◁ g.hom ≫ tensorπ P Q' :=
  ι_colimMap _ _

/-- Whiskering on the right acts on representatives in `P.X ⊗ Q.X` by whiskering on the right. -/
@[reassoc]
theorem tensorπ_whiskerRight_hom [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {P P' : Bimod R S} (f : P ⟶ P') (Q : Bimod S T) :
    tensorπ P Q ≫ (whiskerRight f Q).hom = f.hom ▷ Q.X ≫ tensorπ P' Q :=
  ι_colimMap _ _

section TensorLeft

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]

/-- Tensoring on the left preserves the coequalizer defining `P ⊗_S Q`, so the whiskered quotient
map is still an epimorphism. -/
instance (P : Bimod R S) (Q : Bimod S T) (X : C) : Epi (X ◁ tensorπ P Q) :=
  inferInstanceAs (Epi ((tensorLeft X).map (coequalizer.π _ _)))

/-- The monoid `R` acts on `P ⊗_S Q` through its action on `P`. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_tensorπ_actLeft (P : Bimod R S) (Q : Bimod S T) :
    R.X ◁ tensorπ P Q ≫ TensorBimod.actLeft P Q =
      (α_ R.X P.X Q.X).inv ≫ P.actLeft ▷ Q.X ≫ tensorπ P Q :=
  TensorBimod.whiskerLeft_π_actLeft P Q

/-- Since tensoring on the left with `X` preserves the coequalizer `P ⊗_S Q`, a morphism out of
`X ⊗ (P ⊗ Q)` identifying the right action of `S` on `P` with its left action on `Q` factors
through `X ⊗ (P ⊗_S Q)`. -/
noncomputable def whiskerLeftTensorDesc (X : C) {P : Bimod R S} {Q : Bimod S T} {Z : C}
    (f : X ⊗ (P.X ⊗ Q.X) ⟶ Z)
    (hf : X ◁ P.actRight ▷ Q.X ≫ f = X ◁ (α_ P.X S.X Q.X).hom ≫ X ◁ P.X ◁ Q.actLeft ≫ f) :
    X ⊗ TensorBimod.X P Q ⟶ Z :=
  (PreservesCoequalizer.iso (tensorLeft X) _ _).inv ≫ coequalizer.desc f (by
    simpa using hf)

/-- The factorization through `X ⊗ (P ⊗_S Q)` restricts to the given morphism. -/
@[reassoc (attr := simp)]
theorem whiskerLeft_tensorπ_whiskerLeftTensorDesc (X : C) {P : Bimod R S} {Q : Bimod S T}
    {Z : C} (f : X ⊗ (P.X ⊗ Q.X) ⟶ Z)
    (hf : X ◁ P.actRight ▷ Q.X ≫ f = X ◁ (α_ P.X S.X Q.X).hom ≫ X ◁ P.X ◁ Q.actLeft ≫ f) :
    X ◁ tensorπ P Q ≫ whiskerLeftTensorDesc X f hf = f :=
  id_tensor_π_preserves_coequalizer_inv_desc _ _ _ _

end TensorLeft

section TensorRight

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Tensoring on the right preserves the coequalizer defining `P ⊗_S Q`, so the whiskered quotient
map is still an epimorphism. -/
instance (P : Bimod R S) (Q : Bimod S T) (X : C) : Epi (tensorπ P Q ▷ X) :=
  inferInstanceAs (Epi ((tensorRight X).map (coequalizer.π _ _)))

/-- The monoid `T` acts on `P ⊗_S Q` through its action on `Q`. -/
@[reassoc (attr := simp)]
theorem tensorπ_whiskerRight_actRight (P : Bimod R S) (Q : Bimod S T) :
    tensorπ P Q ▷ T.X ≫ TensorBimod.actRight P Q =
      (α_ P.X Q.X T.X).hom ≫ P.X ◁ Q.actRight ≫ tensorπ P Q :=
  TensorBimod.π_tensor_id_actRight P Q

end TensorRight

variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P P' : Bimod R S} {Q Q' : Bimod S T} {W W' : Bimod R T}

/-- The quotient map `P ⊗ Q ⟶ P ⊗_S Q`, as a morphism of `R`-`T`-bimodules out of the outer tensor
product. -/
noncomputable def tensorBimodπ (P : Bimod R S) (Q : Bimod S T) :
    P.outerTensor Q ⟶ P.tensorBimod Q where
  hom := tensorπ P Q
  left_act_hom := by
    rw [outerTensor_actLeft, tensorBimod_actLeft, Category.assoc, whiskerLeft_tensorπ_actLeft]
  right_act_hom := by
    rw [outerTensor_actRight, tensorBimod_actRight, Category.assoc, tensorπ_whiskerRight_actRight]

/-- The underlying morphism of `Bimod.tensorBimodπ` is the quotient map `Bimod.tensorπ`. -/
@[simp]
theorem tensorBimodπ_hom (P : Bimod R S) (Q : Bimod S T) :
    (tensorBimodπ P Q).hom = tensorπ P Q := (rfl)

/-- The morphism of bimodules `P ⊗_S Q ⟶ W` induced by a balanced morphism `P ⊗ Q ⟶ W`. -/
noncomputable def tensorBimodDesc (f : BalancedHom P Q W) : P.tensorBimod Q ⟶ W where
  hom := tensorDesc f.hom f.balanced
  left_act_hom := (cancel_epi (R.X ◁ tensorπ P Q)).1 <| by
    simp only [tensorBimod_actLeft, whiskerLeft_tensorπ_actLeft_assoc, tensorπ_tensorDesc,
      ← whiskerLeft_comp_assoc, f.left_act_hom]
  right_act_hom := (cancel_epi (tensorπ P Q ▷ T.X)).1 <| by
    simp only [tensorBimod_actRight, tensorπ_whiskerRight_actRight_assoc, tensorπ_tensorDesc,
      ← comp_whiskerRight_assoc, f.right_act_hom]

/-- The morphism of bimodules induced by a balanced morphism restricts to it on representatives. -/
@[reassoc (attr := simp)]
theorem tensorπ_tensorBimodDesc_hom (f : BalancedHom P Q W) :
    tensorπ P Q ≫ (tensorBimodDesc f).hom = f.hom :=
  tensorπ_tensorDesc f.hom f.balanced

/-- Morphisms of bimodules out of `P ⊗_S Q` are determined by their composites with the quotient
map. -/
theorem tensorBimod_hom_ext {f g : P.tensorBimod Q ⟶ W}
    (h : tensorπ P Q ≫ f.hom = tensorπ P Q ≫ g.hom) : f = g :=
  Bimod.hom_ext _ _ (tensor_hom_ext h)

/-- The quotient map `P ⊗ Q ⟶ P ⊗_S Q` is an epimorphism of bimodules. -/
instance (P : Bimod R S) (Q : Bimod S T) : Epi (tensorBimodπ P Q) where
  left_cancellation f g h := tensorBimod_hom_ext <| by
    simpa only [comp_hom', tensorBimodπ_hom] using congrArg Hom.hom h

/-- The universal property of the tensor product of bimodules: morphisms of bimodules
`P ⊗_S Q ⟶ W` correspond to `S`-balanced morphisms `P ⊗ Q ⟶ W` compatible with the outer
actions, by composing with the quotient map `P ⊗ Q ⟶ P ⊗_S Q`. -/
noncomputable def tensorBimodHomEquiv : (P.tensorBimod Q ⟶ W) ≃ BalancedHom P Q W where
  toFun g :=
    { hom := tensorπ P Q ≫ g.hom
      balanced := by rw [tensorπ_condition_assoc]
      left_act_hom := by
        rw [← whiskerLeft_tensorπ_actLeft_assoc, ← tensorBimod_actLeft, g.left_act_hom,
          whiskerLeft_comp_assoc]
      right_act_hom := by
        rw [← tensorπ_whiskerRight_actRight_assoc, ← tensorBimod_actRight, g.right_act_hom,
          comp_whiskerRight_assoc] }
  invFun := tensorBimodDesc
  left_inv g := tensorBimod_hom_ext (tensorπ_tensorBimodDesc_hom _)
  right_inv f := BalancedHom.ext (tensorπ_tensorBimodDesc_hom f)

@[simp]
theorem tensorBimodHomEquiv_apply_hom (g : P.tensorBimod Q ⟶ W) :
    (tensorBimodHomEquiv g).hom = tensorπ P Q ≫ g.hom :=
  (rfl)

@[simp]
theorem tensorBimodHomEquiv_symm_apply (f : BalancedHom P Q W) :
    tensorBimodHomEquiv.symm f = tensorBimodDesc f :=
  (rfl)

/-- The universal property is natural in the target bimodule. -/
@[simp]
theorem tensorBimodHomEquiv_comp (g : P.tensorBimod Q ⟶ W) (h : W ⟶ W') :
    tensorBimodHomEquiv (g ≫ h) = (tensorBimodHomEquiv g).comp h :=
  BalancedHom.ext (Category.assoc _ _ _).symm

/-- The universal property is natural in the second factor. -/
theorem tensorBimodHomEquiv_whiskerLeft_comp (b : Q' ⟶ Q) (g : P.tensorBimod Q ⟶ W) :
    tensorBimodHomEquiv (whiskerLeft P b ≫ g) = (tensorBimodHomEquiv g).precompRight b :=
  BalancedHom.ext (tensorπ_whiskerLeft_hom_assoc P b g.hom)

/-- The universal property is natural in the first factor. -/
theorem tensorBimodHomEquiv_whiskerRight_comp (a : P' ⟶ P) (g : P.tensorBimod Q ⟶ W) :
    tensorBimodHomEquiv (whiskerRight a Q ≫ g) = (tensorBimodHomEquiv g).precompLeft a :=
  BalancedHom.ext (tensorπ_whiskerRight_hom_assoc a Q g.hom)

end UniversalProperty

section Coherence

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {R S T U : Mon C}

/-- The associator of bimodules on representatives in `P.X ⊗ Q.X ⊗ L.X` is the associator of the
underlying objects. -/
@[reassoc]
theorem tensorπ_associatorBimod_hom_hom (P : Bimod R S) (Q : Bimod S T) (L : Bimod T U) :
    tensorπ P Q ▷ L.X ≫ tensorπ (P.tensorBimod Q) L ≫ (associatorBimod P Q L).hom.hom =
      (α_ P.X Q.X L.X).hom ≫ P.X ◁ tensorπ Q L ≫ tensorπ P (Q.tensorBimod L) := by
  -- The associator is Mathlib's `AssociatorBimod.hom`, which descends twice along these
  -- coequalizers.
  change coequalizer.π _ _ ▷ L.X ≫ coequalizer.π _ _ ≫ AssociatorBimod.hom P Q L = _
  rw [AssociatorBimod.hom, coequalizer.π_desc]
  apply π_tensor_id_preserves_coequalizer_inv_desc

/-- The left unitor of bimodules is induced by the left action. -/
@[reassoc (attr := simp)]
theorem tensorπ_leftUnitorBimod_hom_hom (P : Bimod R S) :
    tensorπ (regular R) P ≫ (leftUnitorBimod P).hom.hom = P.actLeft :=
  coequalizer.π_desc _ _

/-- The right unitor of bimodules is induced by the right action. -/
@[reassoc (attr := simp)]
theorem tensorπ_rightUnitorBimod_hom_hom (P : Bimod R S) :
    tensorπ P (regular S) ≫ (rightUnitorBimod P).hom.hom = P.actRight :=
  coequalizer.π_desc _ _

end Coherence

section MonBicategory

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

-- These are definitional `rfl` lemmas, so that `simp only` and `dsimp only` can also rewrite
-- the bicategory structure inside dependent types, such as the indices of
-- `Bimod.rightModTensorCompIso`.

/-- Composition of 1-morphisms in `Bimod.monBicategory` is the tensor product of bimodules. -/
theorem monBicategory_comp {A B D : Mon C} (V : Bimod A B) (W : Bimod B D) :
    @CategoryStruct.comp (Mon C) (monBicategory (C := C)).toCategoryStruct A B D V W =
      V.tensorBimod W :=
  rfl

/-- The identity 1-morphism of `A` in `Bimod.monBicategory` is the regular bimodule. -/
theorem monBicategory_id (A : Mon C) :
    @CategoryStruct.id (Mon C) (monBicategory (C := C)).toCategoryStruct A = regular A :=
  rfl

/-- Left whiskering in `Bimod.monBicategory` is `Bimod.whiskerLeft`. -/
theorem monBicategory_whiskerLeft {A B D : Mon C} (V : Bimod A B) {W W' : Bimod B D}
    (f : W ⟶ W') :
    @Bicategory.whiskerLeft (Mon C) (monBicategory (C := C)) A B D V W W' f =
      whiskerLeft V f :=
  rfl

/-- Right whiskering in `Bimod.monBicategory` is `Bimod.whiskerRight`. -/
theorem monBicategory_whiskerRight {A B D : Mon C} {V V' : Bimod A B} (f : V ⟶ V')
    (W : Bimod B D) :
    @Bicategory.whiskerRight (Mon C) (monBicategory (C := C)) A B D V V' f W =
      whiskerRight f W :=
  rfl

/-- The associator of `Bimod.monBicategory` is `Bimod.associatorBimod`. -/
theorem monBicategory_associator_hom {A B D E : Mon C} (V : Bimod A B) (W : Bimod B D)
    (U : Bimod D E) :
    (@Bicategory.associator (Mon C) (monBicategory (C := C)) A B D E V W U).hom =
      (associatorBimod V W U).hom :=
  rfl

/-- The left unitor of `Bimod.monBicategory` is `Bimod.leftUnitorBimod`. -/
theorem monBicategory_leftUnitor_hom {A B : Mon C} (V : Bimod A B) :
    (@Bicategory.leftUnitor (Mon C) (monBicategory (C := C)) A B V).hom =
      (leftUnitorBimod V).hom :=
  rfl

/-- The right unitor of `Bimod.monBicategory` is `Bimod.rightUnitorBimod`. -/
theorem monBicategory_rightUnitor_hom {A B : Mon C} (V : Bimod A B) :
    (@Bicategory.rightUnitor (Mon C) (monBicategory (C := C)) A B V).hom =
      (rightUnitorBimod V).hom :=
  rfl

end MonBicategory

section Monoidal

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] {R : Mon C}

/-- Bimodules over a monoid object `R` form a monoidal category under the tensor product of
bimodules, with unit the regular bimodule: the category of endomorphisms of `R` in Mathlib's
bicategory `Bimod.monBicategory`. -/
noncomputable instance monoidalCategory (R : Mon C) : MonoidalCategory (Bimod R R) :=
  @instMonoidalCategoryHom _ monBicategory R

/-- Whiskering on the left in the monoidal category of bimodules is `Bimod.whiskerLeft`. -/
@[simp]
theorem whiskerLeft_def (P : Bimod R R) {Q Q' : Bimod R R} (g : Q ⟶ Q') :
    P ◁ g = whiskerLeft P g :=
  (rfl)

/-- Whiskering on the right in the monoidal category of bimodules is `Bimod.whiskerRight`. -/
@[simp]
theorem whiskerRight_def {P P' : Bimod R R} (f : P ⟶ P') (Q : Bimod R R) :
    f ▷ Q = whiskerRight f Q :=
  (rfl)

/-- The associator of bimodules on representatives in `P.X ⊗ Q.X ⊗ L.X` is the associator of the
underlying objects. This is `Bimod.tensorπ_associatorBimod_hom_hom`, stated with `⊗` and `α_`. -/
@[reassoc]
theorem tensorπ_associator_hom_hom (P Q L : Bimod R R) :
    tensorπ P Q ▷ L.X ≫ tensorπ (P ⊗ Q) L ≫ (α_ P Q L).hom.hom =
      (α_ P.X Q.X L.X).hom ≫ P.X ◁ tensorπ Q L ≫ tensorπ P (Q ⊗ L) :=
  tensorπ_associatorBimod_hom_hom P Q L

/-- The left unitor of bimodules is induced by the left action. This is
`Bimod.tensorπ_leftUnitorBimod_hom_hom`, stated with `λ_`. -/
@[reassoc (attr := simp)]
theorem tensorπ_leftUnitor_hom_hom (P : Bimod R R) :
    tensorπ (regular R) P ≫ (λ_ P).hom.hom = P.actLeft :=
  tensorπ_leftUnitorBimod_hom_hom P

/-- The right unitor of bimodules is induced by the right action. This is
`Bimod.tensorπ_rightUnitorBimod_hom_hom`, stated with `ρ_`. -/
@[reassoc (attr := simp)]
theorem tensorπ_rightUnitor_hom_hom (P : Bimod R R) :
    tensorπ P (regular R) ≫ (ρ_ P).hom.hom = P.actRight :=
  tensorπ_rightUnitorBimod_hom_hom P

variable [BraidedCategory C] in
/-- If the right actions of two `R`-`R`-bimodules are their left actions precomposed with the
inverse braiding, then so is the right action of their tensor product. -/
theorem tensorBimod_actRight_eq (P Q : Bimod R R)
    (hP : P.actRight = (β_ R.X P.X).inv ≫ P.actLeft)
    (hQ : Q.actRight = (β_ R.X Q.X).inv ≫ Q.actLeft) :
    (P.tensorBimod Q).actRight = (β_ R.X _).inv ≫ (P.tensorBimod Q).actLeft := by
  refine (cancel_epi ((tensorRight R.X).map (coequalizer.π _ _))).1 ?_
  dsimp
  rw [TensorBimod.π_tensor_id_actRight]
  dsimp only [TensorBimod.X]
  rw [braiding_inv_naturality_left_assoc,
    TensorBimod.whiskerLeft_π_actLeft, hQ, braiding_tensor_right_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← hP]
  rw [coequalizer.condition]
  simp

end Monoidal

end Bimod
