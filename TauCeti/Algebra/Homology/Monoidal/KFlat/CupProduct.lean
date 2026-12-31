/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Linear
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Shift
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal

/-!
# Cup products for derived tensor products

Let `C` be an abelian monoidal category with a derived tensor product `⊗ᴸ` on its unbounded derived
category, and write `𝟙` for the unit of `C` placed in degree `0`. The cohomology `Hⁿ(M)` of an
object `M` of `DerivedCategory C` is the group of shifted morphisms
`ShiftedHom 𝟙 M n = (𝟙 ⟶ M⟦n⟧)`. For sheaves of `Λ`-modules on a site with final object `X`, the
unit is the constant sheaf `Λ` and this is the hypercohomology `Hⁿ(X, M)`.

For classes `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)` with `i + j = n`, this file defines the cup product
`x ∪ y ∈ Hⁿ(M ⊗ᴸ N)` as the composite
```
𝟙 ≅ 𝟙 ⊗ᴸ 𝟙 ⟶ M⟦i⟧ ⊗ᴸ N⟦j⟧ ≅ (M⟦i⟧ ⊗ᴸ N)⟦j⟧ ≅ (M ⊗ᴸ N)⟦i⟧⟦j⟧ ≅ (M ⊗ᴸ N)⟦n⟧
```
of the inverse unitor, the derived tensor product of `x` and `y`, and the shift isomorphisms
`TauCeti.derivedTensorShift₂Iso` and `TauCeti.derivedTensorShift₁Iso`. As for Mathlib's
`CategoryTheory.ShiftedHom.comp`, these operations on shifted morphisms are in the namespace
`CategoryTheory.ShiftedHom`, so that `x.derivedCup y h` denotes `x ∪ y`.

A class `x ∈ Hⁱ(M)` also gives a morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` for every `N`, tensoring with `x`, and
the cup product `x ∪ y` is the composition of `y : 𝟙 ⟶ N⟦j⟧` with it. The algebraic properties of
the cup product follow from this description: it is bilinear, natural in `M` and `N`, and the unit
class `1 ∈ H⁰(𝟙)` is a unit on both sides.

The cup product is graded commutative: `x ∪ y = (-1)^(i*j) • (y ∪ x)`, under the braiding
`M ⊗ᴸ N ≅ N ⊗ᴸ M`. The sign is that of the interchange of the shifts by `i` and `j`, in
`TauCeti.derivedTensorCommShift₂Int`.

## Main declarations

* `CategoryTheory.ShiftedHom.derivedTensorHom`: the external product
  `ShiftedHom A M i × ShiftedHom B N j → ShiftedHom (A ⊗ᴸ B) (M ⊗ᴸ N) (i + j)`.
  It is bilinear and natural in `A`, `B`, `M` and `N`
  (`CategoryTheory.ShiftedHom.comp_derivedTensorHom`,
  `CategoryTheory.ShiftedHom.derivedTensorHom_comp`), and it is a composition of shifted morphisms
  (`CategoryTheory.ShiftedHom.derivedTensorHom_eq_comp`).
* `CategoryTheory.ShiftedHom.derivedCup`: the cup product.
* `CategoryTheory.ShiftedHom.derivedCupLeft`: the morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` given by tensoring
  with a class of `Hⁱ(M)`.
* `CategoryTheory.ShiftedHom.derivedCup_eq_comp_derivedCupLeft`: the cup product is a composition
  of shifted morphisms.
* `TauCeti.derivedCupLinearMap`: the cup product as a bilinear map.
* `CategoryTheory.ShiftedHom.derivedCup_naturality`: naturality in both coefficients.
* `CategoryTheory.ShiftedHom.mk₀_id_derivedCup`, `CategoryTheory.ShiftedHom.derivedCup_mk₀_id`: the
  unit laws, for the unit class `1 = ShiftedHom.mk₀ 0 rfl (𝟙 𝟙)`.
* `CategoryTheory.ShiftedHom.derivedTensorHom_comp_braiding`: graded commutativity of the external
  product of shifted morphisms.
* `CategoryTheory.ShiftedHom.derivedCup_comm`: graded commutativity of the cup product.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti
open scoped MonoidalCategory

universe w

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w} C]

namespace CategoryTheory.ShiftedHom

section External

variable {A B M N : DerivedCategory C} {i j n : ℤ}

/-- The external product of shifted morphisms: for `x : A ⟶ M⟦i⟧`, `y : B ⟶ N⟦j⟧` and `i + j = n`,
the composite `A ⊗ᴸ B ⟶ M⟦i⟧ ⊗ᴸ N⟦j⟧ ≅ (M⟦i⟧ ⊗ᴸ N)⟦j⟧ ≅ (M ⊗ᴸ N)⟦i⟧⟦j⟧ ≅ (M ⊗ᴸ N)⟦n⟧`. -/
def derivedTensorHom (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    ShiftedHom (((derivedTensor C).obj A).obj B) (((derivedTensor C).obj M).obj N) n :=
  ((derivedTensor C).map x).app B ≫ ((derivedTensor C).obj (M⟦i⟧)).map y ≫
    ((derivedTensorShift₂Iso C j).hom.app (M⟦i⟧)).app N ≫
      (((derivedTensorShift₁Iso C i).hom.app M).app N)⟦j⟧' ≫
        (shiftFunctorAdd' (DerivedCategory C) i j n h).inv.app _

/-- The formula for the external product. -/
lemma derivedTensorHom_eq (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x y h =
      ((derivedTensor C).map x).app B ≫ ((derivedTensor C).obj (M⟦i⟧)).map y ≫
        ((derivedTensorShift₂Iso C j).hom.app (M⟦i⟧)).app N ≫
          (((derivedTensorShift₁Iso C i).hom.app M).app N)⟦j⟧' ≫
            (shiftFunctorAdd' (DerivedCategory C) i j n h).inv.app _ :=
  (rfl)

/-- The external product as a composition: tensor `A` with `y`, then tensor `x` with `N`. No sign
appears. -/
theorem derivedTensorHom_eq_comp (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x y h =
      ShiftedHom.comp
        (((derivedTensor C).obj A).map y ≫ ((derivedTensorShift₂Iso C j).hom.app A).app N :
          ShiftedHom (((derivedTensor C).obj A).obj B) (((derivedTensor C).obj A).obj N) j)
        (((derivedTensor C).map x).app N ≫ ((derivedTensorShift₁Iso C i).hom.app M).app N :
          ShiftedHom (((derivedTensor C).obj A).obj N) (((derivedTensor C).obj M).obj N) i) h := by
  have hx := NatTrans.congr_app ((derivedTensorShift₂Iso C j).hom.naturality x) N
  dsimp at hx
  simp only [derivedTensorHom, ShiftedHom.comp, Functor.map_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc, reassoc_of% hx]

/-- The external product is additive in the first morphism. -/
@[simp]
lemma add_derivedTensorHom (x x' : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom (x + x') y h = derivedTensorHom x y h + derivedTensorHom x' y h := by
  simp only [derivedTensorHom, derivedTensor_map_add_app, Preadditive.add_comp]

/-- The external product is additive in the second morphism. -/
@[simp]
lemma derivedTensorHom_add (x : ShiftedHom A M i) (y y' : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x (y + y') h = derivedTensorHom x y h + derivedTensorHom x y' h := by
  simp only [derivedTensorHom, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The external product with the zero morphism on the left is zero. -/
@[simp]
lemma zero_derivedTensorHom (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom (0 : ShiftedHom A M i) y h = 0 := by
  simp only [derivedTensorHom, derivedTensor_map_zero_app, Limits.zero_comp]

/-- The external product with the zero morphism on the right is zero. -/
@[simp]
lemma derivedTensorHom_zero (x : ShiftedHom A M i) (h : i + j = n) :
    derivedTensorHom x (0 : ShiftedHom B N j) h = 0 := by
  simp only [derivedTensorHom, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]

/-- The external product commutes with negation of the first morphism. -/
@[simp]
lemma neg_derivedTensorHom (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom (-x) y h = -derivedTensorHom x y h := by
  simp only [derivedTensorHom, derivedTensor_map_neg_app, Preadditive.neg_comp]

/-- The external product commutes with negation of the second morphism. -/
@[simp]
lemma derivedTensorHom_neg (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x (-y) h = -derivedTensorHom x y h := by
  simp only [derivedTensorHom, Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]

section Linear

variable {R : Type*} [Ring R] [Linear R C] [MonoidalLinear R C]

/-- The external product is linear in the first morphism. -/
@[simp]
lemma smul_derivedTensorHom (r : R) (x : ShiftedHom A M i) (y : ShiftedHom B N j)
    (h : i + j = n) : derivedTensorHom (r • x) y h = r • derivedTensorHom x y h := by
  simp only [derivedTensorHom, derivedTensor_map_smul_app, Linear.smul_comp]

/-- The external product is linear in the second morphism. -/
@[simp]
lemma derivedTensorHom_smul (r : R) (x : ShiftedHom A M i) (y : ShiftedHom B N j)
    (h : i + j = n) : derivedTensorHom x (r • y) h = r • derivedTensorHom x y h := by
  simp only [derivedTensorHom, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]

end Linear

/-- The external product is natural in the sources of both morphisms. -/
theorem comp_derivedTensorHom {A' B' : DerivedCategory C} (f : A' ⟶ A) (g : B' ⟶ B)
    (x : ShiftedHom A M i) (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom (f ≫ x : ShiftedHom A' M i) (g ≫ y : ShiftedHom B' N j) h =
      (((derivedTensor C).map f).app B' ≫ ((derivedTensor C).obj A).map g) ≫
        derivedTensorHom x y h := by
  simp only [derivedTensorHom, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    NatTrans.naturality_assoc]

/-- The external product is natural in the targets of both morphisms. -/
theorem derivedTensorHom_comp {M' N' : DerivedCategory C} (x : ShiftedHom A M i)
    (y : ShiftedHom B N j) (f : M ⟶ M') (g : N ⟶ N') (h : i + j = n) :
    derivedTensorHom (x ≫ f⟦i⟧' : ShiftedHom A M' i) (y ≫ g⟦j⟧' : ShiftedHom B N' j) h =
      derivedTensorHom x y h ≫
        (((derivedTensor C).map f).app N ≫ ((derivedTensor C).obj M').map g)⟦n⟧' := by
  have hf := congr(($(NatTrans.congr_app
    ((derivedTensorShift₁Iso C i).hom.naturality f) N))⟦j⟧')
  have hg := congr(($(((derivedTensorShift₁Iso C i).hom.app M').naturality g))⟦j⟧')
  have hf' := NatTrans.congr_app ((derivedTensorShift₂Iso C j).hom.naturality (f⟦i⟧')) N
  have hg' := ((derivedTensorShift₂Iso C j).hom.app (M'⟦i⟧)).naturality g
  have hn := (shiftFunctorAdd' (DerivedCategory C) i j n h).inv.naturality
    (((derivedTensor C).map f).app N ≫ ((derivedTensor C).obj M').map g)
  dsimp at hf hg hf' hg' hn
  simp only [Functor.map_comp] at hf hg
  simp only [derivedTensorHom, Functor.map_comp, NatTrans.comp_app, Category.assoc] at hn ⊢
  -- Move `g`, then `f`, to the right, past the two shift isomorphisms and `shiftFunctorAdd'`.
  rw [reassoc_of% hg', reassoc_of% hg, ← NatTrans.naturality_assoc, reassoc_of% hf',
    reassoc_of% hf, hn]

/-- The external product with the identity of `N`, as a class of degree `0`. -/
lemma derivedTensorHom_mk₀_id (x : ShiftedHom A M i) (N : DerivedCategory C) :
    derivedTensorHom x (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 N)) (add_zero i) =
      ((derivedTensor C).map x).app N ≫ ((derivedTensorShift₁Iso C i).hom.app M).app N := by
  have h : (((derivedTensor C).obj A).map (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 N)) ≫
      ((derivedTensorShift₂Iso C 0).hom.app A).app N :
        ShiftedHom (((derivedTensor C).obj A).obj N) (((derivedTensor C).obj A).obj N) (0 : ℤ)) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 _) := by
    simp only [ShiftedHom.mk₀, derivedTensorShift₂Iso_zero_hom_app_app,
      shiftFunctorZero'_eq_shiftFunctorZero, Category.id_comp]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  rw [derivedTensorHom_eq_comp, h, ShiftedHom.mk₀_id_comp]

end External

/-- The unit of `C`, placed in degree `0`. -/
local notation "𝟙ᴰ" => Functor.obj (singleFunctor C 0) (𝟙_ C)

variable {M M' N N' : DerivedCategory C} {i j n : ℤ}

/-- **The cup product.** For classes `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`, that is, morphisms `𝟙 ⟶ M⟦i⟧` and
`𝟙 ⟶ N⟦j⟧`, the class `x ∪ y ∈ Hⁿ(M ⊗ᴸ N)` for `n = i + j` is the composite of the inverse unitor
`𝟙 ≅ 𝟙 ⊗ᴸ 𝟙` and the external product of `x` and `y`. -/
def derivedCup (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    ShiftedHom 𝟙ᴰ (((derivedTensor C).obj M).obj N) n :=
  (derivedTensorLeftUnitor C).inv.app 𝟙ᴰ ≫ derivedTensorHom x y h

/-- The formula for the cup product. -/
lemma derivedCup_eq (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x y h = (derivedTensorLeftUnitor C).inv.app 𝟙ᴰ ≫ derivedTensorHom x y h :=
  (rfl)

/-- Tensoring with a class `x ∈ Hⁱ(M)`: the morphism `N ≅ 𝟙 ⊗ᴸ N ⟶ M⟦i⟧ ⊗ᴸ N ≅ (M ⊗ᴸ N)⟦i⟧`. -/
def derivedCupLeft (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    ShiftedHom N (((derivedTensor C).obj M).obj N) i :=
  (derivedTensorLeftUnitor C).inv.app N ≫ ((derivedTensor C).map x).app N ≫
    ((derivedTensorShift₁Iso C i).hom.app M).app N

/-- The formula for tensoring with a class. -/
lemma derivedCupLeft_eq (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft x N = (derivedTensorLeftUnitor C).inv.app N ≫ ((derivedTensor C).map x).app N ≫
      ((derivedTensorShift₁Iso C i).hom.app M).app N :=
  (rfl)

/-- Tensoring with a class `x ∈ Hⁱ(M)` is the image of `x` under the functor `- ⊗ᴸ N`, up to the
left unitor. -/
lemma derivedCupLeft_eq_comp_map (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft x N = (derivedTensorLeftUnitor C).inv.app N ≫
      ShiftedHom.map x ((derivedTensor C).flip.obj N) := by
  simp only [derivedCupLeft, ShiftedHom.map, commShiftIso_derivedTensor_flip_obj, Iso.app_hom,
    Functor.mapIso_hom, flipFunctor_map_app_app, Functor.flip_obj_map]

/-- Tensoring with a class `x` is the external product of `x` with the identity of `N`, up to the
left unitor. -/
lemma derivedCupLeft_eq_derivedTensorHom (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft x N = (derivedTensorLeftUnitor C).inv.app N ≫
      derivedTensorHom x (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 N)) (add_zero i) := by
  rw [derivedCupLeft, derivedTensorHom_mk₀_id]

/-- **The cup product is a composition.** The class `x ∪ y` is the composition of
`y : 𝟙 ⟶ N⟦j⟧` with the morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` given by tensoring with `x`. No sign appears. -/
theorem derivedCup_eq_comp_derivedCupLeft (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j)
    (h : i + j = n) :
    derivedCup x y h = y.comp (derivedCupLeft x N) h := by
  have h₁ := (derivedTensorLeftUnitor C).inv.naturality y
  have h₂ : (derivedTensorLeftUnitor C).inv.app (N⟦j⟧) ≫
      ((derivedTensorShift₂Iso C j).hom.app 𝟙ᴰ).app N =
        ((derivedTensorLeftUnitor C).inv.app N)⟦j⟧' := by
    rw [← cancel_mono (((derivedTensorLeftUnitor C).hom.app N)⟦j⟧'), Category.assoc,
      derivedTensorShift₂Iso_hom_app_comp_leftUnitor, ← Functor.map_comp,
      Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    simp
  dsimp at h₁
  simp only [derivedCup, derivedTensorHom_eq_comp, ShiftedHom.comp, derivedCupLeft,
    Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₂]

/-- Tensoring with a class is additive in the class. -/
@[simp]
lemma derivedCupLeft_add (x x' : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft (x + x') N = derivedCupLeft x N + derivedCupLeft x' N := by
  simp only [derivedCupLeft, derivedTensor_map_add_app, Preadditive.add_comp, Preadditive.comp_add]

/-- Tensoring with the zero class is zero. -/
@[simp]
lemma derivedCupLeft_zero (N : DerivedCategory C) :
    derivedCupLeft (0 : ShiftedHom 𝟙ᴰ M i) N = 0 := by
  simp only [derivedCupLeft, derivedTensor_map_zero_app, Limits.zero_comp, Limits.comp_zero]

/-- Tensoring with a class commutes with negation of the class. -/
@[simp]
lemma derivedCupLeft_neg (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft (-x) N = -derivedCupLeft x N := by
  simp only [derivedCupLeft, derivedTensor_map_neg_app, Preadditive.neg_comp, Preadditive.comp_neg]

/-- The cup product is additive in the first class. -/
@[simp]
theorem add_derivedCup (x x' : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup (x + x') y h = derivedCup x y h + derivedCup x' y h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, derivedCupLeft_add, ShiftedHom.comp_add]

/-- The cup product is additive in the second class. -/
@[simp]
theorem derivedCup_add (x : ShiftedHom 𝟙ᴰ M i) (y y' : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x (y + y') h = derivedCup x y h + derivedCup x y' h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, ShiftedHom.add_comp]

/-- The cup product with the zero class on the left is zero. -/
@[simp]
theorem zero_derivedCup (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup (0 : ShiftedHom 𝟙ᴰ M i) y h = 0 := by
  simp only [derivedCup_eq_comp_derivedCupLeft, derivedCupLeft_zero, ShiftedHom.comp_zero]

/-- The cup product with the zero class on the right is zero. -/
@[simp]
theorem derivedCup_zero (x : ShiftedHom 𝟙ᴰ M i) (h : i + j = n) :
    derivedCup x (0 : ShiftedHom 𝟙ᴰ N j) h = 0 := by
  simp only [derivedCup_eq_comp_derivedCupLeft, ShiftedHom.zero_comp]

/-- The cup product commutes with negation of the first class. -/
@[simp]
theorem neg_derivedCup (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup (-x) y h = -derivedCup x y h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, derivedCupLeft_neg, ShiftedHom.comp_neg]

/-- The cup product commutes with negation of the second class. -/
@[simp]
theorem derivedCup_neg (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x (-y) h = -derivedCup x y h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, ShiftedHom.neg_comp]

section Linear

/-- Tensoring with a class is linear in the class. -/
@[simp]
lemma derivedCupLeft_smul {R : Type*} [Ring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (x : ShiftedHom 𝟙ᴰ M i) (N : DerivedCategory C) :
    derivedCupLeft (r • x) N = r • derivedCupLeft x N := by
  simp only [derivedCupLeft, derivedTensor_map_smul_app, Linear.smul_comp, Linear.comp_smul]

/-- The cup product is linear in the first class. -/
@[simp]
theorem smul_derivedCup {R : Type*} [Ring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup (r • x) y h = r • derivedCup x y h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, derivedCupLeft_smul, ShiftedHom.comp_smul]

/-- The cup product is linear in the second class. -/
@[simp]
theorem derivedCup_smul {R : Type*} [Ring R] [Linear R C] (r : R)
    (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x (r • y) h = r • derivedCup x y h := by
  simp only [derivedCup_eq_comp_derivedCupLeft, ShiftedHom.smul_comp]

end Linear

/-- The morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` given by tensoring with a class is natural in the coefficients
`M` of the class. -/
lemma derivedCupLeft_comp (x : ShiftedHom 𝟙ᴰ M i) (f : M ⟶ M') (N : DerivedCategory C) :
    derivedCupLeft (x ≫ f⟦i⟧' : ShiftedHom 𝟙ᴰ M' i) N =
      derivedCupLeft x N ≫ (((derivedTensor C).map f).app N)⟦i⟧' := by
  have h := NatTrans.congr_app ((derivedTensorShift₁Iso C i).hom.naturality f) N
  dsimp at h
  simp only [derivedCupLeft, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [h]

/-- The morphism `N ⟶ (M ⊗ᴸ N)⟦i⟧` given by tensoring with a class is natural in `N`. -/
@[reassoc]
lemma comp_derivedCupLeft (x : ShiftedHom 𝟙ᴰ M i) (g : N ⟶ N') :
    g ≫ derivedCupLeft x N' = derivedCupLeft x N ≫ (((derivedTensor C).obj M).map g)⟦i⟧' := by
  have h₁ := (derivedTensorLeftUnitor C).inv.naturality g
  have h₂ := ((derivedTensorShift₁Iso C i).hom.app M).naturality g
  dsimp at h₁ h₂
  simp only [derivedCupLeft, Category.assoc]
  rw [reassoc_of% h₁, NatTrans.naturality_assoc, h₂]

/-- **Naturality of the cup product in the coefficients.** For `f : M ⟶ M'` and `g : N ⟶ N'`,
`f_* x ∪ g_* y = (f ⊗ᴸ g)_* (x ∪ y)`. -/
theorem derivedCup_naturality (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (f : M ⟶ M')
    (g : N ⟶ N') (h : i + j = n) :
    derivedCup (x ≫ f⟦i⟧' : ShiftedHom 𝟙ᴰ M' i) (y ≫ g⟦j⟧' : ShiftedHom 𝟙ᴰ N' j) h =
      derivedCup x y h ≫
        (((derivedTensor C).map f).app N ≫ ((derivedTensor C).obj M').map g)⟦n⟧' := by
  rw [derivedCup, derivedTensorHom_comp, ← Category.assoc, ← derivedCup_eq]

/-- Tensoring with the unit class `1 = ShiftedHom.mk₀ 0 rfl (𝟙 𝟙) ∈ H⁰(𝟙)` is the identity, up to
the left unitor. -/
lemma derivedCupLeft_mk₀_id (N : DerivedCategory C) :
    derivedCupLeft (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 𝟙ᴰ)) N ≫
        ((derivedTensorLeftUnitor C).hom.app N)⟦0⟧' =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 N) := by
  have h := (shiftFunctorZero (DerivedCategory C) ℤ).inv.naturality
    ((derivedTensorLeftUnitor C).hom.app N)
  have h' := NatTrans.congr_app ((derivedTensor C).mapIso
    ((shiftFunctorZero (DerivedCategory C) ℤ).app 𝟙ᴰ)).inv_hom_id N
  dsimp at h h'
  simp only [derivedCupLeft, ShiftedHom.mk₀, derivedTensorShift₁Iso_zero_hom_app_app,
    shiftFunctorZero'_eq_shiftFunctorZero, Category.id_comp, Category.assoc]
  rw [← h, reassoc_of% h', Iso.inv_hom_id_app_assoc]

/-- **The unit class is a left unit.** For `1 ∈ H⁰(𝟙)` and `y ∈ Hʲ(N)`, the isomorphism
`𝟙 ⊗ᴸ N ≅ N` sends `1 ∪ y` to `y`. -/
theorem mk₀_id_derivedCup (y : ShiftedHom 𝟙ᴰ N j) :
    derivedCup (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 𝟙ᴰ)) y (zero_add j) ≫
      ((derivedTensorLeftUnitor C).hom.app N)⟦j⟧' = y := by
  rw [derivedCup_eq_comp_derivedCupLeft, ← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl,
    ShiftedHom.comp_assoc _ _ _ (zero_add j) (zero_add 0) (by simp), ShiftedHom.comp_mk₀,
    derivedCupLeft_mk₀_id, ShiftedHom.comp_mk₀_id]

/-- **The unit class is a right unit.** For `x ∈ Hⁱ(M)` and `1 ∈ H⁰(𝟙)`, the isomorphism
`M ⊗ᴸ 𝟙 ≅ M` sends `x ∪ 1` to `x`. -/
theorem derivedCup_mk₀_id (x : ShiftedHom 𝟙ᴰ M i) :
    derivedCup x (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 𝟙ᴰ)) (add_zero i) ≫
      ((derivedTensorRightUnitor C).hom.app M)⟦i⟧' = x := by
  have h := (derivedTensorRightUnitor C).hom.naturality x
  dsimp at h
  rw [derivedCup_eq_comp_derivedCupLeft, ShiftedHom.mk₀_comp, Category.id_comp]
  simp only [derivedCupLeft, Category.assoc]
  rw [derivedTensorShift₁Iso_hom_app_comp_rightUnitor, h,
    ← derivedTensor_unitors_equal, Iso.inv_hom_id_app_assoc]

end CategoryTheory.ShiftedHom

namespace CategoryTheory.ShiftedHom

/-! ### Graded commutativity -/

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

variable {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  {M N : DerivedCategory D} {i j n : ℤ}

/-- The unit of `D`, placed in degree `0`. -/
local notation "𝟙ᴰ" => Functor.obj (singleFunctor D 0) (𝟙_ D)

/-- **Graded commutativity of the external product.** For `x : A ⟶ M⟦i⟧` and `y : B ⟶ N⟦j⟧`, the
braidings of `A` with `B` and of `M` with `N` exchange the external products of `x` with `y` and of
`y` with `x`, up to the sign `(-1)^(i*j)`. -/
theorem derivedTensorHom_comp_braiding {A B : DerivedCategory D} (x : ShiftedHom A M i)
    (y : ShiftedHom B N j) (h : i + j = n) :
    derivedTensorHom x y h ≫ (((derivedTensorBraiding D).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • (((derivedTensorBraiding D).hom.app A).app B ≫
        derivedTensorHom y x ((add_comm j i).trans h)) := by
  have hcomm := (derivedTensor D).commShift₂_comm .int N M j i
  have hadd := (shiftFunctorAdd' (DerivedCategory D) i j n h).inv.naturality
    (((derivedTensorBraiding D).hom.app M).app N)
  have h₁ := congrArg (shiftFunctor (DerivedCategory D) j).map
    (derivedTensorShift₁Iso_hom_app_app_comp_braiding M N i)
  have h₂ := derivedTensorShift₂Iso_hom_app_app_comp_braiding (M⟦i⟧) N j
  have h₃ := ((derivedTensorBraiding D).hom.app (M⟦i⟧)).naturality y
  have h₄ := NatTrans.congr_app ((derivedTensorBraiding D).hom.naturality x) B
  have h₅ := ((derivedTensor D).map y).naturality x
  simp only [commShiftIso_derivedTensor_obj, commShiftIso_derivedTensor_flip_obj,
    Iso.app_hom, CommShift₂Setup.int_ε, CatCenter.app_neg_one_zpow] at hcomm
  dsimp at hcomm hadd h₁ h₂ h₃ h₄ h₅
  simp only [Functor.map_comp] at h₁
  rw [derivedTensorHom_eq, derivedTensorHom_eq]
  simp only [Category.assoc]
  -- Move the braiding to the left.
  rw [← hadd, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅]
  -- Interchange the shifts by `i` and `j` in the product of `y` and `x`, which gives the sign.
  rw [reassoc_of% hcomm]
  simp only [Linear.units_smul_comp, Linear.comp_units_smul, Category.id_comp, smul_smul]
  rw [mul_comm j i, ← Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_smul]
  rw [shiftFunctorComm_eq _ j i n ((add_comm j i).trans h)]
  simp

/-- **Graded commutativity of the cup product.** For classes `x ∈ Hⁱ(M)` and `y ∈ Hʲ(N)`, the
braiding `M ⊗ᴸ N ≅ N ⊗ᴸ M` sends `x ∪ y` to `(-1)^(i*j) • (y ∪ x)`. -/
theorem derivedCup_comm (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCup x y h ≫ (((derivedTensorBraiding D).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • derivedCup y x ((add_comm j i).trans h) := by
  rw [derivedCup_eq, derivedCup_eq, Category.assoc, derivedTensorHom_comp_braiding,
    derivedTensorBraiding_hom_app_unit_app_unit, Category.id_comp, Linear.comp_units_smul]

end CategoryTheory.ShiftedHom

namespace TauCeti

/-- The unit of `C`, placed in degree `0`. -/
local notation "𝟙ᴰ" => Functor.obj (singleFunctor C 0) (𝟙_ C)

variable {M N : DerivedCategory C} {i j n : ℤ}

variable (R : Type*) [CommRing R] [Linear R C] [MonoidalLinear R C]

variable (M N) in
/-- **The cup product as a bilinear map** `Hⁱ(M) × Hʲ(N) → Hⁿ(M ⊗ᴸ N)`, for `n = i + j`. -/
def derivedCupLinearMap (h : i + j = n) :
    ShiftedHom 𝟙ᴰ M i →ₗ[R] ShiftedHom 𝟙ᴰ N j →ₗ[R]
      ShiftedHom 𝟙ᴰ (((derivedTensor C).obj M).obj N) n :=
  LinearMap.mk₂ R (fun x y ↦ x.derivedCup y h) (fun x x' y ↦ ShiftedHom.add_derivedCup x x' y h)
    (fun r x y ↦ ShiftedHom.smul_derivedCup r x y h)
    (fun x y y' ↦ ShiftedHom.derivedCup_add x y y' h)
    (fun r x y ↦ ShiftedHom.derivedCup_smul r x y h)

@[simp]
lemma derivedCupLinearMap_apply (x : ShiftedHom 𝟙ᴰ M i) (y : ShiftedHom 𝟙ᴰ N j) (h : i + j = n) :
    derivedCupLinearMap M N R h x y = x.derivedCup y h :=
  (rfl)

end TauCeti
