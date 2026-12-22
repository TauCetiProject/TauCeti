/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.CategoryTheory.Bicategory.Co

/-!
# Locally preadditive and locally linear bicategories

A bicategory `B` whose hom-categories `a ⟶ b` carry `Preadditive` structures is
*locally preadditive* when whiskering by a `1`-morphism, on either side, is additive in the
`2`-morphism. If the hom-categories are moreover `R`-linear, `B` is *locally `R`-linear* when
whiskering is `R`-linear. Since the horizontal composite of `η : f ⟶ f'` and `θ : g ⟶ g'` is
`η ▷ g ≫ f' ◁ θ`, horizontal composition of `2`-morphisms is then additive, respectively
`R`-bilinear, in each variable. A locally `R`-linear strict bicategory is what is usually called
a strict `R`-linear `2`-category: it is the setting of presentations of linear `2`-categories by
generators and relations, such as the Kac–Moody `2`-categories of Rouquier and Khovanov–Lauda.

These classes are the bicategorical counterparts of Mathlib's `MonoidalPreadditive` and
`MonoidalLinear`, and they are stated as properties of the given hom-category structures in the
same way. The monoidal category of endomorphisms of an object is accordingly monoidal
preadditive, respectively monoidal linear.

The 2-cell dual `TauCeti.Bicategory.Co B` of a bicategory, which reverses the `2`-morphisms, has
the opposite hom-categories; with their opposite preadditive and linear structures it is locally
preadditive, respectively locally linear, whenever `B` is.

## Main definitions

* `CategoryTheory.Bicategory.LocallyPreadditive`: whiskering is additive.
* `CategoryTheory.Bicategory.LocallyLinear`: whiskering is `R`-linear.

## Main results

* `CategoryTheory.Bicategory.precomp_additive`, `CategoryTheory.Bicategory.postcomp_additive`
  and their linear versions: the whiskering functors are additive and linear.
* `CategoryTheory.Bicategory.LocallyLinear.hcomp`: horizontal composition of `2`-morphisms
  as an `R`-bilinear map.
* `CategoryTheory.Bicategory.instMonoidalPreadditiveHom`,
  `CategoryTheory.Bicategory.instMonoidalLinearHom`: the endomorphisms of an object form a
  monoidal linear category.
* `TauCeti.Bicategory.Co.instLocallyPreadditive`, `TauCeti.Bicategory.Co.instLocallyLinear`:
  the 2-cell dual of a locally linear bicategory is locally linear.

## References

* Raphaël Rouquier, *2-Kac–Moody algebras*, arXiv:0812.5023, §2.1: linear `2`-categories.
* Jonathan Brundan, *On the definition of Kac–Moody 2-category*, Math. Ann. **364** (2016),
  §2: the `2`-category `𝒞^opp` obtained by reversing `2`-morphisms.
-/

@[expose] public section

universe w' w v u

namespace CategoryTheory.Bicategory

open Category Limits MonoidalCategory

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A bicategory with preadditive hom-categories is *locally preadditive* if whiskering by a
`1`-morphism, on either side, is additive in the `2`-morphism. -/
class LocallyPreadditive : Prop where
  /-- Left whiskering preserves zero. -/
  whiskerLeft_zero : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c}, f ◁ (0 : g ⟶ h) = 0 := by
    cat_disch
  /-- Right whiskering preserves zero. -/
  zero_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (h : b ⟶ c), (0 : f ⟶ g) ▷ h = 0 := by
    cat_disch
  /-- Left whiskering preserves sums. -/
  whiskerLeft_add : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
    f ◁ (η + θ) = f ◁ η + f ◁ θ := by cat_disch
  /-- Right whiskering preserves sums. -/
  add_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c),
    (η + θ) ▷ h = η ▷ h + θ ▷ h := by cat_disch

attribute [simp] LocallyPreadditive.whiskerLeft_zero LocallyPreadditive.zero_whiskerRight
  LocallyPreadditive.whiskerLeft_add LocallyPreadditive.add_whiskerRight

/-- A locally preadditive bicategory with `R`-linear hom-categories is *locally `R`-linear* if
whiskering by a `1`-morphism, on either side, is `R`-linear in the `2`-morphism. -/
class LocallyLinear (R : Type w') [Semiring R] (B : Type u) [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear R (a ⟶ b)] [LocallyPreadditive B] :
    Prop where
  /-- Left whiskering commutes with scalar multiplication. -/
  whiskerLeft_smul : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (r : R) (η : g ⟶ h),
    f ◁ (r • η) = r • (f ◁ η) := by cat_disch
  /-- Right whiskering commutes with scalar multiplication. -/
  smul_whiskerRight : ∀ {a b c : B} {f g : a ⟶ b} (r : R) (η : f ⟶ g) (h : b ⟶ c),
    (r • η) ▷ h = r • (η ▷ h) := by cat_disch

attribute [simp] LocallyLinear.whiskerLeft_smul LocallyLinear.smul_whiskerRight

variable {B}

section Preadditive

variable [LocallyPreadditive B]

/-- Precomposition with a `1`-morphism is an additive functor of hom-categories. -/
instance precomp_additive {a b : B} (c : B) (f : a ⟶ b) : (precomp c f).Additive where
  map_add := LocallyPreadditive.whiskerLeft_add f _ _

/-- Postcomposition with a `1`-morphism is an additive functor of hom-categories. -/
instance postcomp_additive (a : B) {b c : B} (f : b ⟶ c) : (postcomp a f).Additive where
  map_add := LocallyPreadditive.add_whiskerRight _ _ f

variable {a b c : B}

@[simp]
theorem whiskerLeft_neg (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ◁ (-η) = -(f ◁ η) :=
  (precomp c f).map_neg

@[simp]
theorem neg_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : (-η) ▷ h = -(η ▷ h) :=
  (postcomp a h).map_neg

@[simp]
theorem whiskerLeft_sub (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h) :
    f ◁ (η - θ) = f ◁ η - f ◁ θ :=
  (precomp c f).map_sub

@[simp]
theorem sub_whiskerRight {f g : a ⟶ b} (η θ : f ⟶ g) (h : b ⟶ c) :
    (η - θ) ▷ h = η ▷ h - θ ▷ h :=
  (postcomp a h).map_sub

@[simp]
theorem whiskerLeft_nsmul (f : a ⟶ b) {g h : b ⟶ c} (n : ℕ) (η : g ⟶ h) :
    f ◁ (n • η) = n • (f ◁ η) :=
  (precomp c f).map_nsmul (f := η) (n := n)

@[simp]
theorem nsmul_whiskerRight {f g : a ⟶ b} (n : ℕ) (η : f ⟶ g) (h : b ⟶ c) :
    (n • η) ▷ h = n • (η ▷ h) :=
  (postcomp a h).map_nsmul (f := η) (n := n)

@[simp]
theorem whiskerLeft_zsmul (f : a ⟶ b) {g h : b ⟶ c} (n : ℤ) (η : g ⟶ h) :
    f ◁ (n • η) = n • (f ◁ η) :=
  (precomp c f).map_zsmul (f := η) (r := n)

@[simp]
theorem zsmul_whiskerRight {f g : a ⟶ b} (n : ℤ) (η : f ⟶ g) (h : b ⟶ c) :
    (n • η) ▷ h = n • (η ▷ h) :=
  (postcomp a h).map_zsmul (f := η) (r := n)

theorem whiskerLeft_sum (f : a ⟶ b) {g h : b ⟶ c} {ι : Type*} (s : Finset ι)
    (η : ι → (g ⟶ h)) : f ◁ ∑ i ∈ s, η i = ∑ i ∈ s, f ◁ η i :=
  (precomp c f).map_sum η s

theorem sum_whiskerRight {f g : a ⟶ b} {ι : Type*} (s : Finset ι) (η : ι → (f ⟶ g))
    (h : b ⟶ c) : (∑ i ∈ s, η i) ▷ h = ∑ i ∈ s, η i ▷ h :=
  (postcomp a h).map_sum η s

/-- The endomorphisms of an object of a locally preadditive bicategory form a monoidal
preadditive category. -/
instance instMonoidalPreadditiveHom (a : B) : MonoidalPreadditive (a ⟶ a) where
  whiskerLeft_zero := LocallyPreadditive.whiskerLeft_zero _
  zero_whiskerRight := LocallyPreadditive.zero_whiskerRight _
  whiskerLeft_add := LocallyPreadditive.whiskerLeft_add _
  add_whiskerRight _ _ := LocallyPreadditive.add_whiskerRight _ _ _

end Preadditive

section Linear

variable (R : Type w') [Semiring R] [∀ a b : B, Linear R (a ⟶ b)] [LocallyPreadditive B]
  [LocallyLinear R B]

/-- Precomposition with a `1`-morphism is an `R`-linear functor of hom-categories. -/
instance precomp_linear {a b : B} (c : B) (f : a ⟶ b) : (precomp c f).Linear R where
  map_smul _ r := LocallyLinear.whiskerLeft_smul f r _

/-- Postcomposition with a `1`-morphism is an `R`-linear functor of hom-categories. -/
instance postcomp_linear (a : B) {b c : B} (f : b ⟶ c) : (postcomp a f).Linear R where
  map_smul _ r := LocallyLinear.smul_whiskerRight r _ f

/-- The endomorphisms of an object of a locally `R`-linear bicategory form a monoidal `R`-linear
category. -/
instance instMonoidalLinearHom (a : B) : MonoidalLinear R (a ⟶ a) where
  whiskerLeft_smul _ _ _ _ _ := LocallyLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight _ _ _ _ _ := LocallyLinear.smul_whiskerRight _ _ _

end Linear

section Bilinear

variable (R : Type w') [CommSemiring R] [∀ a b : B, Linear R (a ⟶ b)] [LocallyPreadditive B]
  [LocallyLinear R B] {a b c : B}

/-- Horizontal composition `η ▷ g ≫ f' ◁ θ` of `2`-morphisms of a locally `R`-linear
bicategory, as an `R`-bilinear map. -/
@[simps]
def LocallyLinear.hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} :
    (f ⟶ f') →ₗ[R] (g ⟶ g') →ₗ[R] (f ≫ g ⟶ f' ≫ g') where
  toFun η :=
    { toFun θ := η ▷ g ≫ f' ◁ θ
      map_add' := by simp
      map_smul' := by simp }
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

end Bilinear

end CategoryTheory.Bicategory

namespace TauCeti.Bicategory.Co

open CategoryTheory Bicategory Opposite

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The hom-categories of the 2-cell dual are the opposite preadditive categories. -/
instance instPreadditiveHom (a b : Co B) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (a.unco ⟶ b.unco)ᵒᵖ)

@[simp]
lemma unop_zero₂ {a b : Co B} {f g : a ⟶ b} : (0 : f ⟶ g).unop = 0 :=
  rfl

@[simp]
lemma unop_add₂ {a b : Co B} {f g : a ⟶ b} (η θ : f ⟶ g) : (η + θ).unop = η.unop + θ.unop :=
  rfl

@[simp]
lemma unop_neg₂ {a b : Co B} {f g : a ⟶ b} (η : f ⟶ g) : (-η).unop = -η.unop :=
  rfl

@[simp]
lemma unop_sub₂ {a b : Co B} {f g : a ⟶ b} (η θ : f ⟶ g) : (η - θ).unop = η.unop - θ.unop :=
  rfl

/-- The 2-cell dual of a locally preadditive bicategory is locally preadditive. -/
instance instLocallyPreadditive [LocallyPreadditive B] : LocallyPreadditive (Co B) where
  whiskerLeft_zero := by intros; ext; simp
  zero_whiskerRight := by intros; ext; simp
  whiskerLeft_add := by intros; ext; simp
  add_whiskerRight := by intros; ext; simp

variable {R : Type w'} [Semiring R] [∀ a b : B, Linear R (a ⟶ b)]

/-- The hom-categories of the 2-cell dual are the opposite `R`-linear categories. -/
instance instLinearHom (a b : Co B) : Linear R (a ⟶ b) :=
  inferInstanceAs (Linear R (a.unco ⟶ b.unco)ᵒᵖ)

@[simp]
lemma unop_smul₂ {a b : Co B} {f g : a ⟶ b} (r : R) (η : f ⟶ g) : (r • η).unop = r • η.unop :=
  rfl

/-- The 2-cell dual of a locally `R`-linear bicategory is locally `R`-linear. -/
instance instLocallyLinear [LocallyPreadditive B] [LocallyLinear R B] :
    LocallyLinear R (Co B) where
  whiskerLeft_smul := by intros; ext; simp
  smul_whiskerRight := by intros; ext; simp

end TauCeti.Bicategory.Co
