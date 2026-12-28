/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Data.Int.GCD
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.CategoryTheory.Monoidal.Limits

/-!
# Negatives, differences and integer multiples in a monoidal preadditive category

In a monoidal preadditive category the whiskerings are additive, so they commute with negatives,
differences and natural and integer multiples of morphisms (Mathlib's `Functor.map_neg`,
`Functor.map_sub`, `Functor.map_nsmul` and `Functor.map_zsmul` for `tensorLeft` and
`tensorRight`); hence so does the tensor product of morphisms in each variable.  Mathlib's
`CategoryTheory.MonoidalPreadditive` records the additivity (and `CategoryTheory.MonoidalLinear`
the compatibility with scalars of a chosen ring), but not these consequences for the `ℤ`-module
structure every preadditive category carries.  The integer multiples are the signs of the
simplicial boundary and of the Koszul rule, which have to be moved through tensor products of
morphisms.

Consequently, if a natural number `e` kills an object `X`, in the sense that `e • 𝟙 X = 0`, then it
kills `X ⊗ Y` and `Y ⊗ X` (`CategoryTheory.nsmul_id_tensor_eq_zero_of_left` and
`CategoryTheory.nsmul_id_tensor_eq_zero_of_right`). Coprime annihilators thus force the tensor
product to vanish (`CategoryTheory.isZero_tensor_of_coprime`). Tensoring with a multiple
of the unit identity detects maps killed by that multiple
(`CategoryTheory.nsmul_id_unit_tensorHom_eq_zero_iff`).

In particular every monoidal preadditive category is `MonoidalLinear ℤ` for any `ℤ`-linear
structure on it (`CategoryTheory.MonoidalPreadditive.monoidalLinearInt`), since that structure is
unique (`CategoryTheory.Linear.subsingletonInt`) and so is the structure
`CategoryTheory.Linear.preadditiveIntLinear` of a preadditive category.  For a category of modules
such as `ModuleCat ℤ` the latter is the one found by instance search, to which Mathlib's
`MonoidalLinear` instance for its structure as a category of modules does not apply; files working
with integral coefficients install `monoidalLinearInt` as a local instance.  It is not a global
instance, as the simp lemmas of `MonoidalLinear` would then subsume the integer-multiple simp
lemmas above.

Since whiskering is additive, it preserves finite biproducts, so morphisms out of `(⨁ f) ⊗ U` or
`U ⊗ ⨁ f` are determined by their restrictions to the whiskered summands
(`CategoryTheory.Limits.biproduct.hom_ext_whiskerRight` and
`CategoryTheory.Limits.biproduct.hom_ext_whiskerLeft`). Dually, morphisms into `V ⊗ ⨁ f'` are
determined by their whiskered projections, so a morphism `(⨁ f) ⊗ U ⟶ V ⊗ ⨁ f'` is determined by
its components between whiskered summands
(`CategoryTheory.Limits.biproduct.hom_ext_whiskerRight_whiskerLeft`). Such a morphism is the matrix
of its components (`CategoryTheory.Limits.biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π`), and
the components of a composite of two of them, whiskered and composed through `⨁ f'`, are the sums
of the products of their components
(`CategoryTheory.Limits.biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π`).
-/

public section

namespace CategoryTheory

open MonoidalCategory

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Right whiskering commutes with negation. -/
@[simp]
lemma neg_whiskerRight {Y Z : C} (g : Y ⟶ Z) (U : C) : (-g) ▷ U = -(g ▷ U) :=
  (tensorRight U).map_neg

/-- Left whiskering commutes with negation. -/
@[simp]
lemma whiskerLeft_neg (U : C) {Y Z : C} (g : Y ⟶ Z) : U ◁ (-g) = -(U ◁ g) :=
  (tensorLeft U).map_neg

/-- Right whiskering commutes with subtraction. -/
@[simp]
lemma sub_whiskerRight {Y Z : C} (g h : Y ⟶ Z) (U : C) : (g - h) ▷ U = g ▷ U - h ▷ U :=
  (tensorRight U).map_sub

/-- Left whiskering commutes with subtraction. -/
@[simp]
lemma whiskerLeft_sub (U : C) {Y Z : C} (g h : Y ⟶ Z) : U ◁ (g - h) = U ◁ g - U ◁ h :=
  (tensorLeft U).map_sub

/-- Right whiskering commutes with natural number scalar multiplication. -/
@[simp]
lemma nsmul_whiskerRight (n : ℕ) {Y Z : C} (g : Y ⟶ Z) (U : C) : (n • g) ▷ U = n • (g ▷ U) :=
  (tensorRight U).map_nsmul

/-- Left whiskering commutes with natural number scalar multiplication. -/
@[simp]
lemma whiskerLeft_nsmul (n : ℕ) (U : C) {Y Z : C} (g : Y ⟶ Z) : U ◁ (n • g) = n • (U ◁ g) :=
  (tensorLeft U).map_nsmul

/-- If a natural number `e` kills `X`, in the sense that `e • 𝟙 X = 0`, then it kills `X ⊗ Y`. -/
lemma nsmul_id_tensor_eq_zero_of_left {X : C} {e : ℕ} (hX : e • 𝟙 X = 0) (Y : C) :
    e • 𝟙 (X ⊗ Y) = 0 := by
  rw [← id_whiskerRight, ← nsmul_whiskerRight, hX, MonoidalPreadditive.zero_whiskerRight]

/-- If a natural number `e` kills `Y`, in the sense that `e • 𝟙 Y = 0`, then it kills `X ⊗ Y`. -/
lemma nsmul_id_tensor_eq_zero_of_right {Y : C} {e : ℕ} (hY : e • 𝟙 Y = 0) (X : C) :
    e • 𝟙 (X ⊗ Y) = 0 := by
  rw [← whiskerLeft_id, ← whiskerLeft_nsmul, hY, MonoidalPreadditive.whiskerLeft_zero]

/-- Objects killed by coprime natural numbers tensor to zero. In particular this applies to
objects killed by distinct primes. -/
theorem isZero_tensor_of_coprime {X Y : C} {m n : ℕ} (h : m.Coprime n)
    (hx : m • 𝟙 X = 0) (hy : n • 𝟙 Y = 0) : Limits.IsZero (X ⊗ Y) :=
  (Limits.IsZero.iff_id_eq_zero _).mpr ((nsmul_eq_zero_iff_of_coprime h).mp
    ⟨nsmul_id_tensor_eq_zero_of_left hx Y, nsmul_id_tensor_eq_zero_of_right hy X⟩)

/-- Tensoring with a multiple of the unit identity detects exactly the maps killed
by that multiple. -/
@[simp]
theorem nsmul_id_unit_tensorHom_eq_zero_iff {X Y : C} (n : ℕ) (f : X ⟶ Y) :
    (n • 𝟙 (𝟙_ C)) ⊗ₘ f = 0 ↔ n • f = 0 := by
  rw [tensorHom_def, nsmul_whiskerRight, id_whiskerRight, Preadditive.nsmul_comp,
    Category.id_comp, ← whiskerLeft_nsmul, id_whiskerLeft,
    Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

/-- Right whiskering commutes with integer scalar multiplication. -/
@[simp]
lemma zsmul_whiskerRight (n : ℤ) {Y Z : C} (g : Y ⟶ Z) (U : C) : (n • g) ▷ U = n • (g ▷ U) :=
  (tensorRight U).map_zsmul

/-- Left whiskering commutes with integer scalar multiplication. -/
@[simp]
lemma whiskerLeft_zsmul (n : ℤ) (U : C) {Y Z : C} (g : Y ⟶ Z) : U ◁ (n • g) = n • (U ◁ g) :=
  (tensorLeft U).map_zsmul

/-- Tensoring morphisms commutes with integer scalar multiplication in the first variable. -/
@[simp]
lemma zsmul_tensorHom {W X Y Z : C} (m : ℤ) (f : W ⟶ X) (g : Y ⟶ Z) :
    (m • f) ⊗ₘ g = m • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, ← Preadditive.zsmul_comp]
  exact congrArg (· ≫ X ◁ g) ((tensorRight Y).map_zsmul (f := f) (r := m))

/-- Tensoring morphisms commutes with integer scalar multiplication in the second variable. -/
@[simp]
lemma tensorHom_zsmul {W X Y Z : C} (m : ℤ) (f : W ⟶ X) (g : Y ⟶ Z) :
    f ⊗ₘ (m • g) = m • (f ⊗ₘ g) := by
  rw [tensorHom_def', tensorHom_def', ← Preadditive.zsmul_comp]
  exact congrArg (· ≫ f ▷ Z) ((tensorLeft W).map_zsmul (f := g) (r := m))

/-- A monoidal preadditive category is monoidal linear over `ℤ` for any `ℤ`-linear structure on
it, such as the structure `Linear.preadditiveIntLinear` every preadditive category carries: that
structure is unique (`Linear.subsingletonInt`), and whiskering commutes with integer multiples.
Install it with `attribute [local instance]` where needed. -/
lemma MonoidalPreadditive.monoidalLinearInt [Linear ℤ C] : MonoidalLinear ℤ C := by
  obtain rfl := Subsingleton.elim ‹Linear ℤ C› Linear.preadditiveIntLinear
  exact { whiskerLeft_smul X _ _ r f := whiskerLeft_zsmul r X f
          smul_whiskerRight r _ _ f X := zsmul_whiskerRight r f X }

namespace Limits

variable {J : Type*} [Finite J] {f : J → C} [HasBiproduct f]

/-- Morphisms out of `(⨁ f) ⊗ U` agree if they agree after each whiskered inclusion
`biproduct.ι f j ▷ U`: `IsColimit.hom_ext_whiskerRight` for the biproduct cocone, which tensoring
on the right preserves since it is additive. -/
theorem biproduct.hom_ext_whiskerRight {U Z : C} {g h : (⨁ f) ⊗ U ⟶ Z}
    (w : ∀ j, biproduct.ι f j ▷ U ≫ g = biproduct.ι f j ▷ U ≫ h) : g = h :=
  (biproduct.isColimit f).hom_ext_whiskerRight fun j ↦ w j.as

/-- Morphisms out of `U ⊗ ⨁ f` agree if they agree after each whiskered inclusion
`U ◁ biproduct.ι f j`: `IsColimit.hom_ext_whiskerLeft` for the biproduct cocone, which tensoring
on the left preserves since it is additive. -/
theorem biproduct.hom_ext_whiskerLeft {U Z : C} {g h : U ⊗ (⨁ f) ⟶ Z}
    (w : ∀ j, U ◁ biproduct.ι f j ≫ g = U ◁ biproduct.ι f j ≫ h) : g = h :=
  (biproduct.isColimit f).hom_ext_whiskerLeft fun j ↦ w j.as

/-- Morphisms `(⨁ f) ⊗ U ⟶ V ⊗ ⨁ f'` agree if their components
`biproduct.ι f j ▷ U ≫ _ ≫ V ◁ biproduct.π f' k` between the whiskered summands agree:
`biproduct.hom_ext_whiskerRight` on the source, and `IsLimit.hom_ext_whiskerLeft` for the
biproduct cone on the target, which tensoring on the left preserves since it is additive. -/
theorem biproduct.hom_ext_whiskerRight_whiskerLeft {K : Type*} [Finite K] {f' : K → C}
    [HasBiproduct f'] {U V : C} {g h : (⨁ f) ⊗ U ⟶ V ⊗ ⨁ f'}
    (w : ∀ j k, biproduct.ι f j ▷ U ≫ g ≫ V ◁ biproduct.π f' k =
      biproduct.ι f j ▷ U ≫ h ≫ V ◁ biproduct.π f' k) : g = h :=
  biproduct.hom_ext_whiskerRight fun j ↦
    (biproduct.isLimit f').hom_ext_whiskerLeft fun k ↦ by simpa using w j k.as

/-- Morphisms `U ⊗ ⨁ f ⟶ (⨁ f') ⊗ V` agree if their components
`U ◁ biproduct.ι f j ≫ _ ≫ biproduct.π f' k ▷ V` between the whiskered summands agree: the mirror
image of `biproduct.hom_ext_whiskerRight_whiskerLeft`. -/
theorem biproduct.hom_ext_whiskerLeft_whiskerRight {K : Type*} [Finite K] {f' : K → C}
    [HasBiproduct f'] {U V : C} {g h : U ⊗ (⨁ f) ⟶ (⨁ f') ⊗ V}
    (w : ∀ j k, U ◁ biproduct.ι f j ≫ g ≫ biproduct.π f' k ▷ V =
      U ◁ biproduct.ι f j ≫ h ≫ biproduct.π f' k ▷ V) : g = h :=
  biproduct.hom_ext_whiskerLeft fun j ↦
    (biproduct.isLimit f').hom_ext_whiskerRight fun k ↦ by simpa using w j k.as

section Matrix

variable {K L : Type*} [Fintype K] {f' : K → C} {f'' : L → C} [HasBiproduct f']
  [HasBiproduct f'']

omit [Finite J] in
/-- The components of the morphism `(⨁ f) ⊗ U ⟶ V ⊗ ⨁ f'` assembled from morphisms
`c j k : f j ⊗ U ⟶ V ⊗ f' k` are the `c j k`. -/
theorem biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π [Fintype J] {U V : C}
    (c : ∀ j k, f j ⊗ U ⟶ V ⊗ f' k) (j : J) (k : K) :
    biproduct.ι f j ▷ U ≫
        (∑ j', ∑ k', biproduct.π f j' ▷ U ≫ c j' k' ≫ V ◁ biproduct.ι f' k') ≫
          V ◁ biproduct.π f' k = c j k := by
  classical
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, ← whiskerLeft_comp,
    ← comp_whiskerRight_assoc, biproduct.ι_π]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · simp
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

omit [Finite J] in
/-- The components of the composite of `g ▷ Z` and `Y ◁ h`, for `g : (⨁ f) ⊗ Y ⟶ Y ⊗ ⨁ f'` and
`h : (⨁ f') ⊗ Z ⟶ Z ⊗ ⨁ f''`, are the sums over `k` of the composites of the components of `g`
into `f' k` and of `h` out of `f' k`: insert the decomposition `biproduct.total` of the identity
of `⨁ f'` between them. -/
@[reassoc]
theorem biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π {Y Z : C}
    (g : (⨁ f) ⊗ Y ⟶ Y ⊗ ⨁ f') (h : (⨁ f') ⊗ Z ⟶ Z ⊗ ⨁ f'') (j : J) (l : L) :
    biproduct.ι f j ▷ (Y ⊗ Z) ≫ (α_ _ _ _).inv ≫ g ▷ Z ≫ (α_ _ _ _).hom ≫ Y ◁ h ≫
        (α_ _ _ _).inv ≫ (Y ⊗ Z) ◁ biproduct.π f'' l =
      ∑ k, (α_ _ _ _).inv ≫ (biproduct.ι f j ▷ Y ≫ g ≫ Y ◁ biproduct.π f' k) ▷ Z ≫
        (α_ _ _ _).hom ≫ Y ◁ (biproduct.ι f' k ▷ Z ≫ h ≫ Z ◁ biproduct.π f'' l) ≫
          (α_ _ _ _).inv := by
  calc
    _ = (α_ _ _ _).inv ≫ (biproduct.ι f j ▷ Y ≫ g ≫
          Y ◁ ∑ k, biproduct.π f' k ≫ biproduct.ι f' k) ▷ Z ≫
            (α_ _ _ _).hom ≫ Y ◁ (h ≫ Z ◁ biproduct.π f'' l) ≫ (α_ _ _ _).inv := by
      simp only [biproduct.total, whiskerLeft_id, Category.comp_id, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc, associator_inv_naturality_left_assoc,
        associator_inv_naturality_right]
    _ = _ := by
      simp only [whiskerLeft_sum, Preadditive.comp_sum, sum_whiskerRight, Preadditive.sum_comp,
        comp_whiskerRight, whiskerLeft_comp, Category.assoc, associator_naturality_middle_assoc]

omit [Finite J] in
/-- The components of the morphism `U ⊗ ⨁ f ⟶ (⨁ f') ⊗ V` assembled from morphisms
`c j k : U ⊗ f j ⟶ f' k ⊗ V` are the `c j k`: the mirror image of
`biproduct.ι_whiskerRight_sum_sum_whiskerLeft_π`. -/
theorem biproduct.whiskerLeft_ι_sum_sum_whiskerRight_π [Fintype J] {U V : C}
    (c : ∀ j k, U ⊗ f j ⟶ f' k ⊗ V) (j : J) (k : K) :
    U ◁ biproduct.ι f j ≫
        (∑ j', ∑ k', U ◁ biproduct.π f j' ≫ c j' k' ≫ biproduct.ι f' k' ▷ V) ≫
          biproduct.π f' k ▷ V = c j k := by
  classical
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, ← whiskerLeft_comp_assoc,
    ← comp_whiskerRight, biproduct.ι_π]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · simp
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

omit [Finite J] in
/-- The components of the composite of `Y ◁ h` and `g ▷ Z`, for `h : Z ⊗ ⨁ f'' ⟶ (⨁ f') ⊗ Z` and
`g : Y ⊗ ⨁ f' ⟶ (⨁ f) ⊗ Y`, are the sums over `k` of the composites of the components of `h`
into `f' k` and of `g` out of `f' k`: the mirror image of
`biproduct.ι_whiskerRight_whiskerRight_whiskerLeft_whiskerLeft_π`. -/
@[reassoc]
theorem biproduct.whiskerLeft_whiskerLeft_ι_whiskerRight_whiskerRight_π {Y Z : C}
    (h : Z ⊗ (⨁ f'') ⟶ (⨁ f') ⊗ Z) (g : Y ⊗ (⨁ f') ⟶ (⨁ f) ⊗ Y) (l : L) (j : J) :
    (Y ⊗ Z) ◁ biproduct.ι f'' l ≫ (α_ _ _ _).hom ≫ Y ◁ h ≫ (α_ _ _ _).inv ≫ g ▷ Z ≫
        (α_ _ _ _).hom ≫ biproduct.π f j ▷ (Y ⊗ Z) =
      ∑ k, (α_ _ _ _).hom ≫ Y ◁ (Z ◁ biproduct.ι f'' l ≫ h ≫ biproduct.π f' k ▷ Z) ≫
        (α_ _ _ _).inv ≫ (Y ◁ biproduct.ι f' k ≫ g ≫ biproduct.π f j ▷ Y) ▷ Z ≫
          (α_ _ _ _).hom := by
  calc
    _ = (α_ _ _ _).hom ≫ Y ◁ (Z ◁ biproduct.ι f'' l ≫ h ≫
          (∑ k, biproduct.π f' k ≫ biproduct.ι f' k) ▷ Z) ≫
            (α_ _ _ _).inv ≫ (g ≫ biproduct.π f j ▷ Y) ▷ Z ≫ (α_ _ _ _).hom := by
      simp only [biproduct.total, id_whiskerRight, Category.comp_id, comp_whiskerRight,
        whiskerLeft_comp, Category.assoc, associator_naturality_right_assoc,
        associator_naturality_left]
    _ = _ := by
      simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.sum_comp,
        comp_whiskerRight, whiskerLeft_comp, Category.assoc,
        associator_inv_naturality_middle_assoc]

end Matrix

end Limits

end CategoryTheory
