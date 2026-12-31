/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Map.Precomp
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Single
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.CupProduct
import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.Single

/-!
# Cup products on the cohomology of objects of an abelian monoidal category

Let `C` be an abelian monoidal category with a derived tensor product, and let `𝟙` be its unit. For
an object `A` of `C`, the group `Extⁿ(𝟙, A)` is the cohomology `Hⁿ(A)`. For sheaves of `Λ`-modules
on a site with final object `X`, the unit is the constant sheaf `Λ` and this is `Hⁿ(X, A)`.

The cup product `CategoryTheory.ShiftedHom.derivedCup` has values in the cohomology of the derived
tensor product. This file composes it with the morphism `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`
(`TauCeti.derivedTensorSingle`) to define
`Hⁱ(A) × Hʲ(B) → Hⁿ(A ⊗ B)` for `i + j = n`, on Mathlib's groups `Ext`, and proves that it is
bilinear, associative, graded commutative, natural in `A` and `B`, and given in degree `0` by the
tensor product of morphisms. It is compatible with the exact monoidal functors that preserve the
coproducts forming total tensor complexes, for example with those that are left adjoints.

## Main declarations

* `CategoryTheory.ShiftedHom.cup`: the cup product with values in `A ⊗ B`, on shifted morphisms of
  the derived category.
* `CategoryTheory.Abelian.Ext.cup`: the cup product `Extⁱ(𝟙, A) × Extʲ(𝟙, B) → Extⁿ(𝟙, A ⊗ B)`.
* `CategoryTheory.Abelian.Ext.cup_hom`: its description in any derived category of `C`.
* `CategoryTheory.Abelian.Ext.cupLinearMap`: the cup product as a bilinear map.
* `CategoryTheory.Abelian.Ext.cup_naturality`: naturality in both coefficients.
* `CategoryTheory.Abelian.Ext.cup_assoc`: associativity.
* `CategoryTheory.Abelian.Ext.cup_comm`: graded commutativity.
* `CategoryTheory.Abelian.Ext.mk₀_cup`, `CategoryTheory.Abelian.Ext.cup_mk₀`,
  `CategoryTheory.Abelian.Ext.mk₀_cup_mk₀`: cup products with classes of degree `0`.
* `CategoryTheory.Functor.mapExtUnit`: the map `Hⁿ(A) → Hⁿ(F A)` for an exact lax monoidal functor
  `F`.
* `CategoryTheory.Functor.mapExtUnit_cup`: compatibility of cup products with exact monoidal
  functors that preserve the coproducts forming total tensor complexes.

## References

* The Stacks Project, Cohomology on Sites, Section 21.33.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory TauCeti
open scoped MonoidalCategory

universe w w' w₁ w₂

namespace CategoryTheory.ShiftedHom

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasDerivedCategory.{w₁} C]

variable {A A' B B' D : C} {i j k ij jk n : ℤ}

/-- The unit of `C`, placed in degree `0`. -/
local notation "𝟙ᴰ" => Functor.obj (singleFunctor C 0) (𝟙_ C)

/-- The cup product `Hⁱ(A) × Hʲ(B) → Hⁿ(A ⊗ B)` for objects `A` and `B` of `C`, on shifted
morphisms of the derived category: the cup product with values in the derived tensor product,
followed by `A[0] ⊗ᴸ B[0] ⟶ (A ⊗ B)[0]`. -/
def cup (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj (A ⊗ B)) n :=
  x.derivedCup y h ≫ (derivedTensorSingle A B)⟦n⟧'

/-- The formula for the cup product with values in `A ⊗ B`. -/
lemma cup_eq (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    x.cup y h = x.derivedCup y h ≫ (derivedTensorSingle A B)⟦n⟧' :=
  (rfl)

/-- The cup product with values in `A ⊗ B` is additive in the first class. -/
@[simp]
theorem add_cup
    (x x' : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    cup (x + x') y h = x.cup y h + x'.cup y h := by
  simp only [cup_eq, add_derivedCup, Preadditive.add_comp]

/-- The cup product with values in `A ⊗ B` is additive in the second class. -/
@[simp]
theorem cup_add
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y y' : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    x.cup (y + y') h = x.cup y h + x.cup y' h := by
  simp only [cup_eq, derivedCup_add, Preadditive.add_comp]

/-- The cup product with the zero class on the left is zero. -/
@[simp]
theorem zero_cup
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    cup (0 : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i) y h = 0 := by
  simp only [cup_eq, zero_derivedCup, Limits.zero_comp]

/-- The cup product with the zero class on the right is zero. -/
@[simp]
theorem cup_zero
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i) (h : i + j = n) :
    x.cup (0 : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) h = 0 := by
  simp only [cup_eq, derivedCup_zero, Limits.zero_comp]

/-- The cup product with values in `A ⊗ B` commutes with negation of the first class. -/
@[simp]
theorem neg_cup
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    cup (-x) y h = -x.cup y h := by
  simp only [cup_eq, neg_derivedCup, Preadditive.neg_comp]

/-- The cup product with values in `A ⊗ B` commutes with negation of the second class. -/
@[simp]
theorem cup_neg
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    x.cup (-y) h = -x.cup y h := by
  simp only [cup_eq, derivedCup_neg, Preadditive.neg_comp]

/-- The cup product with values in `A ⊗ B` is linear in the first class. -/
@[simp]
theorem smul_cup {R : Type*} [Ring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    cup (r • x) y h = r • x.cup y h := by
  simp only [cup_eq, smul_derivedCup, Linear.smul_comp]

/-- The cup product with values in `A ⊗ B` is linear in the second class. -/
@[simp]
theorem cup_smul {R : Type*} [Ring R] [Linear R C] (r : R)
    (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    x.cup (r • y) h = r • x.cup y h := by
  simp only [cup_eq, derivedCup_smul, Linear.smul_comp]

/-- Naturality of the cup product with values in `A ⊗ B` in both coefficients. -/
theorem cup_naturality (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (f : A ⟶ A') (g : B ⟶ B')
    (h : i + j = n) :
    cup (x ≫ ((singleFunctor C 0).map f)⟦i⟧' : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A') i)
        (y ≫ ((singleFunctor C 0).map g)⟦j⟧' : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B') j) h =
      x.cup y h ≫ ((singleFunctor C 0).map (f ⊗ₘ g))⟦n⟧' := by
  rw [cup_eq, cup_eq, derivedCup_naturality, Category.assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp, Category.assoc, derivedTensorSingle_naturality]

/-- **Associativity.** The associator `(A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)` sends `(x ∪ y) ∪ z` to
`x ∪ (y ∪ z)`. -/
theorem cup_assoc (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j)
    (z : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj D) k)
    (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) :
    (x.cup y hij).cup z h ≫ ((singleFunctor C 0).map (α_ A B D).hom)⟦n⟧' =
      x.cup (y.cup z hjk) (by lia) := by
  have h' : i + jk = n := by lia
  have h₁ := derivedCup_naturality (x.derivedCup y hij) z (derivedTensorSingle A B)
    (𝟙 ((singleFunctor C 0).obj D)) h
  have h₂ := derivedCup_naturality x (y.derivedCup z hjk) (𝟙 ((singleFunctor C 0).obj A))
    (derivedTensorSingle B D) h'
  simp only [Functor.map_id, Category.comp_id, Category.id_comp, NatTrans.id_app] at h₁ h₂
  simp only [cup_eq, h₁, h₂, Category.assoc, ← Functor.map_comp]
  rw [derivedTensorSingle_associator, Functor.map_comp, ← Category.assoc,
    derivedCup_assoc x y z hij hjk h]

/-- **Graded commutativity.** The braiding `A ⊗ B ≅ B ⊗ A` sends `x ∪ y` to
`(-1)^(i*j) • (y ∪ x)`. -/
theorem cup_comm (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) (h : i + j = n) :
    x.cup y h ≫ ((singleFunctor C 0).map (β_ A B).hom)⟦n⟧' =
      (i * j).negOnePow • y.cup x ((add_comm j i).trans h) := by
  rw [cup_eq, cup_eq, Category.assoc, ← Functor.map_comp,
    ← derivedTensorBraiding_hom_comp_derivedTensorSingle, Functor.map_comp, ← Category.assoc,
    derivedCup_comm, Linear.units_smul_comp]

/-- The unit class is a left unit for the cup product with values in `A ⊗ B`. -/
@[simp]
theorem mk₀_id_cup (y : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj B) j) :
    cup (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 𝟙ᴰ)) y (zero_add j) =
      y ≫ ((singleFunctor C 0).map (λ_ B).inv)⟦j⟧' := by
  rw [← cancel_mono (((singleFunctor C 0).map (λ_ B).hom)⟦j⟧'), cup_eq, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
    derivedTensorSingle_leftUnitor, mk₀_id_derivedCup y]
  simp only [Functor.map_id, Category.comp_id]

/-- The unit class is a right unit for the cup product with values in `A ⊗ B`. -/
@[simp]
theorem cup_mk₀_id (x : ShiftedHom 𝟙ᴰ ((singleFunctor C 0).obj A) i) :
    cup x (ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 𝟙ᴰ)) (add_zero i) =
      x ≫ ((singleFunctor C 0).map (ρ_ A).inv)⟦i⟧' := by
  rw [← cancel_mono (((singleFunctor C 0).map (ρ_ A).hom)⟦i⟧'), cup_eq, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
    derivedTensorSingle_rightUnitor, derivedCup_mk₀_id x]
  simp only [Functor.map_id, Category.comp_id]

end CategoryTheory.ShiftedHom

namespace CategoryTheory.Functor

section MapUnit

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [HasExt.{w} C]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A : C} {n : ℕ}

/-- The map `Hⁿ(A) → Hⁿ(F A)` induced by an exact lax monoidal functor `F`, where `Hⁿ(A)` is
`Extⁿ(𝟙, A)`: apply `F` to a class, and precompose with `𝟙 ⟶ F 𝟙`. It is an abbreviation for
`CategoryTheory.Functor.mapExtPrecomp` for the unit comparison `𝟙 ⟶ F 𝟙`, so the lemmas about that
map, such as `CategoryTheory.Functor.mapExtPrecomp_mk₀` in degree `0` and
`CategoryTheory.Functor.mapExtPrecomp_comp`, apply to it. -/
abbrev mapExtUnit [F.LaxMonoidal] : Ext.{w} (𝟙_ C) A n →+ Ext.{w'} (𝟙_ D) (F.obj A) n :=
  F.mapExtPrecomp (LaxMonoidal.ε F) A n

/-- The map `Hⁿ(A) → Hⁿ(F A)` is given in the derived categories by
`CategoryTheory.Functor.mapShiftedHomUnit`. -/
lemma mapExtUnit_hom [F.Monoidal] [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
    (x : Ext.{w} (𝟙_ C) A n) :
    (F.mapExtUnit x : Ext.{w'} (𝟙_ D) (F.obj A) n).hom ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(n : ℤ)⟧' =
      F.mapShiftedHomUnit x.hom := by
  rw [mapExtPrecomp_apply, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, Ext.mapExactFunctor_hom,
    mapShiftedHomUnit_eq, mapDerivedUnitIso_hom]
  simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  simp

/-- For the identity functor, the map `Hⁿ(A) → Hⁿ(F A)` is the identity. -/
@[simp]
lemma mapExtUnit_id (A : C) (n : ℕ) :
    (𝟭 C).mapExtUnit = AddMonoidHom.id (Ext.{w} (𝟙_ C) A n) :=
  mapExtPrecomp_id A n

end MapUnit

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.Ext

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasExt.{w} C]

variable {A A' B B' : C} {i j n : ℕ}

/-- **The cup product on cohomology.** For classes `x ∈ Hⁱ(A) = Extⁱ(𝟙, A)` and
`y ∈ Hʲ(B) = Extʲ(𝟙, B)`, the class `x ∪ y ∈ Hⁿ(A ⊗ B)` for `n = i + j`. It is computed by
`CategoryTheory.ShiftedHom.cup` in any derived category of `C`, by
`CategoryTheory.Abelian.Ext.cup_hom`. -/
def cup (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    Ext.{w} (𝟙_ C) (A ⊗ B) n :=
  letI := HasDerivedCategory.standard C
  homEquiv.symm (x.hom.cup y.hom (by lia))

end CategoryTheory.Abelian.Ext

section Map

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ (X₁ X₂ : GradedObject ℤ D), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} D) ((MonoidalCategory.curriedTensor D).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- On shifted morphisms of the derived categories, an exact monoidal functor that preserves the
coproducts forming total tensor complexes commutes with the cup product with values in `A ⊗ B`. -/
theorem CategoryTheory.Functor.mapShiftedHomUnit_cup [HasDerivedCategory.{w₁} C]
    [HasDerivedCategory.{w₂} D] {A B : C} {i j n : ℤ}
    (x : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) ((singleFunctor C 0).obj A) i)
    (y : ShiftedHom ((singleFunctor C 0).obj (𝟙_ C)) ((singleFunctor C 0).obj B) j)
    (x' : ShiftedHom ((singleFunctor D 0).obj (𝟙_ D)) ((singleFunctor D 0).obj (F.obj A)) i)
    (y' : ShiftedHom ((singleFunctor D 0).obj (𝟙_ D)) ((singleFunctor D 0).obj (F.obj B)) j)
    (hx : x' ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦i⟧' = F.mapShiftedHomUnit x)
    (hy : y' ≫ ((F.mapDerivedCategorySingleFunctor 0).inv.app B)⟦j⟧' = F.mapShiftedHomUnit y)
    (h : i + j = n) :
    x'.cup y' h ≫ ((singleFunctor D 0).map (Functor.LaxMonoidal.μ F A B))⟦n⟧' ≫
        ((F.mapDerivedCategorySingleFunctor 0).inv.app (A ⊗ B))⟦n⟧' =
      F.mapShiftedHomUnit (x.cup y h) := by
  rw [ShiftedHom.cup_eq, ShiftedHom.cup_eq, F.mapShiftedHomUnit_comp,
    ← F.mapShiftedHomUnit_derivedCup, ← hx, ← hy]
  refine Eq.trans ?_ (congrArg (fun u ↦ (u ≫ _) ≫ _) (ShiftedHom.derivedCup_naturality x' y'
    ((F.mapDerivedCategorySingleFunctor 0).inv.app A)
    ((F.mapDerivedCategorySingleFunctor 0).inv.app B) h).symm)
  simp only [Category.assoc, ← Functor.map_comp]
  rw [← F.mapDerivedTensorComparison_derivedTensorSingle]

namespace CategoryTheory.Functor

variable [HasExt.{w} C] [HasExt.{w'} D]

/-- The comparison of cup products under `F`, for arbitrary derived categories of `C` and `D`. -/
private lemma cup_aux (_ : HasDerivedCategory.{w₁} C) (_ : HasDerivedCategory.{w₂} D)
    {A B : C} {i j n : ℕ} (x : Ext.{w} (𝟙_ C) A i)
    (y : Ext.{w} (𝟙_ C) B j) (h : (i : ℤ) + j = n) :
    (Ext.homEquiv.symm ((F.mapExtUnit x : Ext.{w'} (𝟙_ D) (F.obj A) i).hom.cup
        (F.mapExtUnit y : Ext.{w'} (𝟙_ D) (F.obj B) j).hom h)).comp
        (Ext.mk₀ (LaxMonoidal.μ F A B)) (add_zero n) =
      F.mapExtUnit (Ext.homEquiv.symm (x.hom.cup y.hom h)) := by
  ext
  rw [← cancel_mono (((F.mapDerivedCategorySingleFunctor 0).inv.app (A ⊗ B))⟦(n : ℤ)⟧'),
    mapExtUnit_hom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Category.assoc]
  simp only [Ext.hom, Equiv.apply_symm_apply]
  -- `Ext.hom` is unfolded in the goal, and `Ext.homEquiv x` is `x.hom` by definition.
  exact F.mapShiftedHomUnit_cup _ _ _ _ (F.mapExtUnit_hom x) (F.mapExtUnit_hom y) h

/-- **Compatibility of cup products with exact monoidal functors.** Let `F` be an exact monoidal
functor that preserves the coproducts forming total tensor complexes, for example a left adjoint.
For classes `x ∈ Hⁱ(A)` and `y ∈ Hʲ(B)`, the tensorator `F A ⊗ F B ⟶ F (A ⊗ B)` sends
`F^* x ∪ F^* y` to `F^* (x ∪ y)`. -/
theorem mapExtUnit_cup {A B : C} {i j n : ℕ} (x : Ext.{w} (𝟙_ C) A i)
    (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    ((F.mapExtUnit x : Ext.{w'} (𝟙_ D) (F.obj A) i).cup
        (F.mapExtUnit y : Ext.{w'} (𝟙_ D) (F.obj B) j) h).comp
        (Ext.mk₀ (LaxMonoidal.μ F A B)) (add_zero n) =
      F.mapExtUnit (x.cup y h) :=
  letI := HasDerivedCategory.standard C
  letI := HasDerivedCategory.standard D
  F.cup_aux _ _ x y (by lia)

end CategoryTheory.Functor

end Map

namespace CategoryTheory.Abelian.Ext

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₁, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).obj X₁)]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  [HasExt.{w} C]

variable {A A' B B' : C} {i j n : ℕ}

/-- The cup product on `Ext`, computed in any derived category of `C`. -/
@[simp]
theorem cup_hom [HasDerivedCategory.{w₁} C] (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j)
    (h : i + j = n) : (x.cup y h).hom = x.hom.cup y.hom (by lia) := by
  -- The product does not depend on the derived category: compare the standard one, which defines
  -- `Ext.cup`, with the given one through the identity functor.
  have key := Functor.cup_aux.{w, w} (𝟭 C) (HasDerivedCategory.standard C) ‹_› x y
    (n := n) (by lia)
  rw [Functor.mapExtUnit_id, Functor.mapExtUnit_id, Functor.mapExtUnit_id,
    Functor.LaxMonoidal.id_μ] at key
  simp only [AddMonoidHom.id_apply] at key
  refine (congrArg homEquiv (key.symm.trans (comp_mk₀_id _))).trans ?_
  exact Equiv.apply_symm_apply _ _

/-- The cup product on `Ext` does not depend on the universe of the `Ext` groups. -/
theorem chgUniv_cup [HasExt.{w'} C] (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j)
    (h : i + j = n) : chgUniv.{w'} (x.cup y h) = (chgUniv.{w'} x).cup (chgUniv.{w'} y) h := by
  let := HasDerivedCategory.standard C
  ext
  rw [cup_hom, hom, hom, hom, homEquiv_chgUniv, homEquiv_chgUniv, homEquiv_chgUniv]
  -- `Ext.homEquiv x` is `x.hom` by definition.
  exact cup_hom x y h

/-- The cup product is additive in the first class. -/
@[simp]
theorem add_cup (x x' : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    (x + x').cup y h = x.cup y h + x'.cup y h := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, add_hom, ShiftedHom.add_cup]

/-- The cup product is additive in the second class. -/
@[simp]
theorem cup_add (x : Ext.{w} (𝟙_ C) A i) (y y' : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    x.cup (y + y') h = x.cup y h + x.cup y' h := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, add_hom, ShiftedHom.cup_add]

variable (A B) in
/-- The cup product, as a biadditive map. -/
def cupAddMonoidHom (i j n : ℕ) (h : i + j = n) :
    Ext.{w} (𝟙_ C) A i →+ Ext.{w} (𝟙_ C) B j →+ Ext.{w} (𝟙_ C) (A ⊗ B) n :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ x.cup y h) (x.cup_add · · h))
    fun x x' ↦ AddMonoidHom.ext fun y ↦ x.add_cup x' y h

@[simp]
lemma cupAddMonoidHom_apply (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    cupAddMonoidHom A B i j n h x y = x.cup y h :=
  (rfl)

/-- The cup product with the zero class on the left is zero. -/
@[simp]
theorem zero_cup (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    (0 : Ext.{w} (𝟙_ C) A i).cup y h = 0 :=
  DFunLike.congr_fun (map_zero (cupAddMonoidHom A B i j n h)) y

/-- The cup product with the zero class on the right is zero. -/
@[simp]
theorem cup_zero (x : Ext.{w} (𝟙_ C) A i) (h : i + j = n) :
    x.cup (0 : Ext.{w} (𝟙_ C) B j) h = 0 :=
  map_zero (cupAddMonoidHom A B i j n h x)

/-- The cup product commutes with negation of the first class. -/
@[simp]
theorem neg_cup (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    (-x).cup y h = -x.cup y h :=
  DFunLike.congr_fun (map_neg (cupAddMonoidHom A B i j n h) x) y

/-- The cup product commutes with negation of the second class. -/
@[simp]
theorem cup_neg (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    x.cup (-y) h = -x.cup y h :=
  map_neg (cupAddMonoidHom A B i j n h x) y

section Linear

/-- The cup product is linear in the first class. -/
@[simp]
theorem smul_cup {R : Type*} [Ring R] [Linear R C] [MonoidalLinear R C] (r : R)
    (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    (r • x).cup y h = r • x.cup y h := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, smul_hom, ShiftedHom.smul_cup]

/-- The cup product is linear in the second class. -/
@[simp]
theorem cup_smul {R : Type*} [Ring R] [Linear R C] (r : R)
    (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    x.cup (r • y) h = r • x.cup y h := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, smul_hom, ShiftedHom.cup_smul]

variable (A B) in
/-- The cup product, as a bilinear map over a commutative ring `R` over which `C` is linear. -/
def cupLinearMap (R : Type*) [CommRing R] [Linear R C] [MonoidalLinear R C] (i j n : ℕ)
    (h : i + j = n) :
    Ext.{w} (𝟙_ C) A i →ₗ[R] Ext.{w} (𝟙_ C) B j →ₗ[R] Ext.{w} (𝟙_ C) (A ⊗ B) n :=
  LinearMap.mk₂ R (fun x y ↦ x.cup y h) (fun x x' y ↦ x.add_cup x' y h)
    (fun r x y ↦ smul_cup r x y h) (fun x y y' ↦ x.cup_add y y' h) (fun r x y ↦ cup_smul r x y h)

@[simp]
lemma cupLinearMap_apply (R : Type*) [CommRing R] [Linear R C] [MonoidalLinear R C]
    (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    cupLinearMap A B R i j n h x y = x.cup y h :=
  (rfl)

end Linear

/-- **Naturality of the cup product in the coefficients.** For `f : A ⟶ A'` and `g : B ⟶ B'`,
`f_* x ∪ g_* y = (f ⊗ g)_* (x ∪ y)`. -/
theorem cup_naturality (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (f : A ⟶ A')
    (g : B ⟶ B') (h : i + j = n) :
    (x.comp (mk₀ f) (add_zero i)).cup (y.comp (mk₀ g) (add_zero j)) h =
      (x.cup y h).comp (mk₀ (f ⊗ₘ g)) (add_zero n) := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.cup_naturality]

/-- **Associativity of the cup product.** The associator `(A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)` sends
`(x ∪ y) ∪ z` to `x ∪ (y ∪ z)`. -/
theorem cup_assoc {D : C} {k ij jk : ℕ} (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j)
    (z : Ext.{w} (𝟙_ C) D k) (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) :
    ((x.cup y hij).cup z h).comp (mk₀ (α_ A B D).hom) (add_zero n) =
      x.cup (y.cup z hjk) (by lia) := by
  let := HasDerivedCategory.standard C
  ext
  simp only [cup_hom, comp_hom, mk₀_hom, ShiftedHom.comp_mk₀]
  exact ShiftedHom.cup_assoc _ _ _ _ _ _

/-- **Graded commutativity of the cup product.** For `x ∈ Hⁱ(A)` and `y ∈ Hʲ(B)`, the braiding
`A ⊗ B ≅ B ⊗ A` sends `x ∪ y` to `(-1)^(i*j) • (y ∪ x)`. -/
theorem cup_comm (x : Ext.{w} (𝟙_ C) A i) (y : Ext.{w} (𝟙_ C) B j) (h : i + j = n) :
    (x.cup y h).comp (mk₀ (β_ A B).hom) (add_zero n) =
      (i * j : ℤ).negOnePow • y.cup x ((add_comm j i).trans h) := by
  let := HasDerivedCategory.standard C
  ext
  rw [comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, cup_hom, ShiftedHom.cup_comm, ← cup_hom,
    Units.smul_def, Units.smul_def, ← homAddEquiv_apply, ← homAddEquiv_apply, map_zsmul]

/-- The cup product with a class of degree `0` on the left. -/
@[simp]
theorem mk₀_cup (f : 𝟙_ C ⟶ A) (y : Ext.{w} (𝟙_ C) B j) :
    (mk₀ f).cup y (zero_add j) = y.comp (mk₀ ((λ_ B).inv ≫ f ▷ B)) (add_zero j) := by
  have h₁ : (mk₀ (𝟙 (𝟙_ C))).cup y (zero_add j) = y.comp (mk₀ (λ_ B).inv) (add_zero j) := by
    let := HasDerivedCategory.standard C
    ext
    simp only [cup_hom, comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_id]
    exact ShiftedHom.mk₀_id_cup _
  have h₂ := cup_naturality (mk₀ (𝟙 (𝟙_ C))) y f (𝟙 B) (zero_add j)
  rw [mk₀_comp_mk₀, Category.id_comp, comp_mk₀_id, h₁, comp_assoc_of_second_deg_zero,
    mk₀_comp_mk₀, MonoidalCategory.tensorHom_id] at h₂
  exact h₂

/-- The cup product with a class of degree `0` on the right. -/
@[simp]
theorem cup_mk₀ (x : Ext.{w} (𝟙_ C) A i) (g : 𝟙_ C ⟶ B) :
    x.cup (mk₀ g) (add_zero i) = x.comp (mk₀ ((ρ_ A).inv ≫ A ◁ g)) (add_zero i) := by
  have h₁ : x.cup (mk₀ (𝟙 (𝟙_ C))) (add_zero i) = x.comp (mk₀ (ρ_ A).inv) (add_zero i) := by
    let := HasDerivedCategory.standard C
    ext
    simp only [cup_hom, comp_hom, mk₀_hom, ShiftedHom.comp_mk₀, Functor.map_id]
    exact ShiftedHom.cup_mk₀_id _
  have h₂ := cup_naturality x (mk₀ (𝟙 (𝟙_ C))) (𝟙 A) g (add_zero i)
  rw [mk₀_comp_mk₀, Category.id_comp, comp_mk₀_id, h₁, comp_assoc_of_second_deg_zero,
    mk₀_comp_mk₀, MonoidalCategory.id_tensorHom] at h₂
  exact h₂

/-- **The cup product in degree `0`** is the tensor product of morphisms: for `f : 𝟙 ⟶ A` and
`g : 𝟙 ⟶ B`, `f ∪ g` is `𝟙 ≅ 𝟙 ⊗ 𝟙 ⟶ A ⊗ B`. -/
@[simp high]
theorem mk₀_cup_mk₀ (f : 𝟙_ C ⟶ A) (g : 𝟙_ C ⟶ B) :
    (mk₀ f).cup (mk₀ g) (zero_add 0) = (mk₀ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) : Ext.{w} _ _ 0) := by
  rw [mk₀_cup, mk₀_comp_mk₀, MonoidalCategory.tensorHom_def',
    ← MonoidalCategory.leftUnitor_inv_naturality_assoc]

end CategoryTheory.Abelian.Ext
