/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Associator.CupProduct

/-!
# Cup products on morphisms out of an object isomorphic to the unit

Let `C` be an abelian monoidal category with a derived tensor product on its derived category. The
cup product `CategoryTheory.ShiftedHom.derivedCup` is defined on the groups `Hom(𝟙, M⟦i⟧)` of
shifted morphisms out of the unit `𝟙` of `C`. In practice the unit has a preferred model `V`, with
an isomorphism `u : 𝟙 ≅ V`: for sheaves of `Λ`-modules on a site it is the constant sheaf `Λ`, and
the hypercohomology `Hⁱ(M)` is the group `Hom(Λ, M⟦i⟧)`. This file transports the cup product along
`u` and records its properties: it is bilinear, natural, graded commutative, associative and unital.

## Main declarations

* `TauCeti.derivedCupOfUnitIso`: the cup product `Hom(V, M⟦i⟧) × Hom(V, N⟦j⟧) → Hom(V, (M ⊗ᴸ N)⟦n⟧)`
  for `n = i + j`, as a bilinear map.
* `TauCeti.singleFunctor_map_hom_comp_derivedCupOfUnitIso`: restricted along `u`, it is the cup
  product `CategoryTheory.ShiftedHom.derivedCup`.
* `TauCeti.derivedCupOfUnitIso_naturality`, `TauCeti.derivedCupOfUnitIso_comm`,
  `TauCeti.derivedCupOfUnitIso_assoc`: naturality, graded commutativity and associativity.
* `TauCeti.derivedCupOfUnitIso_unit_left`, `TauCeti.derivedCupOfUnitIso_unit_right`: the unit laws.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open scoped MonoidalCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w

namespace TauCeti

/-- Restricted along `u : 𝟙 ≅ V`, the unit class given by `u⁻¹` is the identity of `𝟙`. -/
private lemma singleFunctor_map_hom_comp_mk₀_map_inv {C : Type*} [Category* C] [Abelian C]
    [MonoidalCategory C] [HasDerivedCategory.{w} C] {V : C} (u : 𝟙_ C ≅ V) :
    (singleFunctor C 0).map u.hom ≫ ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map u.inv) =
      ShiftedHom.mk₀ (0 : ℤ) rfl (𝟙 ((singleFunctor C 0).obj (𝟙_ C))) := by
  rw [ShiftedHom.mk₀, ← Functor.map_comp_assoc]
  simp [ShiftedHom.mk₀]

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory.{w} C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  (R : Type*) [CommRing R] [Linear R C] [MonoidalLinear R C] {V : C} (u : 𝟙_ C ≅ V)

variable (M N : DerivedCategory C) {i j n : ℤ}

/-- **The cup product on morphisms out of an object isomorphic to the unit.** For `u : 𝟙 ≅ V` and
classes `x : V ⟶ M⟦i⟧` and `y : V ⟶ N⟦j⟧`, the class `x ∪ y : V ⟶ (M ⊗ᴸ N)⟦n⟧`, for `n = i + j`, as
a bilinear map: the cup product `CategoryTheory.ShiftedHom.derivedCup`, transported along `u`. -/
def derivedCupOfUnitIso (h : i + j = n) :
    ShiftedHom ((singleFunctor C 0).obj V) M i →ₗ[R]
      ShiftedHom ((singleFunctor C 0).obj V) N j →ₗ[R]
        ShiftedHom ((singleFunctor C 0).obj V) (((derivedTensor C).obj M).obj N) n :=
  ((derivedCupLinearMap M N R h).compl₁₂
      (Linear.leftComp R (M⟦i⟧) ((singleFunctor C 0).map u.hom))
      (Linear.leftComp R (N⟦j⟧) ((singleFunctor C 0).map u.hom))).compr₂
    (Linear.leftComp R ((((derivedTensor C).obj M).obj N)⟦n⟧) ((singleFunctor C 0).map u.inv))

variable {M N}

/-- The formula for the cup product transported along `u`. -/
lemma derivedCupOfUnitIso_apply (h : i + j = n)
    (x : ShiftedHom ((singleFunctor C 0).obj V) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj V) N j) :
    derivedCupOfUnitIso R u M N h x y = (singleFunctor C 0).map u.inv ≫
      ShiftedHom.derivedCup (i := i) (j := j) ((singleFunctor C 0).map u.hom ≫ x)
        ((singleFunctor C 0).map u.hom ≫ y) h := by
  simp [derivedCupOfUnitIso]

/-- Restricted along `u : 𝟙 ≅ V`, the cup product `derivedCupOfUnitIso` is the cup product
`CategoryTheory.ShiftedHom.derivedCup` of the restrictions. This characterises it. -/
@[reassoc]
lemma singleFunctor_map_hom_comp_derivedCupOfUnitIso (h : i + j = n)
    (x : ShiftedHom ((singleFunctor C 0).obj V) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj V) N j) :
    (singleFunctor C 0).map u.hom ≫ derivedCupOfUnitIso R u M N h x y =
      ShiftedHom.derivedCup (i := i) (j := j) ((singleFunctor C 0).map u.hom ≫ x)
        ((singleFunctor C 0).map u.hom ≫ y) h := by
  rw [derivedCupOfUnitIso_apply, ← Functor.map_comp_assoc]
  simp

/-- For `V` the unit itself, `derivedCupOfUnitIso` is the cup product
`CategoryTheory.ShiftedHom.derivedCup`. -/
@[simp]
lemma derivedCupOfUnitIso_refl (h : i + j = n) :
    derivedCupOfUnitIso R (Iso.refl (𝟙_ C)) M N h = derivedCupLinearMap M N R h := by
  ext x y
  simp [derivedCupOfUnitIso_apply]

/-- **Naturality in the coefficients.** For `f : M ⟶ M'` and `g : N ⟶ N'`,
`f_* x ∪ g_* y = (f ⊗ᴸ g)_* (x ∪ y)`. -/
theorem derivedCupOfUnitIso_naturality {M' N' : DerivedCategory C} (h : i + j = n)
    (x : ShiftedHom ((singleFunctor C 0).obj V) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj V) N j) (f : M ⟶ M') (g : N ⟶ N') :
    derivedCupOfUnitIso R u M' N' h (x ≫ f⟦i⟧') (y ≫ g⟦j⟧') =
      derivedCupOfUnitIso R u M N h x y ≫
        (((derivedTensor C).map f).app N ≫ ((derivedTensor C).obj M').map g)⟦n⟧' := by
  rw [derivedCupOfUnitIso_apply, derivedCupOfUnitIso_apply, Category.assoc,
    ← ShiftedHom.derivedCup_naturality, Category.assoc, Category.assoc]

/-- **Graded commutativity.** The braiding `M ⊗ᴸ N ≅ N ⊗ᴸ M` sends `x ∪ y` to
`(-1)^(i*j) • (y ∪ x)`. -/
theorem derivedCupOfUnitIso_comm (h : i + j = n)
    (x : ShiftedHom ((singleFunctor C 0).obj V) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj V) N j) :
    derivedCupOfUnitIso R u M N h x y ≫ (((derivedTensorBraiding C).hom.app M).app N)⟦n⟧' =
      (i * j).negOnePow • derivedCupOfUnitIso R u N M ((add_comm j i).trans h) y x := by
  rw [derivedCupOfUnitIso_apply, derivedCupOfUnitIso_apply, Category.assoc,
    ShiftedHom.derivedCup_comm, Linear.comp_units_smul]

/-- **Associativity.** The associator `(M ⊗ᴸ N) ⊗ᴸ P ≅ M ⊗ᴸ (N ⊗ᴸ P)` sends `(x ∪ y) ∪ z` to
`x ∪ (y ∪ z)`. -/
theorem derivedCupOfUnitIso_assoc {P : DerivedCategory C} {k ij jk : ℤ}
    (x : ShiftedHom ((singleFunctor C 0).obj V) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj V) N j)
    (z : ShiftedHom ((singleFunctor C 0).obj V) P k)
    (hij : i + j = ij) (hjk : j + k = jk) (h : ij + k = n) :
    derivedCupOfUnitIso R u _ P h (derivedCupOfUnitIso R u M N hij x y) z ≫
        ((((derivedTensorAssociator C).hom.app M).app N).app P)⟦n⟧' =
      derivedCupOfUnitIso R u M _ (by rw [← hjk, ← add_assoc, hij, h]) x
        (derivedCupOfUnitIso R u N P hjk y z) := by
  rw [derivedCupOfUnitIso_apply, singleFunctor_map_hom_comp_derivedCupOfUnitIso, Category.assoc,
    ShiftedHom.derivedCup_assoc _ _ _ hij hjk h, derivedCupOfUnitIso_apply,
    singleFunctor_map_hom_comp_derivedCupOfUnitIso]

/-- **The unit class is a left unit.** The class `1` of degree `0` given by `u⁻¹ : V ≅ 𝟙` satisfies
`1 ∪ y = y`, through the isomorphism `𝟙 ⊗ᴸ N ≅ N`. -/
theorem derivedCupOfUnitIso_unit_left (y : ShiftedHom ((singleFunctor C 0).obj V) N j) :
    derivedCupOfUnitIso R u _ N (zero_add j)
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map u.inv)) y ≫
      ((derivedTensorLeftUnitor C).hom.app N)⟦j⟧' = y := by
  rw [derivedCupOfUnitIso_apply, singleFunctor_map_hom_comp_mk₀_map_inv, Category.assoc,
    ShiftedHom.mk₀_id_derivedCup, ← Functor.map_comp_assoc]
  simp

/-- **The unit class is a right unit.** The class `1` of degree `0` given by `u⁻¹ : V ≅ 𝟙` satisfies
`x ∪ 1 = x`, through the isomorphism `M ⊗ᴸ 𝟙 ≅ M`. -/
theorem derivedCupOfUnitIso_unit_right (x : ShiftedHom ((singleFunctor C 0).obj V) M i) :
    derivedCupOfUnitIso R u M _ (add_zero i) x
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor C 0).map u.inv)) ≫
      ((derivedTensorRightUnitor C).hom.app M)⟦i⟧' = x := by
  rw [derivedCupOfUnitIso_apply, singleFunctor_map_hom_comp_mk₀_map_inv, Category.assoc,
    ShiftedHom.derivedCup_mk₀_id, ← Functor.map_comp_assoc]
  simp

end TauCeti
