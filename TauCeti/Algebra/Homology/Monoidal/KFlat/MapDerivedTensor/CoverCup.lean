/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Cover.Action
public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct.UnitIso
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.Comp
public import TauCeti.Algebra.Homology.Monoidal.KFlat.MapDerivedTensor.CupProduct

/-!
# Cup products with inverse image coefficients, and automorphisms of a cover

Let `P : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with derived
tensor products, which also preserves the coproducts that form total tensor complexes (for example a
left adjoint). The motivating case is the inverse image `p⁻¹` of sheaves of `Λ`-modules along a
morphism `p : Y → X`. Let `V ≅ 𝟙` be a model of the unit of `D`, such as the constant sheaf `Λ_Y`.
For complexes `M` and `N` in the derived category of `C`, this file defines the cup product

`Hⁱ(Y, p⁻¹ M) × Hʲ(Y, p⁻¹ N) → Hⁱ⁺ʲ(Y, p⁻¹ (M ⊗ᴸ N))`,

the cup product in `D` followed by the comparison `p⁻¹ M ⊗ᴸ p⁻¹ N ⟶ p⁻¹ (M ⊗ᴸ N)`. It proves that
pullback along `P` sends cup products to these cup products, and that the action `a^♮` of an
endomorphism `a` of `Y` over `X` (`CategoryTheory.Functor.derivedCoverAction`) preserves them:
`a^♮ (x ∪ y) = a^♮ x ∪ a^♮ y`. The second statement uses that the identification
`c_a : a⁻¹ p⁻¹ ≅ p⁻¹` is monoidal, and that the comparisons of derived tensor products of `p⁻¹` and
`a⁻¹` compose (`CategoryTheory.Functor.mapDerivedTensorComparison_comp`).

## Main declarations

* `CategoryTheory.Functor.derivedCoverCup`: the cup product with coefficients in the image of `P`,
  as a bilinear map.
* `CategoryTheory.Functor.derivedCoverCup_naturality`: naturality in `M` and `N`.
* `CategoryTheory.Functor.derivedCoverCup_comm`: graded commutativity, for a braided functor.
* `CategoryTheory.Functor.derivedCoverCup_unit_left`,
  `CategoryTheory.Functor.derivedCoverCup_unit_right`: the unit laws.
* `CategoryTheory.Functor.mapShiftedHomSingle_derivedCupOfUnitIso`: pullback along `P` preserves
  cup products.
* `CategoryTheory.Functor.derivedCoverAction_derivedCoverCup`: endomorphisms of a cover preserve
  cup products.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory TauCeti
open scoped MonoidalCategory

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃

universe w₁ w₂

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory C] [HasDerivedCategory.{w₁} C]
  [(CochainComplex.KFlat.localizerMorphism C).IsLeftDerivabilityStructure]
  {D : Type*} [Category* D] [Abelian D] [MonoidalCategory D] [MonoidalPreadditive D]
  [∀ X Y : GradedObject ℤ D, GradedObject.HasTensor X Y]
  [∀ X Y Z : GradedObject ℤ D, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [BraidedCategory D] [HasDerivedCategory.{w₂} D]
  [(CochainComplex.KFlat.localizerMorphism D).IsLeftDerivabilityStructure]
  (P : C ⥤ D) [P.Additive] [P.Monoidal] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) P]
  (R : Type*) [CommRing R] [CategoryTheory.Linear R D] [MonoidalLinear R D]
  {V : D} (v : 𝟙_ D ≅ V)

/-- The canonical comparison `P X ⊗ᴸ P Y ⟶ P (X ⊗ᴸ Y)`. -/
local notation "γ" => P.mapDerivedTensorComparison P.mapCochainTensorCurriedIso.hom

section Definition

variable (M N : DerivedCategory C) {i j n : ℤ}

/-- **The cup product with inverse image coefficients.** Let `P` be an exact monoidal functor
which also preserves the coproducts that form total tensor complexes, with derived functor `P'`, and
let `v : 𝟙 ≅ V`. For classes `x : V ⟶ (P' M)⟦i⟧` and `y : V ⟶ (P' N)⟦j⟧`, the
class `x ∪ y : V ⟶ (P' (M ⊗ᴸ N))⟦n⟧`, for `n = i + j`, as a bilinear map: the cup product of `x`
and `y` followed by the comparison `P' M ⊗ᴸ P' N ⟶ P' (M ⊗ᴸ N)`. -/
def derivedCoverCup (h : i + j = n) :
    ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) i →ₗ[R]
      ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj N) j →ₗ[R]
        ShiftedHom ((singleFunctor D 0).obj V)
          (P.mapDerivedCategory.obj (((derivedTensor C).obj M).obj N)) n :=
  (derivedCupOfUnitIso R v _ _ h).compr₂ (Linear.rightComp R _ ((((γ).app M).app N)⟦n⟧'))

variable {M N}

/-- The formula for the cup product with inverse image coefficients. -/
lemma derivedCoverCup_apply (h : i + j = n)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) i)
    (y : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj N) j) :
    P.derivedCoverCup R v M N h x y =
      derivedCupOfUnitIso R v _ _ h x y ≫ (((γ).app M).app N)⟦n⟧' :=
  (rfl)

/-- **Naturality in the coefficients.** For `f : M ⟶ M'` and `g : N ⟶ N'` in the derived category of
`C`, `f_* x ∪ g_* y = (f ⊗ᴸ g)_* (x ∪ y)`. -/
theorem derivedCoverCup_naturality {M' N' : DerivedCategory C} (h : i + j = n)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) i)
    (y : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj N) j)
    (f : M ⟶ M') (g : N ⟶ N') :
    P.derivedCoverCup R v M' N' h (x ≫ (P.mapDerivedCategory.map f)⟦i⟧')
        (y ≫ (P.mapDerivedCategory.map g)⟦j⟧') =
      P.derivedCoverCup R v M N h x y ≫ (P.mapDerivedCategory.map
        (((derivedTensor C).map f).app N ≫ ((derivedTensor C).obj M').map g))⟦n⟧' := by
  have hf := NatTrans.congr_app ((γ).naturality f) N
  have hg := ((γ).app M').naturality g
  dsimp at hf hg
  rw [derivedCoverCup_apply, derivedCoverCup_apply, derivedCupOfUnitIso_naturality]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [hg, reassoc_of% hf, P.mapDerivedCategory.map_comp]

/-- **Graded commutativity.** Let `F` be an exact braided monoidal functor which also preserves the
coproducts that form total tensor complexes. Then the image under `F` of the braiding
`M ⊗ᴸ N ≅ N ⊗ᴸ M` sends `x ∪ y` to `(-1)^(i*j) • (y ∪ x)`. -/
theorem derivedCoverCup_comm (F : C ⥤ D) [F.Additive] [F.Braided] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) F]
    (h : i + j = n)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (F.mapDerivedCategory.obj M) i)
    (y : ShiftedHom ((singleFunctor D 0).obj V) (F.mapDerivedCategory.obj N) j) :
    F.derivedCoverCup R v M N h x y ≫
        (F.mapDerivedCategory.map (((derivedTensorBraiding C).hom.app M).app N))⟦n⟧' =
      (i * j).negOnePow • F.derivedCoverCup R v N M ((add_comm j i).trans h) y x := by
  rw [derivedCoverCup_apply, derivedCoverCup_apply, Category.assoc, ← Functor.map_comp,
    mapDerivedTensorComparison_eq_leftDerivedTensorComparison,
    leftDerivedTensorComparison_app_app_braiding, Functor.map_comp, ← Category.assoc,
    derivedCupOfUnitIso_comm, Linear.units_smul_comp]

/-- **The unit class is a left unit.** The class `1` of degree `0` given by `V ≅ 𝟙 ≅ P 𝟙` satisfies
`1 ∪ y = y`, through the isomorphism `𝟙 ⊗ᴸ N ≅ N`. -/
theorem derivedCoverCup_unit_left
    (y : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj N) j) :
    P.derivedCoverCup R v _ N (zero_add j)
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor D 0).map v.inv ≫ P.mapDerivedUnitIso.hom)) y ≫
      (P.mapDerivedCategory.map ((derivedTensorLeftUnitor C).hom.app N))⟦j⟧' = y := by
  have h := derivedCupOfUnitIso_naturality R v (zero_add j)
    (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor D 0).map v.inv)) y P.mapDerivedUnitIso.hom (𝟙 _)
  rw [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, ShiftedHom.mk₀_comp_mk₀, Functor.map_id,
    Category.comp_id, Functor.map_id, Category.comp_id] at h
  rw [derivedCoverCup_apply, h]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [mapDerivedTensorComparison_left_unitality, derivedCupOfUnitIso_unit_left]

/-- **The unit class is a right unit.** The class `1` of degree `0` given by `V ≅ 𝟙 ≅ P 𝟙` satisfies
`x ∪ 1 = x`, through the isomorphism `M ⊗ᴸ 𝟙 ≅ M`. -/
theorem derivedCoverCup_unit_right
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) i) :
    P.derivedCoverCup R v M _ (add_zero i) x
        (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor D 0).map v.inv ≫ P.mapDerivedUnitIso.hom)) ≫
      (P.mapDerivedCategory.map ((derivedTensorRightUnitor C).hom.app M))⟦i⟧' = x := by
  have h := derivedCupOfUnitIso_naturality R v (add_zero i) x
    (ShiftedHom.mk₀ (0 : ℤ) rfl ((singleFunctor D 0).map v.inv)) (𝟙 _) P.mapDerivedUnitIso.hom
  rw [← ShiftedHom.comp_mk₀ (ShiftedHom.mk₀ _ _ _) (0 : ℤ) rfl, ShiftedHom.mk₀_comp_mk₀,
    Functor.map_id, Category.comp_id, Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  rw [derivedCoverCup_apply, h]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [mapDerivedTensorComparison_right_unitality, derivedCupOfUnitIso_unit_right]

end Definition

variable {U : C} (u : 𝟙_ C ≅ U) {M N : DerivedCategory C} {i j n : ℤ}

/-- **Pullback preserves cup products.** Let `u : 𝟙 ≅ U` and `v : 𝟙 ≅ V`, and let `κ : V ⟶ P U`
correspond to the unit comparison of `P`. Then the pullback `P^*` of shifted morphisms along `P` and
`κ` satisfies `P^* (x ∪ y) = P^* x ∪ P^* y`. -/
theorem mapShiftedHomSingle_derivedCupOfUnitIso [CategoryTheory.Linear R C] [MonoidalLinear R C]
    (κ : V ⟶ P.obj U) (hκ : v.hom ≫ κ = LaxMonoidal.ε P ≫ P.map u.hom) (h : i + j = n)
    (x : ShiftedHom ((singleFunctor C 0).obj U) M i)
    (y : ShiftedHom ((singleFunctor C 0).obj U) N j) :
    P.mapShiftedHomSingle κ _ n (derivedCupOfUnitIso R u M N h x y) =
      P.derivedCoverCup R v M N h (P.mapShiftedHomSingle κ M i x)
        (P.mapShiftedHomSingle κ N j y) := by
  have hmap (K : DerivedCategory C) (m : ℤ) (z : ShiftedHom ((singleFunctor C 0).obj U) K m) :
      P.mapShiftedHomUnit ((singleFunctor C 0).map u.hom ≫ z) =
        (singleFunctor D 0).map v.hom ≫ P.mapShiftedHomSingle κ K m z := by
    rw [mapShiftedHomUnit_eq_mapShiftedHomSingle]
    exact P.mapShiftedHomSingle_singleFunctor_map_comp κ _ _ _ hκ.symm K z
  rw [← cancel_epi ((singleFunctor D 0).map v.hom), ← hmap,
    singleFunctor_map_hom_comp_derivedCupOfUnitIso, derivedCoverCup_apply,
    singleFunctor_map_hom_comp_derivedCupOfUnitIso_assoc, ← hmap, ← hmap,
    mapShiftedHomUnit_derivedCup]

/-- **Endomorphisms of a cover preserve cup products**: `a^♮ (x ∪ y) = a^♮ x ∪ a^♮ y`. Here `a^♮` is
the map `CategoryTheory.Functor.derivedCoverAction` induced by an exact monoidal functor `A` and a
monoidal isomorphism `c : P ⋙ A ≅ P`, and the isomorphism `ε : V ≅ P U` corresponds to the unit
comparison of `P`. Both `P` and `A` also preserve the coproducts that form total tensor
complexes. -/
theorem derivedCoverAction_derivedCoverCup (ε : V ≅ P.obj U)
    (hε : v.hom ≫ ε.hom = LaxMonoidal.ε P ≫ P.map u.hom)
    (A : D ⥤ D) [A.Additive] [A.Monoidal] [PreservesFiniteLimits A] [PreservesFiniteColimits A]
    [∀ n : ℤ, PreservesColimitsOfShape (Discrete {pq : ℤ × ℤ // pq.1 + pq.2 = n}) A]
    (c : P ⋙ A ≅ P) [NatTrans.IsMonoidal c.hom] (h : i + j = n)
    (x : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj M) i)
    (y : ShiftedHom ((singleFunctor D 0).obj V) (P.mapDerivedCategory.obj N) j) :
    P.derivedCoverAction ε A c _ n (P.derivedCoverCup R v M N h x y) =
      P.derivedCoverCup R v M N h (P.derivedCoverAction ε A c M i x)
        (P.derivedCoverAction ε A c N j y) := by
  have hκ : v.hom ≫ ε.hom ≫ c.inv.app U ≫ A.map ε.inv = LaxMonoidal.ε A ≫ A.map v.hom := by
    have hc := c.inv.naturality u.hom
    have hc' := NatTrans.IsMonoidal.unit (τ := c.inv)
    have hv : v.hom = LaxMonoidal.ε P ≫ P.map u.hom ≫ ε.inv := by
      rw [← reassoc_of% hε, Iso.hom_inv_id, Category.comp_id]
    dsimp at hc hc'
    rw [reassoc_of% hε, reassoc_of% hc, reassoc_of% hc', hv]
    simp
  -- The pullback along `A` commutes with postcomposition by the comparison of `P`.
  have hmap : A.mapShiftedHomSingle (ε.hom ≫ c.inv.app U ≫ A.map ε.inv)
      (P.mapDerivedCategory.obj (((derivedTensor C).obj M).obj N)) n
      (derivedCupOfUnitIso R v _ _ h x y ≫ (((γ).app M).app N)⟦n⟧') =
        A.mapShiftedHomSingle (ε.hom ≫ c.inv.app U ≫ A.map ε.inv) _ n
          (derivedCupOfUnitIso R v _ _ h x y) ≫
            (A.mapDerivedCategory.map (((γ).app M).app N))⟦n⟧' := by
    rw [← ShiftedHom.comp_mk₀ _ (0 : ℤ) rfl, mapShiftedHomSingle_naturality, ShiftedHom.map_mk₀,
      ShiftedHom.comp_mk₀]
  have hcomp := mapDerivedTensorComparison_comp P A c.hom M N
  rw [derivedCoverAction_apply, derivedCoverCup_apply, derivedCoverAction_apply,
    derivedCoverAction_apply, derivedCoverCup_apply, hmap,
    A.mapShiftedHomSingle_derivedCupOfUnitIso R v v _ hκ, derivedCoverCup_apply,
    derivedCupOfUnitIso_naturality]
  simp only [Category.assoc, ← Functor.map_comp]
  simp only [NatTrans.comp_app, comp_obj] at hcomp
  rw [hcomp]

end CategoryTheory.Functor
