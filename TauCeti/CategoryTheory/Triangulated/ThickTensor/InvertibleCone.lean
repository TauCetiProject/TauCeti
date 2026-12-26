/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.InvertibleObject
public import TauCeti.CategoryTheory.Triangulated.ThickPower
public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Ideal
import TauCeti.CategoryTheory.Monoidal.Scalar.Shift
import TauCeti.CategoryTheory.Monoidal.ZeroMorphisms

/-!
# Cones of morphisms from the unit to invertible objects

Let `C` be a tensor triangulated category and `f : 𝟙_ C ⟶ U` a morphism to an invertible object.
The morphism `f ⊗ f` acts as zero on the cone of `f` (Balmer 2010, Proposition 2.13). It follows
that a thick tensor ideal contains the cone of `f` as soon as it contains one of its nonzero tensor
powers.

Let `P` be a thick tensor ideal, and let `g : 𝟙_ C ⟶ V` be another morphism to an invertible object.
The cone of `f ⊗ g` lies in `P` exactly when the cones of `f` and `g` do. If `U = V` and the cone of
`f + g` lies in `P`, then so does the tensor product of the cones of `f` and `g`.

The proofs work modulo `P`, that is, modulo the morphisms that factor through an object of `P`. If
the cone of `f` lies in `P`, then `f` can be cancelled: a morphism `a` acts as zero on `X` modulo `P`
as soon as `a ⊗ f` does. The octahedral axiom is not needed, and the braiding does not have to be
symmetric.

For the endomorphisms of the unit, the results on products and tensor powers need no braiding. They
are in `TauCeti.CategoryTheory.Triangulated.ThickTensor.Scalar`.

## Main results

* `TauCeti.whiskerLeft_tensorHom_self_eq_zero_of_distTriang`: `f ⊗ f` acts as zero on the cone.
* `CategoryTheory.ObjectProperty.FactorsThrough.of_whiskerLeft_tensorHom`: cancellation of a
  morphism with cone in `P`.
* `TauCeti.prop_tensorPow_iff_of_distTriang_of_isInvertible`,
  `TauCeti.thickTensorIdealClosure_singleton_tensorPow_of_isInvertible` and
  `TauCeti.isIso_iff_exists_isZero_tensorPow`: tensor powers of the cone.
* `TauCeti.trW_tensorHom_iff` and `TauCeti.prop_tensor_of_trW_add`: the cones of products and sums.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Proposition 2.13, Proposition 2.16 and
  Theorem 5.3.
-/

public section

open CategoryTheory MonoidalCategory Limits Pretriangulated

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

namespace TauCeti

/-- Let `f` be a morphism from the unit. If `h ≫ f⟦1⟧' = 0`, then `f` acts as zero on the shift of
the unit after composition with `h`. -/
private lemma comp_whiskerLeft_shift_eq_zero [(curriedTensor C).CommShift₂Int] {U Z : C}
    {f : 𝟙_ C ⟶ U} {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hf : h ≫ f⟦(1 : ℤ)⟧' = 0) :
    h ▷ 𝟙_ C ≫ (𝟙_ C)⟦(1 : ℤ)⟧ ◁ f = 0 := by
  have h₂ := ((tensorRight (𝟙_ C)).commShiftIso (1 : ℤ)).hom.naturality f
  have h₃ : 𝟙_ C ◁ f = f ▷ 𝟙_ C ≫ (ρ_ U).hom ≫ (λ_ U).inv := by simp [← unitors_equal]
  rw [whiskerLeft_shift, h₃, Functor.map_comp]
  dsimp at h₂ ⊢
  rw [Category.assoc, ← reassoc_of% h₂, ← comp_whiskerRight_assoc, hf,
    ← cancel_epi (ρ_ Z).inv, ← rightUnitor_inv_naturality_assoc, zero_comp, comp_zero]

variable [HasZeroObject C] [Pretriangulated C] [BraidedCategory C]

/-- **The tensor square of a morphism acts as zero on its cone** (Balmer 2010, Proposition 2.13). If
`𝟙_ C ⟶ U ⟶ Z ⟶ (𝟙_ C)⟦1⟧` is a distinguished triangle with first morphism `f`, and `U` is
invertible, then `Z ◁ (f ⊗ₘ f) = 0`. -/
theorem whiskerLeft_tensorHom_self_eq_zero_of_distTriang [(curriedTensor C).CommShift₂Int] {U Z : C}
    [IsInvertible U] {f : 𝟙_ C ⟶ U} {g : U ⟶ Z} {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) : Z ◁ (f ⊗ₘ f) = 0 := by
  -- The braiding of `U` with itself is a scalar, so `U ◁ f` and `f ▷ U` agree up to a scalar.
  have h₁ : U ◁ f ≫ g ▷ U = 0 := by
    have hfg : U ◁ f ≫ U ◁ g = 0 := by
      have : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← whiskerLeft_comp, this]
      exact (tensorLeft U).map_zero _ _
    rw [← cancel_mono (β_ Z U).hom, Category.assoc, BraidedCategory.braiding_naturality_left,
      braiding_eq_selfBraidingScalar, ← scalarRightHom_apply_asHom _ (.of _),
      End.scalarRightHom_naturality, reassoc_of% hfg, zero_comp, zero_comp]
  -- So the action of `f` on `Z` factors through `h`.
  obtain ⟨k, hk⟩ : ∃ k : (𝟙_ C)⟦(1 : ℤ)⟧ ⟶ Z ⊗ U, (ρ_ Z).inv ≫ Z ◁ f = h ≫ k :=
    Triangle.yoneda_exact₃ _ hT ((ρ_ Z).inv ≫ Z ◁ f) <| show g ≫ (ρ_ Z).inv ≫ Z ◁ f = 0 by
      rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, h₁, comp_zero]
  refine whiskerLeft_tensorHom_eq_zero ((ρ_ Z).hom ≫ h) k
    (by rw [Category.assoc, ← hk, Iso.hom_inv_id_assoc]) ?_
  have h₂ : h ≫ f⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
  rw [comp_whiskerRight_assoc, comp_whiskerLeft_shift_eq_zero h₂, comp_zero]

end TauCeti

namespace CategoryTheory.ObjectProperty.FactorsThrough

variable {P : ObjectProperty C} {X A A' B B' : C} {a : A ⟶ A'} {b : B ⟶ B'}

omit [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- If `a` acts on `X` as a morphism that factors through `P`, then so does `i ≫ a ≫ j`. -/
private lemma whiskerLeft_comp_comp (ha : P.FactorsThrough (X ◁ a)) (i : B ⟶ A) (j : A' ⟶ B') :
    P.FactorsThrough (X ◁ (i ≫ a ≫ j)) := by
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  exact (ha.comp_right _).comp_left _

variable [HasZeroObject C] [Pretriangulated C] [P.IsThickTensorIdeal]

/-- If `f` acts on `X` as a morphism that factors through a thick tensor ideal `P`, and `P` contains
the cone of `X ◁ f`, then `P` contains `X`. -/
private lemma prop_of_whiskerLeft {U : C} {f : 𝟙_ C ⟶ U} (h : P.FactorsThrough (X ◁ f))
    (hf : P.trW (X ◁ f)) : P X :=
  P.prop_of_iso (ρ_ X) ((P.factorsThrough_iff_of_trW hf).1 h)

variable [BraidedCategory C]

/-- If `a` acts on `X` as a morphism that factors through `P`, then so does `a ⊗ b`. -/
private lemma whiskerLeft_tensorHom_left (ha : P.FactorsThrough (X ◁ a)) (b : B ⟶ B') :
    P.FactorsThrough (X ◁ (a ⊗ₘ b)) := by
  obtain ⟨K, hK, i, p, h⟩ := (P.factorsThrough_iff _).1 ha
  have : X ◁ (a ⊗ₘ b) =
      ((α_ X A B).inv ≫ i ▷ B) ≫ p ▷ B ≫ (α_ X A' B).hom ≫ X ◁ A' ◁ b := by
    simp [MonoidalCategory.tensorHom_def, ← comp_whiskerRight_assoc, ← h]
  exact this ▸ factorsThrough_comp P (prop_tensor_right hK B) _ _

/-- If `b` acts on `X` as a morphism that factors through `P`, then so does `a ⊗ b`. -/
private lemma whiskerLeft_tensorHom_right (hb : P.FactorsThrough (X ◁ b)) (a : A ⟶ A') :
    P.FactorsThrough (X ◁ (a ⊗ₘ b)) := by
  have : a ⊗ₘ b = (β_ A B).hom ≫ (b ⊗ₘ a) ≫ (β_ A' B').inv := by
    rw [← BraidedCategory.braiding_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  exact this ▸ (hb.whiskerLeft_tensorHom_left a).whiskerLeft_comp_comp _ _

variable [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated]

/-- **Cancellation of morphisms with cone in a thick tensor ideal.** Let `P` be a thick tensor ideal
that contains the cone of the action `X ◁ f` of a morphism `f` from the unit, for example because it
contains the cone of `f`. If `a ⊗ f` acts on `X` as a morphism that factors through `P`, then so
does `a`. -/
theorem of_whiskerLeft_tensorHom {U : C} {f : 𝟙_ C ⟶ U}
    (h : P.FactorsThrough (X ◁ (a ⊗ₘ f))) (hf : P.trW (X ◁ f)) : P.FactorsThrough (X ◁ a) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp] at h
  have ha : a = (ρ_ A).inv ≫ a ▷ 𝟙_ C ≫ (ρ_ A').hom := by simp
  exact ha ▸ (h.of_comp_of_trW (P.trW_whiskerLeft_whiskerLeft X A' hf)).whiskerLeft_comp_comp _ _

end CategoryTheory.ObjectProperty.FactorsThrough

namespace TauCeti

variable [HasZeroObject C] [Pretriangulated C] [BraidedCategory C] [(curriedTensor C).CommShift₂Int]
  [∀ X : C, (tensorLeft X).IsTriangulated] {P : ObjectProperty C} [P.IsThickTensorIdeal]

section Cone

variable {U Z : C} [IsInvertible U] {f : 𝟙_ C ⟶ U} {g : U ⟶ Z} {h : Z ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}

/-- If a thick tensor ideal contains `(X ⊗ Z) ⊗ Z`, where `Z` is the cone of a morphism from the
unit to an invertible object, then it contains `X ⊗ Z`. -/
private lemma prop_tensor_of_prop_tensor_tensor (hT : Triangle.mk f g h ∈ distTriang C) (X : C)
    (hX : P ((X ⊗ Z) ⊗ Z)) : P (X ⊗ Z) := by
  -- The cone of `(X ⊗ Z) ◁ f` is `(X ⊗ Z) ⊗ Z`.
  have hf : P.trW ((X ⊗ Z) ◁ f) := .mk P ((tensorLeft (X ⊗ Z)).map_distinguished _ hT) hX
  have h₀ : (X ⊗ Z) ◁ (f ⊗ₘ f) = 0 := by
    rw [tensor_whiskerLeft, whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT,
      ← curriedTensor_obj_map, Functor.map_zero, zero_comp, comp_zero]
  exact ObjectProperty.FactorsThrough.prop_of_whiskerLeft
    (.of_whiskerLeft_tensorHom (h₀ ▸ .zero P _ _) hf) hf

/-- **Tensor powers of the cone of a morphism to an invertible object** (Balmer 2010,
Proposition 2.16). For `n ≠ 0`, a thick tensor ideal contains the `n`-th tensor power of the cone
exactly when it contains the cone. For endomorphisms of the unit, see
`TauCeti.prop_tensorPow_iff_of_distTriang`, which needs no braiding. -/
theorem prop_tensorPow_iff_of_distTriang_of_isInvertible (hT : Triangle.mk f g h ∈ distTriang C)
    {n : ℕ} (hn : n ≠ 0) : P (tensorPow Z n) ↔ P Z :=
  P.prop_tensorPow_iff_of_prop_tensor_tensor (prop_tensor_of_prop_tensor_tensor hT) hn

/-- For `n ≠ 0`, the cone of a morphism from the unit to an invertible object and its `n`-th tensor
power generate the same thick tensor ideal (Balmer 2010, Proposition 2.16). -/
theorem thickTensorIdealClosure_singleton_tensorPow_of_isInvertible
    (hT : Triangle.mk f g h ∈ distTriang C) {n : ℕ} (hn : n ≠ 0) :
    (ObjectProperty.singleton (tensorPow Z n)).thickTensorIdealClosure =
      (ObjectProperty.singleton Z).thickTensorIdealClosure :=
  ObjectProperty.thickTensorIdealClosure_singleton_tensorPow_eq hn <|
    (prop_tensorPow_iff_of_distTriang_of_isInvertible hT hn).1 <|
      ObjectProperty.le_thickTensorIdealClosure _ _ (by simp)

/-- A morphism from the unit to an invertible object is an isomorphism exactly when its cone is
tensor-nilpotent. -/
theorem isIso_iff_exists_isZero_tensorPow (hT : Triangle.mk f g h ∈ distTriang C) :
    IsIso f ↔ ∃ n : ℕ, IsZero (tensorPow Z n) :=
  (Triangle.isZero₃_iff_isIso₁ _ hT).symm.trans <|
    ObjectProperty.prop_iff_exists_prop_tensorPow _ (prop_tensor_of_prop_tensor_tensor hT)

end Cone

/-- **The cone of a product.** Let `f` and `g` be morphisms from the unit to invertible objects. A
thick tensor ideal contains the cone of `f ⊗ g` exactly when it contains the cones of `f` and `g`.
The octahedral axiom (`IsTriangulated C`) is not assumed. -/
theorem trW_tensorHom_iff {U V : C} [IsInvertible U] [IsInvertible V] {f : 𝟙_ C ⟶ U}
    {g : 𝟙_ C ⟶ V} : P.trW (f ⊗ₘ g) ↔ P.trW f ∧ P.trW g := by
  -- The product as a morphism from the unit.
  let k : 𝟙_ C ⟶ U ⊗ V := (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)
  have hk : P.trW k ↔ P.trW (f ⊗ₘ g) := P.trW.cancel_left_of_respectsIso _ _
  rw [← hk]
  refine ⟨fun h ↦ ?_, fun ⟨hf, hg⟩ ↦ ?_⟩
  · -- The square of `f ⊗ g` is the product of the squares of `f` and of `g`.
    have hs : k ⊗ₘ k = ((λ_ (𝟙_ C)).inv ⊗ₘ (λ_ (𝟙_ C)).inv) ≫ tensorμ _ _ _ _ ≫
        ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)) ≫ tensorδ _ _ _ _ := by
      rw [← tensorμ_natural_assoc, tensorμ_tensorδ, Category.comp_id, tensorHom_comp_tensorHom]
    have key {Z : C} (hZ : P.FactorsThrough (Z ◁ ((f ⊗ₘ f) ⊗ₘ (g ⊗ₘ g)))) : P Z := by
      have hkZ := P.trW_whiskerLeft Z h
      refine ObjectProperty.FactorsThrough.prop_of_whiskerLeft (.of_whiskerLeft_tensorHom (f := k) ?_ hkZ) hkZ
      rw [hs, whiskerLeft_comp]
      exact (hZ.whiskerLeft_comp_comp _ _).comp_left _
    constructor
    · obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle f
      exact .mk P hT (key (.whiskerLeft_tensorHom_left
        (whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT ▸ .zero P _ _) _))
    · obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle g
      exact .mk P hT (key (.whiskerLeft_tensorHom_right
        (whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT ▸ .zero P _ _) _))
  · obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle k
    replace hf := P.trW_whiskerLeft Z hf
    replace hg := P.trW_whiskerLeft Z hg
    -- Cancel the four factors of `(f ⊗ g) ⊗ (f ⊗ g)`.
    have cancel {A A' : C} {a : A ⟶ A'} (h : P.FactorsThrough (Z ◁ (a ⊗ₘ k))) :
        P.FactorsThrough (Z ◁ a) := by
      refine .of_whiskerLeft_tensorHom (.of_whiskerLeft_tensorHom ?_ hg) hf
      have : (a ⊗ₘ f) ⊗ₘ g = ((α_ _ _ _).hom ≫ _ ◁ (λ_ (𝟙_ C)).hom) ≫ (a ⊗ₘ k) ≫
          (α_ _ _ _).inv := by
        simp [k, ← id_tensorHom]
      exact this ▸ h.whiskerLeft_comp_comp _ _
    have hk₀ : P.FactorsThrough (Z ◁ (𝟙 (𝟙_ C) ⊗ₘ k)) := .whiskerLeft_tensorHom_right
      (cancel (whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT ▸ .zero P _ _)) _
    refine .mk P hT (P.prop_of_iso (ρ_ Z) ((P.factorsThrough_id_iff _).1 ?_))
    simpa using cancel hk₀

/-- **The cone of a sum.** Let `f` and `g` be morphisms from the unit to an invertible object. If a
thick tensor ideal contains the cone of `f + g`, then it contains the tensor product of the cones
of `f` and `g`. -/
theorem prop_tensor_of_trW_add {U : C} [IsInvertible U] {f g : 𝟙_ C ⟶ U} (h : P.trW (f + g))
    {Z₁ Z₂ : C} {a₁ : U ⟶ Z₁} {b₁ : Z₁ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} {a₂ : U ⟶ Z₂}
    {b₂ : Z₂ ⟶ (𝟙_ C)⟦(1 : ℤ)⟧} (hT₁ : Triangle.mk f a₁ b₁ ∈ distTriang C)
    (hT₂ : Triangle.mk g a₂ b₂ ∈ distTriang C) : P (Z₁ ⊗ Z₂) := by
  -- The squares of `f` and of `g` act as zero on the tensor product of the cones.
  have h₀ {X Y A B : C} {a : A ⟶ B} (ha : Y ◁ a = 0) : P.FactorsThrough ((X ⊗ Y) ◁ a) := by
    rw [tensor_whiskerLeft, ha, ← curriedTensor_obj_map, Functor.map_zero, zero_comp, comp_zero]
    exact .zero P _ _
  have hg : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (g ⊗ₘ g)) :=
    h₀ (whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT₂)
  have hf : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (f ⊗ₘ f)) := by
    have := (h₀ (X := Z₂) (whiskerLeft_tensorHom_self_eq_zero_of_distTriang hT₁)).comp_right
      ((β_ Z₂ Z₁).hom ▷ _)
    rw [whisker_exchange] at this
    simpa using this.comp_left ((β_ Z₂ Z₁).inv ▷ _)
  have hfg := P.trW_whiskerLeft (Z₁ ⊗ Z₂) h
  -- Products with `f + g` can be checked on the two summands.
  have cancel {A B : C} {a : A ⟶ B} (h₁ : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (a ⊗ₘ f)))
      (h₂ : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (a ⊗ₘ g))) : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ a) := by
    refine .of_whiskerLeft_tensorHom ?_ hfg
    have hadd {X Y Y' : C} (u v : Y ⟶ Y') : X ◁ (u + v) = X ◁ u + X ◁ v :=
      (tensorLeft X).map_add
    rw [tensorHom_def, hadd, Preadditive.comp_add, hadd, ← tensorHom_def, ← tensorHom_def]
    exact h₁.add h₂
  -- Modulo `P`, the morphisms `f ⊗ g`, `f` and `g` act as zero.
  have h₁ : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (f ⊗ₘ g)) := by
    refine cancel ?_ ?_
    · have : (f ⊗ₘ g) ⊗ₘ f = ((α_ _ _ _).hom ≫ _ ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv) ≫
          ((f ⊗ₘ f) ⊗ₘ g) ≫ (α_ _ _ _).hom ≫ _ ◁ (β_ _ _).inv ≫ (α_ _ _ _).inv := by
        simp [← id_tensorHom]
      exact this ▸ (hf.whiskerLeft_tensorHom_left g).whiskerLeft_comp_comp _ _
    · have : (f ⊗ₘ g) ⊗ₘ g = (α_ _ _ _).hom ≫ (f ⊗ₘ (g ⊗ₘ g)) ≫ (α_ _ _ _).inv := by simp
      exact this ▸ (hg.whiskerLeft_tensorHom_right f).whiskerLeft_comp_comp _ _
  have h₂ : P.FactorsThrough ((Z₁ ⊗ Z₂) ◁ (g ⊗ₘ f)) := by
    have : g ⊗ₘ f = (β_ _ _).hom ≫ (f ⊗ₘ g) ≫ (β_ _ _).inv := by simp
    exact this ▸ h₁.whiskerLeft_comp_comp _ _
  refine ObjectProperty.FactorsThrough.prop_of_whiskerLeft ?_ hfg
  rw [← curriedTensor_obj_map, Functor.map_add]
  exact (cancel hf h₁).add (cancel h₂ hg)

end TauCeti
