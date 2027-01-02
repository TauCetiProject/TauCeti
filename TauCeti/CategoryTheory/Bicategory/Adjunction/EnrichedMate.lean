/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Enriched.HomCongr
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Mate
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
import TauCeti.CategoryTheory.Enriched.NaturalTransformation
public import TauCeti.CategoryTheory.Enriched.TensorProduct.Basic

/-!
# Enriched bicategorical adjunction transposition and mates

A compatible local enrichment of a bicategory makes adjunction transposition an isomorphism
of enriched Hom objects. Horizontal composition is an enriched functor out of the tensor
product of the two hom-categories. Its restriction to the ordinary categories agrees with
the native bicategory operation. The associator and unitors are natural in the enrichment.

The square conventions follow `CategoryTheory.Bicategory.mateEquiv`. The local Hom objects
need not be detected by their maps from the tensor unit.

## References

* E. Cheng, N. Gurski and E. Riehl, *Cyclic multicategories, multivariable adjunctions and
  mates*, Section 1.
* G. M. Kelly, *Basic concepts of enriched category theory*, Section 1.4.
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CategoryTheory.Bicategory

universe w v u vV uV

variable {B : Type u} [Bicategory.{w, v} B]
variable (V : Type uV) [Category.{vV} V] [MonoidalCategory V] [SymmetricCategory V]
variable [∀ a b : B, EnrichedOrdinaryCategory V (a ⟶ b)]

/-- An enriched horizontal composition whose object operation is the native composition
of 1-cells. -/
structure EnrichedHorizontalComposition where
  /-- Horizontal composition as an enriched functor on the tensor product of hom-categories. -/
  functor (a b c : B) : EnrichedFunctor V ((a ⟶ b) × (b ⟶ c)) (a ⟶ c)
  /-- Its action on objects is composition in the bicategory. -/
  obj_eq (a b c : B) : (functor a b c).obj = fun p => p.1 ≫ p.2

namespace EnrichedHorizontalComposition

variable {V}
variable (H : EnrichedHorizontalComposition (B := B) V)

private def withObj {C D : Type v} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (obj : C → D) (eq : F.obj = obj) :
    EnrichedFunctor V C D where
  obj := obj
  map X Y := Eq.rec (motive := fun f _ => (X ⟶[V] Y) ⟶ (f X ⟶[V] f Y)) (F.map X Y) eq
  map_id X := by
    subst obj
    exact F.map_id X
  map_comp X Y Z := by
    subst obj
    exact F.map_comp X Y Z

/-- Horizontal composition on two entire local Hom objects. -/
def map {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} :
    (f ⟶[V] f') ⊗ (g ⟶[V] g') ⟶ ((f ≫ g) ⟶[V] (f' ≫ g')) :=
  (withObj (H.functor a b c) (fun p => p.1 ≫ p.2) (H.obj_eq a b c)).map (f, g) (f', g')

@[reassoc]
theorem map_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
        (eId V f ⊗ₘ eId V g) ≫ H.map = eId V (f ≫ g) := by
  simpa only [TauCeti.eId_tensor_eq, Category.assoc, map, withObj] using
    (withObj (H.functor a b c) _ (H.obj_eq a b c)).map_id (f, g)

@[reassoc]
theorem map_comp {a b c : B} (f₀ f₁ f₂ : a ⟶ b) (g₀ g₁ g₂ : b ⟶ c) :
    tensorμ (f₀ ⟶[V] f₁) (g₀ ⟶[V] g₁) (f₁ ⟶[V] f₂) (g₁ ⟶[V] g₂) ≫
        (eComp V f₀ f₁ f₂ ⊗ₘ eComp V g₀ g₁ g₂) ≫ H.map =
      (H.map ⊗ₘ H.map) ≫ eComp V (f₀ ≫ g₀) (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  simpa only [TauCeti.eComp_tensor_eq, Category.assoc, map, withObj] using
    (withObj (H.functor a b c) _ (H.obj_eq a b c)).map_comp (f₀, g₀) (f₁, g₁) (f₂, g₂)

/-- Enriched left whiskering, defined by specializing the first Hom to the identity of a
fixed 1-cell. -/
def whiskerLeft {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} :
    (g ⟶[V] g') ⟶ ((f ≫ g) ⟶[V] (f ≫ g')) :=
  (MonoidalCategory.leftUnitor _).inv ≫ eId V f ▷ (g ⟶[V] g') ≫ H.map

/-- Enriched right whiskering, defined by specializing the second Hom to the identity of a
fixed 1-cell. -/
def whiskerRight {a b c : B} {f f' : a ⟶ b} (g : b ⟶ c) :
    (f ⟶[V] f') ⟶ ((f ≫ g) ⟶[V] (f' ≫ g)) :=
  (MonoidalCategory.rightUnitor _).inv ≫ (f ⟶[V] f') ◁ eId V g ≫ H.map


open Category in
omit [SymmetricCategory V] in
private theorem eId_comp_unitor {C : Type v} [EnrichedCategory V C] (X Y : C) :
    eId V X ▷ (X ⟶[V] Y) ≫ eComp V X X Y = (MonoidalCategory.leftUnitor _).hom := by
  rw [← cancel_epi (MonoidalCategory.leftUnitor (X ⟶[V] Y)).inv]
  simp

open Category in
omit [SymmetricCategory V] in
private theorem comp_eId_unitor {C : Type v} [EnrichedCategory V C] (X Y : C) :
    (X ⟶[V] Y) ◁ eId V Y ≫ eComp V X Y Y = (MonoidalCategory.rightUnitor _).hom := by
  rw [← cancel_epi (MonoidalCategory.rightUnitor (X ⟶[V] Y)).inv]
  simp

section MiddleFour
open Category

@[reassoc]
private theorem tensorμ_separate (X Y : V) :
    ((MonoidalCategory.rightUnitor X).inv ⊗ₘ (MonoidalCategory.leftUnitor Y).inv) ≫
        tensorμ X (𝟙_ V) (𝟙_ V) Y ≫
        ((MonoidalCategory.rightUnitor X).hom ⊗ₘ (MonoidalCategory.leftUnitor Y).hom) =
      𝟙 (X ⊗ Y) := by
  rw [tensorμ, braiding_tensorUnit_left]
  monoidal

@[reassoc]
private theorem tensorμ_separate_swap (X Y : V) :
    ((MonoidalCategory.leftUnitor X).inv ⊗ₘ (MonoidalCategory.rightUnitor Y).inv) ≫
        tensorμ (𝟙_ V) X Y (𝟙_ V) ≫
        ((MonoidalCategory.leftUnitor Y).hom ⊗ₘ (MonoidalCategory.rightUnitor X).hom) =
      (β_ X Y).hom := by
  unfold tensorμ
  monoidal

end MiddleFour

@[reassoc]
theorem map_whiskerRight_whiskerLeft {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} :
    (H.whiskerRight g ⊗ₘ H.whiskerLeft f') ≫
        eComp V (f ≫ g) (f' ≫ g) (f' ≫ g') = H.map := by
  unfold whiskerRight whiskerLeft
  simp only [← tensorHom_id, ← id_tensorHom, ← tensorHom_comp_tensorHom_assoc, ← H.map_comp]
  rw [tensorμ_natural_assoc]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [tensorHom_id, id_tensorHom, comp_eId_unitor, eId_comp_unitor]
  rw [tensorμ_separate_assoc]

@[reassoc]
theorem map_whiskerLeft_whiskerRight {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} :
    (H.whiskerLeft f ⊗ₘ H.whiskerRight g') ≫
        eComp V (f ≫ g) (f ≫ g') (f' ≫ g') =
      (β_ (g ⟶[V] g') (f ⟶[V] f')).hom ≫ H.map := by
  unfold whiskerRight whiskerLeft
  simp only [← tensorHom_id, ← id_tensorHom, ← tensorHom_comp_tensorHom_assoc, ← H.map_comp]
  rw [tensorμ_natural_assoc]
  rw [tensorHom_comp_tensorHom_assoc]
  simp only [tensorHom_id, id_tensorHom, comp_eId_unitor, eId_comp_unitor]
  rw [tensorμ_separate_swap_assoc]

open Category in
@[reassoc]
private theorem tensorμ_left_id (X Y : V) :
    ((MonoidalCategory.leftUnitor X).inv ⊗ₘ (MonoidalCategory.leftUnitor Y).inv) ≫
        tensorμ (𝟙_ V) X (𝟙_ V) Y ≫ (MonoidalCategory.leftUnitor (𝟙_ V)).hom ▷ (X ⊗ Y) =
      (MonoidalCategory.leftUnitor (X ⊗ Y)).inv := by
  rw [← cancel_mono (MonoidalCategory.leftUnitor (X ⊗ Y)).hom]
  simp only [assoc, ← leftUnitor_monoidal, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    id_tensorHom_id]

open Category in
@[reassoc]
private theorem tensorμ_right_id (X Y : V) :
    ((MonoidalCategory.rightUnitor X).inv ⊗ₘ (MonoidalCategory.rightUnitor Y).inv) ≫
        tensorμ X (𝟙_ V) Y (𝟙_ V) ≫ (X ⊗ Y) ◁ (MonoidalCategory.leftUnitor (𝟙_ V)).hom =
      (MonoidalCategory.rightUnitor (X ⊗ Y)).inv := by
  rw [← cancel_mono (MonoidalCategory.rightUnitor (X ⊗ Y)).hom]
  simp only [assoc, ← rightUnitor_monoidal, tensorHom_comp_tensorHom, Iso.inv_hom_id,
    id_tensorHom_id]

open Category in
omit [SymmetricCategory V] in
private theorem eId_tensor_comp {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    (X : C) :
    (eId V X ⊗ₘ eId V X) ≫ eComp V X X X =
      (MonoidalCategory.leftUnitor (𝟙_ V)).hom ≫ eId V X := by
  rw [← cancel_epi (MonoidalCategory.leftUnitor (𝟙_ V)).inv]
  simpa only [assoc, Iso.inv_hom_id_assoc, id_comp, eHomEquiv_id] using
    (eHomEquiv_comp V (𝟙 X) (𝟙 X)).symm

@[reassoc]
theorem whiskerLeft_comp {a b c : B} (f : a ⟶ b) (g₀ g₁ g₂ : b ⟶ c) :
    eComp V g₀ g₁ g₂ ≫ H.whiskerLeft f =
      (H.whiskerLeft f ⊗ₘ H.whiskerLeft f) ≫ eComp V (f ≫ g₀) (f ≫ g₁) (f ≫ g₂) := by
  unfold whiskerLeft
  symm
  simp only [← tensorHom_comp_tensorHom_assoc, ← H.map_comp]
  simp only [← tensorHom_id]
  rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [eId_tensor_comp, ← tensorHom_comp_tensorHom_assoc]
  simp only [MonoidalCategory.id_whiskerRight, tensorHom_id, tensorμ_left_id_assoc]
  rw [leftUnitor_inv_comp_tensorHom_assoc]

@[reassoc]
theorem whiskerRight_comp {a b c : B} (f₀ f₁ f₂ : a ⟶ b) (g : b ⟶ c) :
    eComp V f₀ f₁ f₂ ≫ H.whiskerRight g =
      (H.whiskerRight g ⊗ₘ H.whiskerRight g) ≫ eComp V (f₀ ≫ g) (f₁ ≫ g) (f₂ ≫ g) := by
  unfold whiskerRight
  symm
  simp only [← tensorHom_comp_tensorHom_assoc, ← H.map_comp]
  simp only [← id_tensorHom]
  rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [eId_tensor_comp, ← tensorHom_comp_tensorHom_assoc]
  simp only [MonoidalCategory.whiskerLeft_id, id_tensorHom, tensorμ_right_id_assoc]
  rw [rightUnitor_inv_comp_tensorHom_assoc]

end EnrichedHorizontalComposition

open EnrichedHorizontalComposition

/-- Local enrichment compatible with the horizontal operation and coherences of a bicategory.
The naturality conditions are maps on the entire Hom objects, with the associator between
the two iterated horizontal compositions. -/
structure EnrichedMateData extends EnrichedHorizontalComposition (B := B) V where
  /-- Horizontal composition agrees with native whiskering on ordinary 2-cells. -/
  map_points {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    (MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫
        (eHomEquiv V η ⊗ₘ eHomEquiv V θ) ≫ toEnrichedHorizontalComposition.map =
      eHomEquiv V ((η ▷ g) ≫ (f' ◁ θ))
  /-- Enriched naturality of the associator. -/
  associator_naturality {a b c d : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
      {h h' : c ⟶ d} :
    (toEnrichedHorizontalComposition.map ▷ (h ⟶[V] h')) ≫
        toEnrichedHorizontalComposition.map ≫
        eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f' g' h').hom =
      (MonoidalCategory.associator (f ⟶[V] f') (g ⟶[V] g') (h ⟶[V] h')).hom ≫
        ((f ⟶[V] f') ◁ toEnrichedHorizontalComposition.map) ≫
        toEnrichedHorizontalComposition.map ≫
        eHomWhiskerRight V (Bicategory.associator f g h).hom (f' ≫ g' ≫ h')
  /-- Enriched naturality of the left unitor. -/
  leftUnitor_naturality {a b : B} {f g : a ⟶ b} :
    toEnrichedHorizontalComposition.whiskerLeft (𝟙 a) ≫
        eHomWhiskerLeft V (𝟙 a ≫ f) (Bicategory.leftUnitor g).hom =
      eHomWhiskerRight V (Bicategory.leftUnitor f).hom g
  /-- Enriched naturality of the right unitor. -/
  rightUnitor_naturality {a b : B} {f g : a ⟶ b} :
    toEnrichedHorizontalComposition.whiskerRight (𝟙 b) ≫
        eHomWhiskerLeft V (f ≫ 𝟙 b) (Bicategory.rightUnitor g).hom =
      eHomWhiskerRight V (Bicategory.rightUnitor f).hom g

namespace EnrichedMateData

variable {V}
variable (E : EnrichedMateData (B := B) V)

open Category

local notation "H" => E.toEnrichedHorizontalComposition

omit [SymmetricCategory V] in
@[reassoc]
private theorem eHomEquiv_pre {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V g ≫ eHomWhiskerRight V f Z = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]
  simp only [eHomWhiskerRight]

omit [SymmetricCategory V] in
@[reassoc]
private theorem eHomEquiv_post {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv V f ≫ eHomWhiskerLeft V X g = eHomEquiv V (f ≫ g) := by
  rw [eHomEquiv_comp, MonoidalCategory.unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
  simp only [eHomWhiskerLeft]

@[reassoc]
theorem whiskerLeft_points {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (θ : g ⟶ g') :
    eHomEquiv V θ ≫ (H).whiskerLeft f = eHomEquiv V (f ◁ θ) := by
  simpa only [Bicategory.id_whiskerRight, id_comp, eHomEquiv_id,
    leftUnitor_inv_comp_tensorHom_assoc, EnrichedHorizontalComposition.whiskerLeft, assoc] using E.map_points (𝟙 f) θ

@[reassoc]
theorem whiskerRight_points {a b c : B} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    eHomEquiv V η ≫ (H).whiskerRight g = eHomEquiv V (η ▷ g) := by
  simpa only [Bicategory.whiskerLeft_id, comp_id, eHomEquiv_id,
    MonoidalCategory.unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc,
    EnrichedHorizontalComposition.whiskerRight, assoc] using E.map_points η (𝟙 g)


@[reassoc]
private theorem swap_unit_point {X Y : V} (p : 𝟙_ V ⟶ Y) :
    (MonoidalCategory.rightUnitor X).inv ≫ (𝟙 X ⊗ₘ p) ≫ (β_ X Y).hom =
      (MonoidalCategory.leftUnitor X).inv ≫ (p ⊗ₘ 𝟙 X) := by
  rw [braiding_naturality, braiding_tensorUnit_right, assoc, Iso.inv_hom_id_assoc]

@[reassoc]
private theorem swap_point_unit {X Y : V} (p : 𝟙_ V ⟶ Y) :
    (MonoidalCategory.leftUnitor X).inv ≫ (p ⊗ₘ 𝟙 X) ≫ (β_ Y X).hom =
      (MonoidalCategory.rightUnitor X).inv ≫ (𝟙 X ⊗ₘ p) := by
  rw [braiding_naturality, braiding_tensorUnit_left, assoc, Iso.inv_hom_id_assoc]

@[reassoc]
theorem whiskerLeft_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (η : f ⟶ f') :
    (H).whiskerLeft f ≫ eHomWhiskerLeft V (f ≫ g) (η ▷ g') =
      (H).whiskerLeft f' ≫ eHomWhiskerRight V (η ▷ g) (f' ≫ g') := by
  calc
    _ = (MonoidalCategory.rightUnitor (g ⟶[V] g')).inv ≫
          (𝟙 _ ⊗ₘ eHomEquiv V η) ≫ (β_ (g ⟶[V] g') (f ⟶[V] f')).hom ≫ (H).map := by
      rw [← (H).map_whiskerLeft_whiskerRight]
      simp only [eHomWhiskerLeft, ← id_tensorHom]
      simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerRight_points,
        rightUnitor_inv_comp_tensorHom_assoc]
    _ = _ := by
      rw [swap_unit_point_assoc, ← (H).map_whiskerRight_whiskerLeft]
      simp only [eHomWhiskerRight, ← tensorHom_id]
      simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerRight_points,
        leftUnitor_inv_comp_tensorHom_assoc]

@[reassoc]
theorem whiskerRight_naturality {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (θ : g ⟶ g') :
    (H).whiskerRight g ≫ eHomWhiskerLeft V (f ≫ g) (f' ◁ θ) =
      (H).whiskerRight g' ≫ eHomWhiskerRight V (f ◁ θ) (f' ≫ g') := by
  calc
    _ = (MonoidalCategory.rightUnitor (f ⟶[V] f')).inv ≫
          (𝟙 _ ⊗ₘ eHomEquiv V θ) ≫ (H).map := by
      rw [← (H).map_whiskerRight_whiskerLeft]
      simp only [eHomWhiskerLeft, ← id_tensorHom]
      simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerLeft_points,
        rightUnitor_inv_comp_tensorHom_assoc]
    _ = _ := by
      rw [← swap_point_unit_assoc, ← (H).map_whiskerLeft_whiskerRight]
      simp only [eHomWhiskerRight, ← tensorHom_id]
      simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerLeft_points,
        leftUnitor_inv_comp_tensorHom_assoc]


omit [SymmetricCategory V] in
private def insertLeft {X : V} (p : 𝟙_ V ⟶ X) (Y : V) : Y ⟶ X ⊗ Y :=
  (MonoidalCategory.leftUnitor Y).inv ≫ p ▷ Y

omit [SymmetricCategory V] in
private def insertRight (X : V) {Y : V} (q : 𝟙_ V ⟶ Y) : X ⟶ X ⊗ Y :=
  (MonoidalCategory.rightUnitor X).inv ≫ X ◁ q

omit [SymmetricCategory V] in
@[reassoc]
private theorem insertLeft_map {X Y Z : V} (p : 𝟙_ V ⟶ X) (f : Y ⟶ Z) :
    insertLeft p Y ≫ X ◁ f = f ≫ insertLeft p Z := by
  simpa only [insertLeft, tensorHom_def p f, assoc] using leftUnitor_inv_comp_tensorHom p f

omit [SymmetricCategory V] in
@[reassoc]
private theorem insertRight_map {X Y Z : V} (f : X ⟶ Y) (q : 𝟙_ V ⟶ Z) :
    insertRight X q ≫ f ▷ Z = f ≫ insertRight Y q := by
  simpa only [insertRight, tensorHom_def' f q, assoc] using rightUnitor_inv_comp_tensorHom f q

omit [SymmetricCategory V] in
@[reassoc]
private theorem insertLeft_left {X Y : V} (p : 𝟙_ V ⟶ X) (q : 𝟙_ V ⟶ Y) (Z : V) :
    insertLeft ((MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫ (p ⊗ₘ q)) Z ≫
        (MonoidalCategory.associator X Y Z).hom =
      insertLeft p Z ≫ X ◁ insertLeft q Z := by
  unfold insertLeft
  rw [MonoidalCategory.tensorHom_def p q]
  monoidal

omit [SymmetricCategory V] in
@[reassoc]
private theorem insertRight_right (X : V) {Y Z : V} (p : 𝟙_ V ⟶ Y) (q : 𝟙_ V ⟶ Z) :
    insertRight X p ≫ insertRight (X ⊗ Y) q ≫ (MonoidalCategory.associator X Y Z).hom =
      insertRight X ((MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫ (p ⊗ₘ q)) := by
  unfold insertRight
  rw [MonoidalCategory.tensorHom_def p q]
  monoidal

omit [SymmetricCategory V] in
@[reassoc]
private theorem insertLeft_right {X Z : V} (p : 𝟙_ V ⟶ X) (Y : V) (q : 𝟙_ V ⟶ Z) :
    insertLeft p Y ≫ insertRight (X ⊗ Y) q ≫ (MonoidalCategory.associator X Y Z).hom =
      insertRight Y q ≫ insertLeft p (Y ⊗ Z) := by
  unfold insertLeft insertRight
  simp only [assoc]
  rw [MonoidalCategory.rightUnitor_inv_naturality_assoc (p ▷ Y),
    MonoidalCategory.leftUnitor_inv_naturality_assoc (Y ◁ q)]
  slice_rhs 3 4 =>
    rw [MonoidalCategory.whisker_exchange]
  monoidal

@[reassoc]
private theorem insertLeft_map_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (X : V) :
    insertLeft ((MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫ (eId V f ⊗ₘ eId V g)) X ≫
        (H).map ▷ X =
      insertLeft (eId V (f ≫ g)) X := by
  rw [insertLeft, assoc, ← MonoidalCategory.comp_whiskerRight, assoc, (H).map_id]
  rfl

@[reassoc]
private theorem insertRight_map_id {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (X : V) :
    insertRight X ((MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫ (eId V f ⊗ₘ eId V g)) ≫
        X ◁ (H).map =
      insertRight X (eId V (f ≫ g)) := by
  rw [insertRight, assoc, ← MonoidalCategory.whiskerLeft_comp, assoc, (H).map_id]
  rfl

@[reassoc]
theorem associator_naturality_left {a b c d : B} {f f' : a ⟶ b}
    (g : b ⟶ c) (h : c ⟶ d) :
    ((H).whiskerRight g ≫ (H).whiskerRight h) ≫
        eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f' g h).hom =
      (H).whiskerRight (g ≫ h) ≫
        eHomWhiskerRight V (Bicategory.associator f g h).hom (f' ≫ g ≫ h) := by
  have eq := congrArg (fun k => insertRight (f ⟶[V] f') (eId V g) ≫
    insertRight ((f ⟶[V] f') ⊗ (g ⟶[V] g)) (eId V h) ≫ k)
      (E.associator_naturality (f := f) (f' := f') (g := g) (g' := g)
        (h := h) (h' := h))
  simp only [insertRight_right_assoc, insertRight_map_id_assoc,
    insertRight_map_assoc] at eq
  simpa only [EnrichedHorizontalComposition.whiskerLeft, EnrichedHorizontalComposition.whiskerRight,
    insertLeft, insertRight, assoc] using eq

@[reassoc]
theorem associator_naturality_middle {a b c d : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (h : c ⟶ d) :
    ((H).whiskerLeft f ≫ (H).whiskerRight h) ≫
        eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f g' h).hom =
      ((H).whiskerRight h ≫ (H).whiskerLeft f) ≫
        eHomWhiskerRight V (Bicategory.associator f g h).hom (f ≫ g' ≫ h) := by
  have eq := congrArg (fun k => insertLeft (eId V f) (g ⟶[V] g') ≫
    insertRight ((f ⟶[V] f) ⊗ (g ⟶[V] g')) (eId V h) ≫ k)
      (E.associator_naturality (f := f) (f' := f) (g := g) (g' := g')
        (h := h) (h' := h))
  simp only [insertLeft_right_assoc, insertRight_map_assoc, insertLeft_map_assoc] at eq
  simpa only [EnrichedHorizontalComposition.whiskerLeft, EnrichedHorizontalComposition.whiskerRight,
    insertLeft, insertRight, assoc] using eq

@[reassoc]
theorem associator_naturality_right {a b c d : B} (f : a ⟶ b)
    (g : b ⟶ c) {h h' : c ⟶ d} :
    (H).whiskerLeft (f ≫ g) ≫
        eHomWhiskerLeft V ((f ≫ g) ≫ h) (Bicategory.associator f g h').hom =
      ((H).whiskerLeft g ≫ (H).whiskerLeft f) ≫
        eHomWhiskerRight V (Bicategory.associator f g h).hom (f ≫ g ≫ h') := by
  have eq := congrArg (fun k =>
    insertLeft ((MonoidalCategory.leftUnitor (𝟙_ V)).inv ≫ (eId V f ⊗ₘ eId V g))
      (h ⟶[V] h') ≫ k)
      (E.associator_naturality (f := f) (f' := f) (g := g) (g' := g)
        (h := h) (h' := h'))
  simp only [insertLeft_map_id_assoc, insertLeft_left_assoc,
    insertLeft_map_assoc] at eq
  simpa only [EnrichedHorizontalComposition.whiskerLeft, EnrichedHorizontalComposition.whiskerRight,
    insertLeft, insertRight, assoc] using eq


@[reassoc]
theorem whiskerLeft_post {a b c : B} (f : a ⟶ b) {g g' g'' : b ⟶ c} (θ : g' ⟶ g'') :
    eHomWhiskerLeft V g θ ≫ (H).whiskerLeft f =
      (H).whiskerLeft f ≫ eHomWhiskerLeft V (f ≫ g) (f ◁ θ) := by
  unfold eHomWhiskerLeft
  simp only [assoc]
  rw [(H).whiskerLeft_comp]
  simp only [← id_tensorHom]
  simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerLeft_points,
    rightUnitor_inv_comp_tensorHom_assoc]

@[reassoc]
theorem whiskerLeft_pre {a b c : B} (f : a ⟶ b) {g g' g'' : b ⟶ c} (θ : g ⟶ g') :
    eHomWhiskerRight V θ g'' ≫ (H).whiskerLeft f =
      (H).whiskerLeft f ≫ eHomWhiskerRight V (f ◁ θ) (f ≫ g'') := by
  unfold eHomWhiskerRight
  simp only [assoc]
  rw [(H).whiskerLeft_comp]
  simp only [← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerLeft_points,
    leftUnitor_inv_comp_tensorHom_assoc]

@[reassoc]
theorem whiskerRight_post {a b c : B} {f f' f'' : a ⟶ b} (g : b ⟶ c) (η : f' ⟶ f'') :
    eHomWhiskerLeft V f η ≫ (H).whiskerRight g =
      (H).whiskerRight g ≫ eHomWhiskerLeft V (f ≫ g) (η ▷ g) := by
  unfold eHomWhiskerLeft
  simp only [assoc]
  rw [(H).whiskerRight_comp]
  simp only [← id_tensorHom]
  simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerRight_points,
    rightUnitor_inv_comp_tensorHom_assoc]

@[reassoc]
theorem whiskerRight_pre {a b c : B} {f f' f'' : a ⟶ b} (g : b ⟶ c) (η : f ⟶ f') :
    eHomWhiskerRight V η f'' ≫ (H).whiskerRight g =
      (H).whiskerRight g ≫ eHomWhiskerRight V (η ▷ g) (f'' ≫ g) := by
  unfold eHomWhiskerRight
  simp only [assoc]
  rw [(H).whiskerRight_comp]
  simp only [← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, id_comp, E.whiskerRight_points,
    leftUnitor_inv_comp_tensorHom_assoc]


section Transposition

universe v₁ v₂ u₁ u₂

omit [SymmetricCategory V] in
private def homAdjunctionIso
    {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [EnrichedOrdinaryCategory V C] [EnrichedOrdinaryCategory V D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : CategoryTheory.Adjunction L R)
    (leftMap : ∀ X Y : C, (X ⟶[V] Y) ⟶ (L.obj X ⟶[V] L.obj Y))
    (rightMap : ∀ X Y : D, (X ⟶[V] Y) ⟶ (R.obj X ⟶[V] R.obj Y))
    (leftPre : ∀ {X Y Z : C} (f : X ⟶ Y),
      eHomWhiskerRight V f Z ≫ leftMap X Z =
        leftMap Y Z ≫ eHomWhiskerRight V (L.map f) (L.obj Z))
    (rightPost : ∀ {X Y Z : D} (f : Y ⟶ Z),
      eHomWhiskerLeft V X f ≫ rightMap X Z =
        rightMap X Y ≫ eHomWhiskerLeft V (R.obj X) (R.map f))
    (unitNaturality : ∀ X Y : C,
      eHomWhiskerLeft V X (adj.unit.app Y) =
        leftMap X Y ≫ rightMap (L.obj X) (L.obj Y) ≫
          eHomWhiskerRight V (adj.unit.app X) (R.obj (L.obj Y)))
    (counitNaturality : ∀ X Y : D,
      rightMap X Y ≫ leftMap (R.obj X) (R.obj Y) ≫
        eHomWhiskerLeft V (L.obj (R.obj X)) (adj.counit.app Y) =
          eHomWhiskerRight V (adj.counit.app X) Y)
    (X : C) (Y : D) : (X ⟶[V] R.obj Y) ≅ (L.obj X ⟶[V] Y) where
  hom := leftMap X (R.obj Y) ≫ eHomWhiskerLeft V (L.obj X) (adj.counit.app Y)
  inv := rightMap (L.obj X) Y ≫ eHomWhiskerRight V (adj.unit.app X) (R.obj Y)
  hom_inv_id := by
    simp only [assoc]
    rw [reassoc_of% (rightPost (X := L.obj X) (adj.counit.app Y)), eHom_whisker_exchange,
      ← reassoc_of% (unitNaturality X (R.obj Y))]
    simp only [Functor.id_obj, ← eHomWhiskerLeft_comp, adj.right_triangle_components,
      eHomWhiskerLeft_id]
  inv_hom_id := by
    simp only [assoc]
    rw [reassoc_of% (leftPre (Z := R.obj Y) (adj.unit.app X)), ← eHom_whisker_exchange,
      reassoc_of% (counitNaturality (L.obj X) Y), ← eHomWhiskerRight_comp,
      adj.left_triangle_components, eHomWhiskerRight_id]

end Transposition


omit [SymmetricCategory V] in
private theorem iso_naturality_inv {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {S S' T T' : C} {M : V} (fMap : M ⟶ S ⟶[V] T) (gMap : M ⟶ S' ⟶[V] T')
    (s : S ≅ S') (t : T ≅ T')
    (eq : fMap ≫ eHomWhiskerLeft V S t.hom = gMap ≫ eHomWhiskerRight V s.hom T') :
    gMap ≫ eHomWhiskerLeft V S' t.inv = fMap ≫ eHomWhiskerRight V s.inv T := by
  simpa only [IsIso.inv_eq_of_hom_inv_id s.hom_inv_id,
    IsIso.inv_eq_of_hom_inv_id t.hom_inv_id] using
    TauCeti.comp_eHomWhiskerLeft_inv_eq_comp_eHomWhiskerRight_inv fMap gMap s.hom t.hom eq


private theorem associator_naturality_middle_inv {a b c d : B} (f : a ⟶ b)
    {g g' : b ⟶ c} (h : c ⟶ d) :
    ((H).whiskerRight h ≫ (H).whiskerLeft f) ≫
        eHomWhiskerLeft V (f ≫ g ≫ h) (Bicategory.associator f g' h).inv =
      ((H).whiskerLeft f ≫ (H).whiskerRight h) ≫
        eHomWhiskerRight V (Bicategory.associator f g h).inv ((f ≫ g') ≫ h) :=
  iso_naturality_inv _ _ _ _ (E.associator_naturality_middle f h)

private theorem associator_naturality_right_inv {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h h' : c ⟶ d} :
    ((H).whiskerLeft g ≫ (H).whiskerLeft f) ≫
        eHomWhiskerLeft V (f ≫ g ≫ h) (Bicategory.associator f g h').inv =
      (H).whiskerLeft (f ≫ g) ≫
        eHomWhiskerRight V (Bicategory.associator f g h).inv ((f ≫ g) ≫ h') :=
  iso_naturality_inv _ _ _ _ (E.associator_naturality_right f g)

local notation "natComp" => TauCeti.comp_eHomWhiskerLeft_comp_eq_comp_eHomWhiskerRight_comp

section NativeWhiskering

variable {b c d : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)

private theorem precomp_unit_naturality (f g : b ⟶ d) :
    eHomWhiskerLeft V f ((adj.precomp d).unit.app g) =
      (H).whiskerLeft r ≫ (H).whiskerLeft l ≫
        eHomWhiskerRight V ((adj.precomp d).unit.app f) (l ≫ r ≫ g) := by
  have left : (H).whiskerLeft (𝟙 b) ≫ eHomWhiskerLeft V (𝟙 b ≫ f) (Bicategory.leftUnitor g).hom =
      𝟙 (f ⟶[V] g) ≫ eHomWhiskerRight V (Bicategory.leftUnitor f).hom g := by
    simpa only [id_comp] using E.leftUnitor_naturality (f := f) (g := g)
  dsimp only [Functor.id_obj, Functor.comp_obj, Bicategory.precomp]
  simp only [Adjunction.precomp_unit_app]
  simpa only [id_comp, assoc] using
    natComp _ _ _ _ _ _ _ (iso_naturality_inv _ _ _ _ left)
      (natComp _ _ _ _ _ _ _ (E.whiskerLeft_naturality (g := f) (g' := g) adj.unit)
        (E.associator_naturality_right (h := f) (h' := g) l r))

private theorem precomp_counit_naturality (f g : c ⟶ d) :
    (H).whiskerLeft l ≫ (H).whiskerLeft r ≫
        eHomWhiskerLeft V (r ≫ l ≫ f) ((adj.precomp d).counit.app g) =
      eHomWhiskerRight V ((adj.precomp d).counit.app f) g := by
  have left : (H).whiskerLeft (𝟙 c) ≫ eHomWhiskerLeft V (𝟙 c ≫ f) (Bicategory.leftUnitor g).hom =
      𝟙 (f ⟶[V] g) ≫ eHomWhiskerRight V (Bicategory.leftUnitor f).hom g := by
    simpa only [id_comp] using E.leftUnitor_naturality (f := f) (g := g)
  dsimp only [Functor.id_obj, Functor.comp_obj, Bicategory.precomp]
  simp only [Adjunction.precomp_counit_app]
  simpa only [id_comp, assoc] using
    natComp _ _ _ _ _ _ _
      (iso_naturality_inv _ _ _ _ (E.associator_naturality_right (h := f) (h' := g) r l))
      (natComp _ _ _ _ _ _ _ (E.whiskerLeft_naturality (g := f) (g' := g) adj.counit) left)

private theorem postcomp_unit_naturality (f g : d ⟶ b) :
    eHomWhiskerLeft V f ((adj.postcomp d).unit.app g) =
      (H).whiskerRight l ≫ (H).whiskerRight r ≫
        eHomWhiskerRight V ((adj.postcomp d).unit.app f) ((g ≫ l) ≫ r) := by
  have right : (H).whiskerRight (𝟙 b) ≫ eHomWhiskerLeft V (f ≫ 𝟙 b) (Bicategory.rightUnitor g).hom =
      𝟙 (f ⟶[V] g) ≫ eHomWhiskerRight V (Bicategory.rightUnitor f).hom g := by
    simpa only [id_comp] using E.rightUnitor_naturality (f := f) (g := g)
  dsimp only [Functor.id_obj, Functor.comp_obj, Bicategory.postcomp]
  simp only [Adjunction.postcomp_unit_app]
  simpa only [id_comp, assoc] using
    natComp _ _ _ _ _ _ _ (iso_naturality_inv _ _ _ _ right)
      (natComp _ _ _ _ _ _ _ (E.whiskerRight_naturality (f := f) (f' := g) adj.unit)
        (iso_naturality_inv _ _ _ _ (E.associator_naturality_left (f := f) (f' := g) l r)))

private theorem postcomp_counit_naturality (f g : d ⟶ c) :
    (H).whiskerRight r ≫ (H).whiskerRight l ≫
        eHomWhiskerLeft V ((f ≫ r) ≫ l) ((adj.postcomp d).counit.app g) =
      eHomWhiskerRight V ((adj.postcomp d).counit.app f) g := by
  have right : (H).whiskerRight (𝟙 c) ≫ eHomWhiskerLeft V (f ≫ 𝟙 c) (Bicategory.rightUnitor g).hom =
      𝟙 (f ⟶[V] g) ≫ eHomWhiskerRight V (Bicategory.rightUnitor f).hom g := by
    simpa only [id_comp] using E.rightUnitor_naturality (f := f) (g := g)
  dsimp only [Functor.id_obj, Functor.comp_obj, Bicategory.postcomp]
  simp only [Adjunction.postcomp_counit_app]
  simpa only [id_comp, assoc] using
    natComp _ _ _ _ _ _ _ (E.associator_naturality_left (f := f) (f' := g) r l)
      (natComp _ _ _ _ _ _ _ (E.whiskerRight_naturality (f := f) (f' := g) adj.counit) right)

/-- Transposition across a left adjunction edge on the entire Hom object. -/
def enrichedHomIso₁ {g : b ⟶ d} {h : c ⟶ d} :
    (g ⟶[V] (l ≫ h)) ≅ ((r ≫ g) ⟶[V] h) :=
  homAdjunctionIso (adj.precomp d) (fun _ _ => (H).whiskerLeft r)
    (fun _ _ => (H).whiskerLeft l) (E.whiskerLeft_pre r) (E.whiskerLeft_post l)
    (E.precomp_unit_naturality adj) (E.precomp_counit_naturality adj) g h

/-- Transposition across a right adjunction edge on the entire Hom object. -/
def enrichedHomIso₂ {g : d ⟶ b} {h : d ⟶ c} :
    ((g ≫ l) ⟶[V] h) ≅ (g ⟶[V] (h ≫ r)) :=
  (homAdjunctionIso (adj.postcomp d) (fun _ _ => (H).whiskerRight l)
    (fun _ _ => (H).whiskerRight r) (E.whiskerRight_pre l) (E.whiskerRight_post r)
    (E.postcomp_unit_naturality adj) (E.postcomp_counit_naturality adj) g h).symm

end NativeWhiskering


section PointComparison

variable {b c d : B} {l : b ⟶ c} {r : c ⟶ b} (adj : l ⊣ r)

/-- Points of the first enriched transposition give the ordinary left-edge transpose. -/
@[reassoc]
theorem enrichedHomIso₁_hom_points {g : b ⟶ d} {h : c ⟶ d} (γ : g ⟶ l ≫ h) :
    eHomEquiv V γ ≫ (E.enrichedHomIso₁ adj).hom = eHomEquiv V (adj.homEquiv₁ γ) := by
  dsimp only [enrichedHomIso₁, homAdjunctionIso, Bicategory.precomp]
  rw [E.whiskerLeft_points_assoc, eHomEquiv_post,
    Adjunction.precomp_counit_app, Adjunction.homEquiv₁_apply]

/-- Points of the inverse first transposition give the inverse ordinary left-edge transpose. -/
@[reassoc]
theorem enrichedHomIso₁_inv_points {g : b ⟶ d} {h : c ⟶ d} (γ : r ≫ g ⟶ h) :
    eHomEquiv V γ ≫ (E.enrichedHomIso₁ adj).inv = eHomEquiv V (adj.homEquiv₁.symm γ) := by
  dsimp only [enrichedHomIso₁, homAdjunctionIso, Bicategory.precomp]
  rw [E.whiskerLeft_points_assoc, eHomEquiv_pre,
    Adjunction.precomp_unit_app, Adjunction.homEquiv₁_symm_apply]
  simp only [assoc]

/-- Points of the second enriched transposition give the ordinary right-edge transpose. -/
@[reassoc]
theorem enrichedHomIso₂_hom_points {g : d ⟶ b} {h : d ⟶ c} (γ : g ≫ l ⟶ h) :
    eHomEquiv V γ ≫ (E.enrichedHomIso₂ adj).hom = eHomEquiv V (adj.homEquiv₂ γ) := by
  dsimp only [enrichedHomIso₂, Iso.symm_hom, homAdjunctionIso, Bicategory.postcomp]
  rw [E.whiskerRight_points_assoc, eHomEquiv_pre,
    Adjunction.postcomp_unit_app, Adjunction.homEquiv₂_apply]
  simp only [assoc]

/-- Points of the inverse second transposition give the inverse ordinary right-edge transpose. -/
@[reassoc]
theorem enrichedHomIso₂_inv_points {g : d ⟶ b} {h : d ⟶ c} (γ : g ⟶ h ≫ r) :
    eHomEquiv V γ ≫ (E.enrichedHomIso₂ adj).inv = eHomEquiv V (adj.homEquiv₂.symm γ) := by
  dsimp only [enrichedHomIso₂, Iso.symm_inv, homAdjunctionIso, Bicategory.postcomp]
  rw [E.whiskerRight_points_assoc, eHomEquiv_post,
    Adjunction.postcomp_counit_app, Adjunction.homEquiv₂_symm_apply]

end PointComparison

omit [SymmetricCategory V] in
@[reassoc]
private theorem eHomEquiv_congr {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {X Y X' Y' : C} (s : X ≅ X') (t : Y ≅ Y') (γ : X ⟶ Y) :
    eHomEquiv V γ ≫ (Iso.eHomCongr V s t).hom = eHomEquiv V (s.inv ≫ γ ≫ t.hom) := by
  simp only [Iso.eHomCongr_hom, assoc, eHomEquiv_pre_assoc, eHomEquiv_post]

omit [SymmetricCategory V] in
@[reassoc]
private theorem eHomEquiv_congr_inv {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {X Y X' Y' : C} (s : X ≅ X') (t : Y ≅ Y') (γ : X' ⟶ Y') :
    eHomEquiv V γ ≫ (Iso.eHomCongr V s t).inv = eHomEquiv V (s.hom ≫ γ ≫ t.inv) := by
  simp only [Iso.eHomCongr_inv, assoc, eHomEquiv_pre_assoc, eHomEquiv_post]

section Mate

variable {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate correspondence as an isomorphism of whole local Hom objects. -/
def enrichedMateIso {g : a ⟶ c} {h : b ⟶ d} :
    ((g ≫ l₂) ⟶[V] (l₁ ≫ h)) ≅ ((r₁ ≫ g) ⟶[V] (h ≫ r₂)) :=
  E.enrichedHomIso₂ adj₂ ≪≫
    Iso.eHomCongr V (Iso.refl g) (Bicategory.associator l₁ h r₂) ≪≫
    E.enrichedHomIso₁ adj₁

/-- The enriched mate map agrees with Mathlib's mate on points. -/
@[reassoc]
theorem enrichedMateIso_hom_points {g : a ⟶ c} {h : b ⟶ d} (γ : g ≫ l₂ ⟶ l₁ ≫ h) :
    eHomEquiv V γ ≫ (E.enrichedMateIso adj₁ adj₂).hom =
      eHomEquiv V (mateEquiv adj₁ adj₂ γ) := by
  simp only [enrichedMateIso, Iso.trans_hom, E.enrichedHomIso₂_hom_points_assoc,
    eHomEquiv_congr_assoc, Iso.refl_inv, id_comp, E.enrichedHomIso₁_hom_points, mateEquiv_apply]

/-- The inverse enriched mate map agrees with Mathlib's inverse mate on points. -/
@[reassoc]
theorem enrichedMateIso_inv_points {g : a ⟶ c} {h : b ⟶ d} (γ : r₁ ≫ g ⟶ h ≫ r₂) :
    eHomEquiv V γ ≫ (E.enrichedMateIso adj₁ adj₂).inv =
      eHomEquiv V ((mateEquiv adj₁ adj₂).symm γ) := by
  simp only [enrichedMateIso, Iso.trans_inv, assoc, E.enrichedHomIso₁_inv_points_assoc,
    eHomEquiv_congr_inv_assoc, Iso.refl_hom, id_comp, E.enrichedHomIso₂_inv_points, mateEquiv_symm_apply]

end Mate


section Pasting

omit [SymmetricCategory V] in
private def paste {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y Y' Z : C}
    (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (middle : X' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    P ⊗ Q ⟶ W ⟶[V] Z :=
  (fMap ⊗ₘ (gMap ≫ eHomWhiskerRight V middle Y')) ≫ eComp V X X' Y' ≫
    eHomWhiskerRight V first Y' ≫ eHomWhiskerLeft V W last


omit [SymmetricCategory V] in
@[reassoc]
private theorem eComp_slide {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    (X Y Y' Z : C) (θ : Y ⟶ Y') :
    eHomWhiskerLeft V X θ ▷ (Y' ⟶[V] Z) ≫ eComp V X Y' Z =
      (X ⟶[V] Y) ◁ eHomWhiskerRight V θ Z ≫ eComp V X Y Z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  simp only [MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, assoc]
  rw [← e_assoc']
  have coherent (P Q R : V) (θ' : 𝟙_ V ⟶ Q) :
      (MonoidalCategory.rightUnitor P).inv ▷ R ≫ (P ◁ θ') ▷ R ≫
          (MonoidalCategory.associator P Q R).hom =
        P ◁ (MonoidalCategory.leftUnitor R).inv ≫ P ◁ θ' ▷ R := by
    monoidal
  rw [reassoc_of% (coherent (X ⟶[V] Y) (Y ⟶[V] Y') (Y' ⟶[V] Z) (eHomEquiv V θ))]

omit [SymmetricCategory V] in
@[reassoc]
private theorem paste_pre {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {U W X X' Y Y' Z : C} (before : U ⟶ W)
    (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X') (middle : X' ⟶ Y)
    (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first fMap middle gMap last ≫ eHomWhiskerRight V before Z =
      paste (before ≫ first) fMap middle gMap last := by
  simp only [paste, assoc, eHom_whisker_exchange, eHomWhiskerRight_comp_assoc]

omit [SymmetricCategory V] in
@[reassoc]
private theorem paste_post {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y Y' Z T : C}
    (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X') (middle : X' ⟶ Y)
    (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) (after : Z ⟶ T) :
    paste first fMap middle gMap last ≫ eHomWhiskerLeft V W after =
      paste first fMap middle gMap (last ≫ after) := by
  simp only [paste, assoc, eHomWhiskerLeft_comp]

@[reassoc]
private theorem paste_whiskerLeft {a b c : B} (s : a ⟶ b)
    {P Q : V} {W X X' Y Y' Z : b ⟶ c} (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (middle : X' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first fMap middle gMap last ≫ (H).whiskerLeft s =
      paste (s ◁ first) (fMap ≫ (H).whiskerLeft s) (s ◁ middle)
        (gMap ≫ (H).whiskerLeft s) (s ◁ last) := by
  simp only [paste, assoc, E.whiskerLeft_post, E.whiskerLeft_pre_assoc,
    (H).whiskerLeft_comp_assoc, tensorHom_comp_tensorHom_assoc, E.whiskerLeft_pre]

@[reassoc]
private theorem paste_whiskerRight {a b c : B} (s : b ⟶ c)
    {P Q : V} {W X X' Y Y' Z : a ⟶ b} (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (middle : X' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first fMap middle gMap last ≫ (H).whiskerRight s =
      paste (first ▷ s) (fMap ≫ (H).whiskerRight s) (middle ▷ s)
        (gMap ≫ (H).whiskerRight s) (last ▷ s) := by
  simp only [paste, assoc, E.whiskerRight_post, E.whiskerRight_pre_assoc,
    (H).whiskerRight_comp_assoc, tensorHom_comp_tensorHom_assoc, E.whiskerRight_pre]

omit [SymmetricCategory V] in
@[reassoc]
private theorem paste_precompose {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q P' Q' : V} {W X X' Y Y' Z : C} (f : P' ⟶ P) (g : Q' ⟶ Q)
    (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X') (middle : X' ⟶ Y)
    (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    (f ⊗ₘ g) ≫ paste first fMap middle gMap last =
      paste first (f ≫ fMap) middle (g ≫ gMap) last := by
  simp only [paste, assoc, tensorHom_comp_tensorHom_assoc]

omit [SymmetricCategory V] in
private theorem paste_post_first {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' X'' Y Y' Z : C} (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (θ : X' ⟶ X'') (middle : X'' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first (fMap ≫ eHomWhiskerLeft V X θ) middle gMap last =
      paste first fMap (θ ≫ middle) gMap last := by
  unfold paste
  rw [eHomWhiskerRight_comp]
  simp only [← tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_def'_assoc (eHomWhiskerLeft V X θ) (eHomWhiskerRight V middle Y'),
    eComp_slide_assoc]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id]

omit [SymmetricCategory V] in
private theorem paste_pre_first {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W U X X' Y Y' Z : C} (first : W ⟶ U) (θ : U ⟶ X)
    (fMap : P ⟶ X ⟶[V] X') (middle : X' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first (fMap ≫ eHomWhiskerRight V θ X') middle gMap last =
      paste (first ≫ θ) fMap middle gMap last := by
  simp only [paste, eHomWhiskerRight_comp_assoc, eComp_eHomWhiskerRight_assoc]
  simp only [← tensorHom_id]
  simp only [tensorHom_comp_tensorHom_assoc, comp_id, assoc]

omit [SymmetricCategory V] in
private theorem paste_post_second {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y Y' Y'' Z : C} (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (middle : X' ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (θ : Y' ⟶ Y'') (last : Y'' ⟶ Z) :
    paste first fMap middle (gMap ≫ eHomWhiskerLeft V Y θ) last =
      paste first fMap middle gMap (θ ≫ last) := by
  unfold paste
  simp only [assoc, eHomWhiskerLeft_comp]
  rw [eHom_whisker_exchange V middle θ, ← eHom_whisker_exchange_assoc V first θ,
    eComp_eHomWhiskerLeft_assoc]
  simp only [← id_tensorHom]
  simp only [tensorHom_comp_tensorHom_assoc, comp_id, assoc]

omit [SymmetricCategory V] in
private theorem paste_pre_second {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y U Y' Z : C} (first : W ⟶ X) (fMap : P ⟶ X ⟶[V] X')
    (middle : X' ⟶ U) (θ : U ⟶ Y) (gMap : Q ⟶ Y ⟶[V] Y') (last : Y' ⟶ Z) :
    paste first fMap middle (gMap ≫ eHomWhiskerRight V θ Y') last =
      paste first fMap (middle ≫ θ) gMap last := by
  simp only [paste, assoc, eHomWhiskerRight_comp]


section MateFormula

variable {a b c d : B} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
  {g : a ⟶ c} {h : b ⟶ d}

/-- The mate map is double whiskering between its unit and counit boundary maps. -/
theorem enrichedMateIso_hom :
    (E.enrichedMateIso adj₁ adj₂ (g := g) (h := h)).hom =
      (H).whiskerRight r₂ ≫ (H).whiskerLeft r₁ ≫
        eHomWhiskerRight V
          (r₁ ◁ ((Bicategory.rightUnitor g).inv ≫ g ◁ adj₂.unit ≫
            (Bicategory.associator g l₂ r₂).inv)) (r₁ ≫ ((l₁ ≫ h) ≫ r₂)) ≫
        eHomWhiskerLeft V (r₁ ≫ g)
          (r₁ ◁ (Bicategory.associator l₁ h r₂).hom ≫
            (Bicategory.associator r₁ l₁ (h ≫ r₂)).inv ≫
            adj₁.counit ▷ (h ≫ r₂) ≫ (Bicategory.leftUnitor (h ≫ r₂)).hom) := by
  dsimp only [enrichedMateIso, enrichedHomIso₁, enrichedHomIso₂, homAdjunctionIso,
    Bicategory.precomp, Bicategory.postcomp, Iso.symm_hom, Iso.trans_hom]
  simp only [Iso.eHomCongr_hom, Iso.refl_inv, eHomWhiskerRight_id, id_comp, assoc,
    E.whiskerLeft_post_assoc, E.whiskerLeft_pre_assoc, ← eHomWhiskerLeft_comp,
    Adjunction.postcomp_unit_app, Adjunction.precomp_counit_app]

end MateFormula

omit [SymmetricCategory V] in
private theorem paste_transfer_first {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' T T' Y Y' Z : C} (before : W ⟶ X)
    (fMap : P ⟶ X ⟶[V] T) (fMap' : P ⟶ X' ⟶[V] T')
    (s : X ⟶ X') (t : T ⟶ T') (middle : T' ⟶ Y)
    (gMap : Q ⟶ Y ⟶[V] Y') (after : Y' ⟶ Z)
    (naturality : fMap ≫ eHomWhiskerLeft V X t = fMap' ≫ eHomWhiskerRight V s T') :
    paste before fMap (t ≫ middle) gMap after =
      paste (before ≫ s) fMap' middle gMap after := by
  rw [← paste_post_first, naturality, paste_pre_first]

omit [SymmetricCategory V] in
private theorem paste_transfer_second {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y Y' T T' Z : C} (before : W ⟶ X)
    (fMap : P ⟶ X ⟶[V] X') (middle : X' ⟶ Y)
    (gMap : Q ⟶ Y ⟶[V] T) (gMap' : Q ⟶ Y' ⟶[V] T')
    (s : Y ⟶ Y') (t : T ⟶ T') (after : T' ⟶ Z)
    (naturality : gMap ≫ eHomWhiskerLeft V Y t = gMap' ≫ eHomWhiskerRight V s T') :
    paste before fMap (middle ≫ s) gMap' after =
      paste before fMap middle gMap (t ≫ after) := by
  rw [← paste_pre_second, ← naturality, paste_post_second]

omit [SymmetricCategory V] in
private theorem paste_rebase_first {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' T T' Y Y' Z : C} {before : W ⟶ X}
    {fMap : P ⟶ X ⟶[V] T} {fMap' : P ⟶ X' ⟶[V] T'}
    (s : X ≅ X') (t : T ≅ T') {middle : T ⟶ Y}
    {gMap : Q ⟶ Y ⟶[V] Y'} {after : Y' ⟶ Z}
    (naturality : fMap ≫ eHomWhiskerLeft V X t.hom =
      fMap' ≫ eHomWhiskerRight V s.hom T') :
    paste before fMap middle gMap after =
      paste (before ≫ s.hom) fMap' (t.inv ≫ middle) gMap after := by
  rw [← paste_transfer_first before fMap fMap' s.hom t.hom _ gMap after naturality,
    Iso.hom_inv_id_assoc]

omit [SymmetricCategory V] in
private theorem paste_rebase_second {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {W X X' Y Y' T T' Z : C} {before : W ⟶ X}
    {fMap : P ⟶ X ⟶[V] X'} {middle : X' ⟶ Y}
    {gMap : Q ⟶ Y ⟶[V] T} {gMap' : Q ⟶ Y' ⟶[V] T'}
    (s : Y ≅ Y') (t : T ≅ T') {after : T ⟶ Z}
    (naturality : gMap ≫ eHomWhiskerLeft V Y t.hom =
      gMap' ≫ eHomWhiskerRight V s.hom T') :
    paste before fMap middle gMap after =
      paste before fMap (middle ≫ s.hom) gMap' (t.inv ≫ after) := by
  rw [paste_transfer_second before fMap middle gMap gMap' s.hom t.hom _ naturality,
    Iso.hom_inv_id_assoc]


omit [SymmetricCategory V] in
private theorem prefix_naturality {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {P Q : V} {X X' Y Y' : C} (p : P ⟶ Q)
    {fMap : Q ⟶ X ⟶[V] Y} {gMap : Q ⟶ X' ⟶[V] Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'}
    (naturality : fMap ≫ eHomWhiskerLeft V X t = gMap ≫ eHomWhiskerRight V s Y') :
    (p ≫ fMap) ≫ eHomWhiskerLeft V X t = (p ≫ gMap) ≫ eHomWhiskerRight V s Y' := by
  simpa only [assoc] using congrArg (p ≫ ·) naturality

private theorem whiskerLeft_preserves_naturality {a b c : B} (u : a ⟶ b)
    {P : V} {X X' Y Y' : b ⟶ c}
    {fMap : P ⟶ X ⟶[V] Y} {gMap : P ⟶ X' ⟶[V] Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'}
    (naturality : fMap ≫ eHomWhiskerLeft V X t = gMap ≫ eHomWhiskerRight V s Y') :
    (fMap ≫ (H).whiskerLeft u) ≫ eHomWhiskerLeft V (u ≫ X) (u ◁ t) =
      (gMap ≫ (H).whiskerLeft u) ≫ eHomWhiskerRight V (u ◁ s) (u ≫ Y') := by
  simpa only [assoc, E.whiskerLeft_post, E.whiskerLeft_pre] using
    congrArg (· ≫ (H).whiskerLeft u) naturality

private theorem whiskerRight_preserves_naturality {a b c : B} (u : b ⟶ c)
    {P : V} {X X' Y Y' : a ⟶ b}
    {fMap : P ⟶ X ⟶[V] Y} {gMap : P ⟶ X' ⟶[V] Y'}
    {s : X ⟶ X'} {t : Y ⟶ Y'}
    (naturality : fMap ≫ eHomWhiskerLeft V X t = gMap ≫ eHomWhiskerRight V s Y') :
    (fMap ≫ (H).whiskerRight u) ≫ eHomWhiskerLeft V (X ≫ u) (t ▷ u) =
      (gMap ≫ (H).whiskerRight u) ≫ eHomWhiskerRight V (s ▷ u) (Y' ≫ u) := by
  simpa only [assoc, E.whiskerRight_post, E.whiskerRight_pre] using
    congrArg (· ≫ (H).whiskerRight u) naturality

private theorem paste_interchange {a b c : B} {P Q : V}
    {X X' : a ⟶ b} {Y Y' : b ⟶ c} {W Z : a ⟶ c}
    (before : W ⟶ X ≫ Y) (fMap : P ⟶ X ⟶[V] X') (gMap : Q ⟶ Y ⟶[V] Y')
    (after : X' ≫ Y' ⟶ Z) :
    paste before (fMap ≫ (H).whiskerRight Y) (𝟙 _) (gMap ≫ (H).whiskerLeft X') after =
      (β_ P Q).hom ≫
        paste before (gMap ≫ (H).whiskerLeft X) (𝟙 _) (fMap ≫ (H).whiskerRight Y') after := by
  simp only [paste, eHomWhiskerRight_id, comp_id,
    ← tensorHom_comp_tensorHom_assoc, (H).map_whiskerRight_whiskerLeft_assoc,
    (H).map_whiskerLeft_whiskerRight_assoc]
  rw [BraidedCategory.braiding_naturality_assoc gMap fMap, SymmetricCategory.symmetry_assoc]

section Vertical

variable {a b c d e f : B}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e}
  {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}

/-- The vertical pasting of left-adjoint squares. The second square acts first, so the
domain ordered first-square then second-square is switched by the symmetry. -/
def enrichedLeftSquareVComp :
    ((g₁ ≫ l₂) ⟶[V] (l₁ ≫ h₁)) ⊗ ((g₂ ≫ l₃) ⟶[V] (l₂ ≫ h₂)) ⟶
      (((g₁ ≫ g₂) ≫ l₃) ⟶[V] (l₁ ≫ h₁ ≫ h₂)) :=
  (β_ _ _).hom ≫ paste (Bicategory.associator g₁ g₂ l₃).hom ((H).whiskerLeft g₁)
    (Bicategory.associator g₁ l₂ h₂).inv ((H).whiskerRight h₂)
    (Bicategory.associator l₁ h₁ h₂).hom

/-- The vertical pasting of right-adjoint squares in their input order. -/
def enrichedRightSquareVComp :
    ((r₁ ≫ g₁) ⟶[V] (h₁ ≫ r₂)) ⊗ ((r₂ ≫ g₂) ⟶[V] (h₂ ≫ r₃)) ⟶
      ((r₁ ≫ g₁ ≫ g₂) ⟶[V] ((h₁ ≫ h₂) ≫ r₃)) :=
  paste (Bicategory.associator r₁ g₁ g₂).inv ((H).whiskerRight g₂)
    (Bicategory.associator h₁ r₂ g₂).hom ((H).whiskerLeft h₁)
    (Bicategory.associator h₁ h₂ r₃).inv

/-- Mates commute with vertically pasting squares, with the symmetry on the left-square
pasting accounting for the two input Hom objects appearing in reverse order. -/
theorem enrichedMateIso_vcomp (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) :
    E.enrichedLeftSquareVComp ≫ (E.enrichedMateIso adj₁ adj₃).hom =
      ((E.enrichedMateIso adj₁ adj₂).hom ⊗ₘ (E.enrichedMateIso adj₂ adj₃).hom) ≫
        E.enrichedRightSquareVComp (g₁ := g₁) (g₂ := g₂) (h₁ := h₁) (h₂ := h₂) := by
  simp only [enrichedLeftSquareVComp, enrichedRightSquareVComp, enrichedMateIso_hom, assoc,
    paste_whiskerLeft_assoc, paste_whiskerRight_assoc, paste_pre_assoc, paste_post,
    paste_precompose]
  simp only [E.whiskerLeft_post, E.whiskerLeft_pre_assoc,
    E.whiskerRight_post, E.whiskerRight_pre_assoc]
  simp only [← assoc]
  rw [paste_post_first, paste_pre_first, paste_post_second, paste_pre_second]
  let A := g₁ ≫ l₂
  let A' := l₁ ≫ h₁
  let B := g₂ ≫ l₃
  let B' := l₂ ≫ h₂
  let Q := B ≫ r₃
  let Q' := B' ≫ r₃
  let G := r₁ ≫ g₁
  let K := h₂ ≫ r₃
  let aMap := (H).whiskerLeft r₁ (g := A) (g' := A') ≫ (H).whiskerRight r₂
  let bMap := (H).whiskerRight r₃ (f := B) (f' := B')
  rw [paste_rebase_first
    (whiskerRightIso (Bicategory.associator r₁ A r₂).symm g₂)
    (whiskerRightIso (Bicategory.associator r₁ A' r₂).symm g₂)
    (E.whiskerRight_preserves_naturality g₂ (E.associator_naturality_middle_inv r₁ r₂))]
  have secondRight := prefix_naturality bMap
    (E.associator_naturality_right_inv (h := Q) (h' := Q') h₁ r₂)
  simp only [← assoc] at secondRight
  rw [paste_rebase_second (Bicategory.associator h₁ r₂ Q).symm
    (Bicategory.associator h₁ r₂ Q').symm secondRight]
  rw [paste_rebase_first
    (whiskerLeftIso r₁ (Bicategory.associator g₁ B r₃))
    (whiskerLeftIso r₁ (Bicategory.associator g₁ B' r₃))
    (E.whiskerLeft_preserves_naturality r₁ (E.associator_naturality_middle g₁ r₃))]
  have firstLeft := prefix_naturality bMap
    (E.associator_naturality_right_inv (h := Q) (h' := Q') r₁ g₁)
  simp only [← assoc] at firstLeft
  rw [paste_rebase_first (Bicategory.associator r₁ g₁ Q).symm
    (Bicategory.associator r₁ g₁ Q').symm firstLeft]
  rw [paste_rebase_second
    (whiskerLeftIso r₁ (Bicategory.associator A h₂ r₃))
    (whiskerLeftIso r₁ (Bicategory.associator A' h₂ r₃))
    (E.whiskerLeft_preserves_naturality r₁ (E.associator_naturality_left h₂ r₃))]
  rw [paste_rebase_second (Bicategory.associator r₁ A K).symm
    (Bicategory.associator r₁ A' K).symm (E.associator_naturality_middle_inv r₁ K)]
  let U := r₁ ≫ A
  let U' := r₁ ≫ A'
  let P := U ≫ r₂
  let P' := U' ≫ r₂
  let θ : g₂ ⟶ Q := (Bicategory.rightUnitor g₂).inv ≫ g₂ ◁ adj₃.unit ≫ (α_ g₂ l₃ r₃).inv
  let η : G ⟶ P :=
    r₁ ◁ ((Bicategory.rightUnitor g₁).inv ≫ g₁ ◁ adj₂.unit ≫ (α_ g₁ l₂ r₂).inv) ≫
      (Bicategory.associator r₁ A r₂).inv
  let ε : U' ⟶ h₁ := (α_ r₁ l₁ h₁).inv ≫ adj₁.counit ▷ h₁ ≫ (Bicategory.leftUnitor h₁).hom
  let τ : r₂ ≫ Q' ⟶ K :=
    r₂ ◁ (α_ l₂ h₂ r₃).hom ≫ (α_ r₂ l₂ K).inv ≫ adj₂.counit ▷ K ≫ (Bicategory.leftUnitor K).hom
  let before : (r₁ ≫ g₁ ≫ g₂) ⟶ G ≫ Q := (α_ r₁ g₁ g₂).inv ≫ G ◁ θ
  let after : U' ≫ K ⟶ (h₁ ≫ h₂) ≫ r₃ := ε ▷ K ≫ (α_ h₁ h₂ r₃).inv
  let beforeRight : (r₁ ≫ g₁ ≫ g₂) ⟶ P ≫ g₂ := (α_ r₁ g₁ g₂).inv ≫ η ▷ g₂
  let afterRight : (h₁ ≫ r₂) ≫ Q' ⟶ (h₁ ≫ h₂) ≫ r₃ :=
    (α_ h₁ r₂ Q').hom ≫ h₁ ◁ τ ≫ (α_ h₁ h₂ r₃).inv
  have slideUnit := prefix_naturality aMap (E.whiskerRight_naturality θ)
  have slideCounit := prefix_naturality bMap (E.whiskerLeft_naturality (g := Q) (g' := Q') (ε ▷ r₂))
  have slideMiddleUnit := prefix_naturality bMap (E.whiskerLeft_naturality (g := Q) (g' := Q') η)
  have slideMiddleCounit := prefix_naturality
    ((H).whiskerLeft r₁ (g := A) (g' := A')) (E.whiskerRight_naturality τ)
  have rebaseMiddle := prefix_naturality ((H).whiskerLeft r₁ (g := A) (g' := A'))
    (E.associator_naturality_left r₂ Q')
  simp only [← assoc] at rebaseMiddle
  symm
  calc
    _ = paste beforeRight (aMap ≫ (H).whiskerRight g₂)
          (P' ◁ θ ≫ (ε ▷ r₂) ▷ Q) (bMap ≫ (H).whiskerLeft (h₁ ≫ r₂)) afterRight := by
        rw [Bicategory.whisker_exchange (ε ▷ r₂) θ]
        congr 1 <;>
          dsimp only [beforeRight, afterRight, θ, η, ε, τ, A, A', U, U', Q, Q', B, B', K,
            Iso.symm_hom, Iso.symm_inv] <;>
          (try simp only [Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
            Iso.symm_hom, Iso.symm_inv]) <;>
          bicategory
    _ = paste (beforeRight ≫ P ◁ θ) (aMap ≫ (H).whiskerRight Q)
          (𝟙 _) (bMap ≫ (H).whiskerLeft P') ((ε ▷ r₂) ▷ Q' ≫ afterRight) := by
        rw [paste_transfer_first beforeRight _ _ _ _ _ _ _ slideUnit]
        rw [← paste_transfer_second (beforeRight ≫ P ◁ θ) _ (𝟙 _) _ _ _ _ _ slideCounit]
        rw [id_comp]
    _ = (β_ _ _).hom ≫
          paste (before ≫ η ▷ Q) (bMap ≫ (H).whiskerLeft P) (𝟙 _)
            (aMap ≫ (H).whiskerRight Q') ((ε ▷ r₂) ▷ Q' ≫ afterRight) := by
        rw [E.paste_interchange]
        have hBefore : beforeRight ≫ P ◁ θ = before ≫ η ▷ Q := by
          simp only [beforeRight, before, assoc, Bicategory.whisker_exchange]
        rw [hBefore]
    _ = (β_ _ _).hom ≫
          paste before (bMap ≫ (H).whiskerLeft G) (η ▷ Q')
            (aMap ≫ (H).whiskerRight Q') ((ε ▷ r₂) ▷ Q' ≫ afterRight) := by
        congr 1
        simpa only [comp_id] using
          (paste_transfer_first before _ _ _ _ (𝟙 _) _ _ slideMiddleUnit).symm
    _ = (β_ _ _).hom ≫
          paste before (bMap ≫ (H).whiskerLeft G)
            (η ▷ Q' ≫ (α_ U r₂ Q').hom)
            ((H).whiskerLeft r₁ ≫ (H).whiskerRight (r₂ ≫ Q')) (U' ◁ τ ≫ after) := by
        rw [paste_rebase_second (Bicategory.associator U r₂ Q')
          (Bicategory.associator U' r₂ Q') rebaseMiddle]
        have hAfter : (α_ U' r₂ Q').inv ≫ (ε ▷ r₂) ▷ Q' ≫ afterRight =
            U' ◁ τ ≫ after := by
          calc
            _ = ε ▷ (r₂ ≫ Q') ≫ h₁ ◁ τ ≫ (α_ h₁ h₂ r₃).inv := by
              dsimp only [afterRight]
              bicategory
            _ = _ := by
              dsimp only [after]
              rw [Bicategory.whisker_exchange_assoc]
        rw [hAfter]
    _ = (β_ _ _).hom ≫
          paste before (bMap ≫ (H).whiskerLeft G)
            ((η ▷ Q' ≫ (α_ U r₂ Q').hom) ≫ U ◁ τ)
            ((H).whiskerLeft r₁ ≫ (H).whiskerRight K) after := by
        rw [paste_transfer_second before _ _ _ _ _ _ after slideMiddleCounit]
    _ = _ := by
        congr 1
        congr 1
        · dsimp only [before, θ, G, Q, B, Iso.symm_hom]
          simp only [Bicategory.whiskerLeftIso_hom]
          bicategory
        · refine Eq.trans (b := G ◁ (α_ l₂ h₂ r₃).hom ≫
              G ◁ ((Bicategory.leftUnitor (l₂ ≫ K)).inv ≫ (α_ (𝟙 c) l₂ K).inv ≫
                leftZigzag adj₂.unit adj₂.counit ▷ K ≫ (α_ l₂ (𝟙 d) K).hom ≫
                l₂ ◁ (Bicategory.leftUnitor K).hom) ≫
              (α_ G l₂ K).inv ≫ (α_ r₁ g₁ l₂).hom ▷ K) ?_ ?_
          · dsimp only [η, τ, U, G, A, Q', B', K, leftZigzag]
            bicategory
          · rw [adj₂.left_triangle]
            dsimp only [G, A, Q', B', K, Iso.symm_hom, Iso.symm_inv]
            simp only [Bicategory.whiskerLeftIso_inv, Bicategory.whiskerLeftIso_hom]
            bicategory
        · dsimp only [after, ε, U', A', K, Iso.symm_inv]
          simp only [Bicategory.whiskerLeftIso_inv]
          bicategory

end Vertical

section Horizontal

variable {a b c d e f : B} {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : d ⟶ e} {r₂ : e ⟶ d}
  {l₃ : b ⟶ c} {r₃ : c ⟶ b} {l₄ : e ⟶ f} {r₄ : f ⟶ e}

/-- The horizontal pasting of left-adjoint squares in their input order. -/
def enrichedLeftSquareHComp :
    ((g ≫ l₂) ⟶[V] (l₁ ≫ h)) ⊗ ((h ≫ l₄) ⟶[V] (l₃ ≫ k)) ⟶
      ((g ≫ l₂ ≫ l₄) ⟶[V] ((l₁ ≫ l₃) ≫ k)) :=
  paste (Bicategory.associator g l₂ l₄).inv ((H).whiskerRight l₄)
    (Bicategory.associator l₁ h l₄).hom ((H).whiskerLeft l₁)
    (Bicategory.associator l₁ l₃ k).inv

/-- The horizontal pasting of right-adjoint squares in their input order. -/
def enrichedRightSquareHComp :
    ((r₁ ≫ g) ⟶[V] (h ≫ r₂)) ⊗ ((r₃ ≫ h) ⟶[V] (k ≫ r₄)) ⟶
      (((r₃ ≫ r₁) ≫ g) ⟶[V] (k ≫ r₄ ≫ r₂)) :=
  paste (Bicategory.associator r₃ r₁ g).hom ((H).whiskerLeft r₃)
    (Bicategory.associator r₃ h r₂).inv ((H).whiskerRight r₂)
    (Bicategory.associator k r₄ r₂).hom


/-- Mates commute with horizontally pasting squares, on the tensor product of their
entire Hom objects. -/
theorem enrichedMateIso_hcomp (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄) :
    E.enrichedLeftSquareHComp ≫ (E.enrichedMateIso (adj₁.comp adj₃) (adj₂.comp adj₄)).hom =
      ((E.enrichedMateIso adj₁ adj₂).hom ⊗ₘ (E.enrichedMateIso adj₃ adj₄).hom) ≫
        E.enrichedRightSquareHComp (g := g) (h := h) (k := k) := by
  simp only [enrichedLeftSquareHComp, enrichedRightSquareHComp, enrichedMateIso_hom, assoc,
    paste_whiskerLeft_assoc, paste_whiskerRight_assoc, paste_pre_assoc, paste_post,
    paste_precompose]
  simp only [E.whiskerLeft_post, E.whiskerLeft_pre_assoc,
    E.whiskerRight_post, E.whiskerRight_pre_assoc]
  simp only [← assoc]
  rw [paste_post_first, paste_pre_first, paste_post_second, paste_pre_second]
  let L := r₃ ≫ r₁
  let R := r₄ ≫ r₂
  rw [paste_rebase_first
    (whiskerLeftIso L (Bicategory.associator (g ≫ l₂) l₄ R))
    (whiskerLeftIso L (Bicategory.associator (l₁ ≫ h) l₄ R))
    (E.whiskerLeft_preserves_naturality L
      (E.associator_naturality_left (f := g ≫ l₂) (f' := l₁ ≫ h) l₄ R))]
  rw [paste_rebase_first
    (Bicategory.associator L (g ≫ l₂) (l₄ ≫ R)).symm
    (Bicategory.associator L (l₁ ≫ h) (l₄ ≫ R)).symm
    (E.associator_naturality_middle_inv L (l₄ ≫ R))]
  have firstRight := prefix_naturality ((H).whiskerRight r₂ (f := g ≫ l₂) (f' := l₁ ≫ h))
    (E.associator_naturality_right_inv (h := (g ≫ l₂) ≫ r₂) (h' := (l₁ ≫ h) ≫ r₂) r₃ r₁)
  simp only [← assoc] at firstRight
  rw [paste_rebase_first
    (Bicategory.associator r₃ r₁ ((g ≫ l₂) ≫ r₂)).symm
    (Bicategory.associator r₃ r₁ ((l₁ ≫ h) ≫ r₂)).symm firstRight]
  rw [paste_rebase_first
    (Bicategory.associator L (g ≫ l₂) r₂).symm (Bicategory.associator L (l₁ ≫ h) r₂).symm
    (E.associator_naturality_middle_inv L r₂)]
  have secondLeft := prefix_naturality ((H).whiskerLeft l₁ (g := h ≫ l₄) (g' := l₃ ≫ k))
    (E.associator_naturality_middle_inv L R)
  simp only [← assoc] at secondLeft
  rw [paste_rebase_second
    (Bicategory.associator L (l₁ ≫ h ≫ l₄) R).symm
    (Bicategory.associator L (l₁ ≫ l₃ ≫ k) R).symm secondLeft]
  rw [paste_rebase_second
    (whiskerRightIso (Bicategory.associator L l₁ (h ≫ l₄)).symm R)
    (whiskerRightIso (Bicategory.associator L l₁ (l₃ ≫ k)).symm R)
    (E.whiskerRight_preserves_naturality R (E.associator_naturality_right_inv L l₁))]
  rw [paste_rebase_second
    (whiskerRightIso (Bicategory.associator r₃ (h ≫ l₄) r₄).symm r₂)
    (whiskerRightIso (Bicategory.associator r₃ (l₃ ≫ k) r₄).symm r₂)
    (E.whiskerRight_preserves_naturality r₂ (E.associator_naturality_middle_inv r₃ r₄))]
  have secondRight := prefix_naturality ((H).whiskerLeft r₃ (g := h ≫ l₄) (g' := l₃ ≫ k))
    (E.associator_naturality_left r₄ r₂)
  simp only [← assoc] at secondRight
  rw [paste_rebase_second
    (Bicategory.associator (r₃ ≫ h ≫ l₄) r₄ r₂)
    (Bicategory.associator (r₃ ≫ l₃ ≫ k) r₄ r₂) secondRight]
  let η : r₂ ⟶ l₄ ≫ R :=
    (Bicategory.leftUnitor r₂).inv ≫ adj₄.unit ▷ r₂ ≫ (Bicategory.associator l₄ r₄ r₂).hom
  let ε : L ≫ l₁ ⟶ r₃ :=
    (Bicategory.associator r₃ r₁ l₁).hom ≫ r₃ ◁ adj₁.counit ≫ (Bicategory.rightUnitor r₃).hom
  let before : (L ≫ g) ⟶ (L ≫ g ≫ l₂) ≫ r₂ :=
    (Bicategory.rightUnitor (L ≫ g)).inv ≫ (L ≫ g) ◁ adj₂.unit ≫
      (Bicategory.associator (L ≫ g) l₂ r₂).inv ≫ (Bicategory.associator L g l₂).hom ▷ r₂
  let middle : ((L ≫ l₁ ≫ h) ≫ (l₄ ≫ R)) ⟶ (((L ≫ l₁) ≫ h ≫ l₄) ≫ R) :=
    (Bicategory.associator L l₁ h).inv ▷ (l₄ ≫ R) ≫
      (Bicategory.associator ((L ≫ l₁) ≫ h) l₄ R).inv ≫
      (Bicategory.associator (L ≫ l₁) h l₄).hom ▷ R
  let after : (r₃ ≫ l₃ ≫ k) ≫ R ⟶ k ≫ R :=
    (Bicategory.associator r₃ l₃ k).inv ▷ R ≫
      adj₃.counit ▷ k ▷ R ≫ (Bicategory.leftUnitor k).hom ▷ R
  have slideUnit := prefix_naturality ((H).whiskerLeft L (g := g ≫ l₂) (g' := l₁ ≫ h))
    (E.whiskerRight_naturality η)
  have slideCounit := E.whiskerRight_preserves_naturality R
    (E.whiskerLeft_naturality (g := h ≫ l₄) (g' := l₃ ≫ k) ε)
  calc
    _ = paste (before ≫ (L ≫ g ≫ l₂) ◁ η) ((H).whiskerLeft L ≫ (H).whiskerRight (l₄ ≫ R))
          middle ((H).whiskerLeft (L ≫ l₁) ≫ (H).whiskerRight R)
          (ε ▷ (l₃ ≫ k) ▷ R ≫ after) := by
        congr 1 <;>
          dsimp only [L, R, before, middle, after, η, ε, Adjunction.comp, Iso.symm_hom,
            Iso.symm_inv] <;>
          simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
            Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
            Iso.symm_hom, Iso.symm_inv, Adjunction.compUnit_eq, Adjunction.compCounit_eq] <;>
          bicategory
    _ = paste before ((H).whiskerLeft L ≫ (H).whiskerRight r₂)
          (((L ≫ l₁ ≫ h) ◁ η ≫ middle) ≫ ε ▷ (h ≫ l₄) ▷ R)
          ((H).whiskerLeft r₃ ≫ (H).whiskerRight R) after := by
        rw [← paste_transfer_first before _ _ _ _ middle _ _ slideUnit,
          ← paste_transfer_second before _ _ _ _ _ _ after slideCounit]
    _ = _ := by
        congr 1
        · dsimp only [L, R, before, Iso.symm_hom]
          bicategory
        · calc
            _ = (Bicategory.associator L l₁ h).inv ▷ r₂ ≫
                (((L ≫ l₁) ≫ h) ◁ η ≫ (ε ▷ h) ▷ (l₄ ≫ R)) ≫
                (Bicategory.associator (r₃ ≫ h) l₄ R).inv ≫
                (Bicategory.associator r₃ h l₄).hom ▷ R := by
                dsimp only [middle]
                bicategory
            _ = (Bicategory.associator L l₁ h).inv ▷ r₂ ≫
                (((ε ▷ h) ▷ r₂) ≫ (r₃ ≫ h) ◁ η) ≫
                (Bicategory.associator (r₃ ≫ h) l₄ R).inv ≫
                (Bicategory.associator r₃ h l₄).hom ▷ R := by
                rw [Bicategory.whisker_exchange]
            _ = _ := by
                dsimp only [L, R, η, ε, Iso.symm_inv, Iso.symm_hom]
                simp only [Bicategory.whiskerRightIso_hom, Iso.symm_hom]
                bicategory
        · dsimp only [L, R, after, Iso.symm_hom]
          simp only [Bicategory.whiskerRightIso_inv, Iso.symm_inv]
          bicategory

end Horizontal

end Pasting

private theorem whiskerLeft_id_eq {a b : B} {f g : a ⟶ b} :
    (H).whiskerLeft (𝟙 a) =
      eHomWhiskerRight V (Bicategory.leftUnitor f).hom g ≫
        eHomWhiskerLeft V (𝟙 a ≫ f) (Bicategory.leftUnitor g).inv := by
  rw [← E.leftUnitor_naturality, assoc, ← eHomWhiskerLeft_comp, Iso.hom_inv_id,
    eHomWhiskerLeft_id, comp_id]

private theorem whiskerRight_id_eq {a b : B} {f g : a ⟶ b} :
    (H).whiskerRight (𝟙 b) =
      eHomWhiskerRight V (Bicategory.rightUnitor f).hom g ≫
        eHomWhiskerLeft V (f ≫ 𝟙 b) (Bicategory.rightUnitor g).inv := by
  rw [← E.rightUnitor_naturality, assoc, ← eHomWhiskerLeft_comp, Iso.hom_inv_id,
    eHomWhiskerLeft_id, comp_id]

/-- For two identity adjunctions, mates transport along the native unitors. -/
theorem enrichedMateIso_id_adjunctions {a b : B} {g h : a ⟶ b} :
    (E.enrichedMateIso (Adjunction.id a) (Adjunction.id b) (g := g) (h := h)).hom =
      (Iso.eHomCongr V
        (Bicategory.rightUnitor g ≪≫ (Bicategory.leftUnitor g).symm)
        (Bicategory.leftUnitor h ≪≫ (Bicategory.rightUnitor h).symm)).hom := by
  rw [E.enrichedMateIso_hom, E.whiskerRight_id_eq, E.whiskerLeft_id_eq]
  simp only [Iso.eHomCongr_hom, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, assoc]
  repeat rw [eHom_whisker_exchange_assoc]
  repeat rw [← eHomWhiskerRight_comp_assoc]
  repeat first | rw [← eHomWhiskerLeft_comp_assoc] | rw [← eHomWhiskerLeft_comp]
  congr 1 <;> congr 1 <;> dsimp only [Adjunction.id] <;> bicategory

section Conjugation

variable {a b : B} {l₁ l₂ l₃ : a ⟶ b} {r₁ r₂ r₃ : b ⟶ a}
  (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

omit [SymmetricCategory V] in
private def leftSquareIso (l l' : a ⟶ b) :
    ((𝟙 a ≫ l) ⟶[V] (l' ≫ 𝟙 b)) ≅ (l ⟶[V] l') :=
  Iso.eHomCongr V (Bicategory.leftUnitor l) (Bicategory.rightUnitor l')

omit [SymmetricCategory V] in
private def rightSquareIso (r r' : b ⟶ a) :
    ((r ≫ 𝟙 a) ⟶[V] (𝟙 b ≫ r')) ≅ (r ⟶[V] r') :=
  Iso.eHomCongr V (Bicategory.rightUnitor r) (Bicategory.leftUnitor r')

/-- Conjugation of 2-cells lifts to an isomorphism of their entire Hom objects. -/
def enrichedConjugateIso : (l₂ ⟶[V] l₁) ≅ (r₁ ⟶[V] r₂) :=
  (leftSquareIso l₂ l₁).symm ≪≫ E.enrichedMateIso adj₁ adj₂ ≪≫ rightSquareIso r₁ r₂

/-- Conjugation is the mate map between the native unitors on its two identity edges. -/
theorem enrichedConjugateIso_hom :
    (E.enrichedConjugateIso adj₁ adj₂).hom =
      (Iso.eHomCongr V (Bicategory.leftUnitor l₂) (Bicategory.rightUnitor l₁)).inv ≫
        (E.enrichedMateIso adj₁ adj₂).hom ≫
        (Iso.eHomCongr V (Bicategory.rightUnitor r₁) (Bicategory.leftUnitor r₂)).hom := by
  simp only [enrichedConjugateIso, leftSquareIso, rightSquareIso, Iso.trans_hom,
    Iso.symm_hom]

/-- The enriched conjugation recovers ordinary conjugation on points. -/
@[reassoc]
theorem enrichedConjugateIso_hom_points (γ : l₂ ⟶ l₁) :
    eHomEquiv V γ ≫ (E.enrichedConjugateIso adj₁ adj₂).hom =
      eHomEquiv V (conjugateEquiv adj₁ adj₂ γ) := by
  simp only [enrichedConjugateIso, leftSquareIso, rightSquareIso, Iso.trans_hom,
    Iso.symm_hom, eHomEquiv_congr_inv_assoc, E.enrichedMateIso_hom_points_assoc,
    eHomEquiv_congr, conjugateEquiv_apply]

/-- The inverse enriched conjugation recovers inverse ordinary conjugation on points. -/
@[reassoc]
theorem enrichedConjugateIso_inv_points (γ : r₁ ⟶ r₂) :
    eHomEquiv V γ ≫ (E.enrichedConjugateIso adj₁ adj₂).inv =
      eHomEquiv V ((conjugateEquiv adj₁ adj₂).symm γ) := by
  simp only [enrichedConjugateIso, leftSquareIso, rightSquareIso, Iso.trans_inv, assoc,
    Iso.symm_inv, eHomEquiv_congr_inv_assoc, E.enrichedMateIso_inv_points_assoc,
    eHomEquiv_congr, conjugateEquiv_symm_apply]

/-- Enriched conjugation preserves the identity point. -/
@[reassoc]
theorem enrichedConjugateIso_id :
    eId V l₁ ≫ (E.enrichedConjugateIso adj₁ adj₁).hom = eId V r₁ := by
  rw [← eHomEquiv_id, E.enrichedConjugateIso_hom_points, conjugateEquiv_id, eHomEquiv_id]

private def leftDoubleSquareIso (l l' : a ⟶ b) :
    ((((𝟙 a ≫ 𝟙 a) ≫ l) ⟶[V] (l' ≫ 𝟙 b ≫ 𝟙 b))) ≅
      ((𝟙 a ≫ l) ⟶[V] (l' ≫ 𝟙 b)) :=
  Iso.eHomCongr V (whiskerRightIso (Bicategory.leftUnitor (𝟙 a)) l)
    (whiskerLeftIso l' (Bicategory.leftUnitor (𝟙 b)))

private def rightDoubleSquareIso (r r' : b ⟶ a) :
    ((r ≫ 𝟙 a ≫ 𝟙 a) ⟶[V] ((𝟙 b ≫ 𝟙 b) ≫ r')) ≅
      ((r ≫ 𝟙 a) ⟶[V] (𝟙 b ≫ r')) :=
  Iso.eHomCongr V (whiskerLeftIso r (Bicategory.leftUnitor (𝟙 a)))
    (whiskerRightIso (Bicategory.leftUnitor (𝟙 b)) r')

private theorem enrichedMateIso_doubleIdentity :
    (leftDoubleSquareIso (V := V) l₂ l₁).hom ≫
        (E.enrichedMateIso adj₁ adj₂ (g := 𝟙 a) (h := 𝟙 b)).hom =
      (E.enrichedMateIso adj₁ adj₂ (g := 𝟙 a ≫ 𝟙 a) (h := 𝟙 b ≫ 𝟙 b)).hom ≫
        (rightDoubleSquareIso r₁ r₂).hom := by
  simp only [leftDoubleSquareIso, rightDoubleSquareIso, Iso.eHomCongr_hom,
    E.enrichedMateIso_hom, assoc, E.whiskerRight_post_assoc, E.whiskerRight_pre_assoc,
    E.whiskerLeft_post_assoc, E.whiskerLeft_pre_assoc]
  repeat rw [eHom_whisker_exchange_assoc]
  repeat rw [← eHomWhiskerRight_comp_assoc]
  rw [← eHomWhiskerLeft_comp, ← eHomWhiskerLeft_comp]
  congr 1
  congr 1
  congr 1 <;> congr 1 <;>
    simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv] <;>
    bicategory

omit [SymmetricCategory V] in
private theorem paste_whiskerRight_inputs {C : Type v} [Category.{w} C] [EnrichedOrdinaryCategory V C]
    {W U X X' T Y Y' Z : C}
    (first : W ⟶ U) (f : U ⟶ X) (middle : X' ⟶ T) (g : T ⟶ Y) (last : Y' ⟶ Z) :
    paste first (eHomWhiskerRight V f X') middle (eHomWhiskerRight V g Y') last =
      paste (first ≫ f) (𝟙 _) (middle ≫ g) (𝟙 _) last := by
  simpa only [id_comp] using
    (show paste first (𝟙 _ ≫ eHomWhiskerRight V f X') middle
        (𝟙 _ ≫ eHomWhiskerRight V g Y') last = _ by rw [paste_pre_first, paste_pre_second])

private theorem leftSquareIso_vcomp :
    ((leftSquareIso (V := V) l₂ l₁).inv ⊗ₘ (leftSquareIso l₃ l₂).inv) ≫
        E.enrichedLeftSquareVComp ≫ (leftDoubleSquareIso l₃ l₁).hom ≫ (leftSquareIso l₃ l₁).hom =
      (β_ _ _).hom ≫ eComp V l₃ l₂ l₁ := by
  simp only [enrichedLeftSquareVComp, BraidedCategory.braiding_naturality_assoc,
    leftSquareIso, leftDoubleSquareIso, Iso.eHomCongr_hom, Iso.eHomCongr_inv, assoc,
    paste_pre_assoc, paste_post_assoc, paste_post]
  rw [E.whiskerLeft_id_eq, E.whiskerRight_id_eq, paste_precompose]
  simp only [assoc, eHom_whisker_exchange_assoc, ← eHomWhiskerRight_comp_assoc]
  simp only [← assoc]
  rw [paste_post_first, paste_post_first, paste_post_second, paste_post_second, paste_whiskerRight_inputs]
  congr 1
  calc
    _ = paste (𝟙 l₃) (𝟙 (l₃ ⟶[V] l₂)) (𝟙 l₂) (𝟙 (l₂ ⟶[V] l₁)) (𝟙 l₁) := by
      congr 1
      · simp only [Bicategory.whiskerRightIso_inv]
        bicategory
      · bicategory
      · simp only [Bicategory.whiskerLeftIso_hom]
        bicategory
    _ = _ := by
      simp only [paste, eHomWhiskerRight_id, eHomWhiskerLeft_id, comp_id, tensorHom_id,
        MonoidalCategory.id_whiskerRight, id_comp]

private theorem rightSquareIso_vcomp :
    ((rightSquareIso (V := V) r₁ r₂).inv ⊗ₘ (rightSquareIso r₂ r₃).inv) ≫
        E.enrichedRightSquareVComp ≫ (rightDoubleSquareIso r₁ r₃).hom ≫ (rightSquareIso r₁ r₃).hom =
      eComp V r₁ r₂ r₃ := by
  simp only [enrichedRightSquareVComp, rightSquareIso, rightDoubleSquareIso,
    Iso.eHomCongr_hom, Iso.eHomCongr_inv, assoc, paste_pre_assoc, paste_post_assoc, paste_post]
  rw [E.whiskerRight_id_eq, E.whiskerLeft_id_eq, paste_precompose]
  simp only [assoc, eHom_whisker_exchange_assoc, ← eHomWhiskerRight_comp_assoc]
  simp only [← assoc]
  rw [paste_post_first, paste_post_first, paste_post_second, paste_post_second, paste_whiskerRight_inputs]
  calc
    _ = paste (𝟙 r₁) (𝟙 (r₁ ⟶[V] r₂)) (𝟙 r₂) (𝟙 (r₂ ⟶[V] r₃)) (𝟙 r₃) := by
      congr 1
      · simp only [Bicategory.whiskerLeftIso_inv]
        bicategory
      · bicategory
      · simp only [Bicategory.whiskerRightIso_hom]
        bicategory
    _ = _ := by
      simp only [paste, eHomWhiskerRight_id, eHomWhiskerLeft_id, comp_id, tensorHom_id,
        MonoidalCategory.id_whiskerRight, id_comp]

/-- Conjugation reverses composition on the tensor product of the entire Hom objects. -/
theorem enrichedConjugateIso_comp :
    ((E.enrichedConjugateIso adj₁ adj₂).hom ⊗ₘ (E.enrichedConjugateIso adj₂ adj₃).hom) ≫
        eComp V r₁ r₂ r₃ =
      (β_ _ _).hom ≫ eComp V l₃ l₂ l₁ ≫ (E.enrichedConjugateIso adj₁ adj₃).hom := by
  rw [← E.rightSquareIso_vcomp, ← reassoc_of% (E.leftSquareIso_vcomp (l₂ := l₂))]
  simp only [enrichedConjugateIso, Iso.trans_hom, Iso.symm_hom]
  simp only [← tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_assoc]
  rw [tensorHom_comp_tensorHom_assoc (rightSquareIso r₁ r₂).hom (rightSquareIso r₂ r₃).hom,
    Iso.hom_inv_id, Iso.hom_inv_id, tensorHom_id, MonoidalCategory.id_whiskerRight, id_comp]
  rw [reassoc_of% (E.enrichedMateIso_doubleIdentity adj₁ adj₃)]
  rw [← reassoc_of% (E.enrichedMateIso_vcomp adj₁ adj₂ adj₃)]

end Conjugation

end EnrichedMateData

end CategoryTheory.Bicategory
