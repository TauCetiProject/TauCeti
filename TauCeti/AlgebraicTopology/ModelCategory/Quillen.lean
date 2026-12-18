/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Quillen functors and Quillen adjunctions

A left Quillen functor preserves cofibrations and trivial cofibrations, while a right Quillen
functor preserves fibrations and trivial fibrations. An adjunction is Quillen when its left
adjoint is left Quillen. The two weak factorization systems of a model category, together with
the lifting-property formulation of adjunction, give the equivalent characterizations by the
right adjoint and by preservation of only cofibrations and fibrations. Identity and composite
Quillen adjunctions are Quillen, they remain Quillen after taking opposites, slices, and pushout or
composition between undercategories.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.3.7 and Remark 2.3.8.
* M. Hovey, *Model categories*, Definition 1.3.1 and Lemma 1.3.4.
-/

public section

open CategoryTheory MorphismProperty

universe v v' u u'

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- A left Quillen functor preserves cofibrations and trivial cofibrations. -/
class IsLeftQuillen (F : C ⥤ D) : Prop where
  cofibrations_le : cofibrations C ≤ (cofibrations D).inverseImage F
  trivialCofibrations_le : trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F

/-- A right Quillen functor preserves fibrations and trivial fibrations. -/
class IsRightQuillen (G : D ⥤ C) : Prop where
  fibrations_le : fibrations D ≤ (fibrations C).inverseImage G
  trivialFibrations_le : trivialFibrations D ≤ (trivialFibrations C).inverseImage G

namespace IsLeftQuillen

variable (F : C ⥤ D)

/-- Construct a left Quillen functor from its two preservation properties on morphisms. -/
lemma of (h₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (F.map f))
    (h₂ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      trivialCofibrations C f → trivialCofibrations D (F.map f)) : IsLeftQuillen F where
  cofibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₁ _ hf)
  trivialCofibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₂ _ hf)

/-- A left Quillen functor sends a cofibration to a cofibration. -/
lemma map_cofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y) [Cofibration f] :
    Cofibration (F.map f) := by
  rw [cofibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsLeftQuillen.cofibrations_le _ (mem_cofibrations f))

/-- A left Quillen functor sends a trivial cofibration to a trivial cofibration. -/
lemma map_trivialCofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y)
    (hf : trivialCofibrations C f) : trivialCofibrations D (F.map f) :=
  (MorphismProperty.inverseImage_iff _ _ _).1 (IsLeftQuillen.trivialCofibrations_le _ hf)

end IsLeftQuillen

namespace IsRightQuillen

variable (G : D ⥤ C)

/-- Construct a right Quillen functor from its two preservation properties on morphisms. -/
lemma of (h₁ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), fibrations D f → fibrations C (G.map f))
    (h₂ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y),
      trivialFibrations D f → trivialFibrations C (G.map f)) : IsRightQuillen G where
  fibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₁ _ hf)
  trivialFibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₂ _ hf)

/-- A right Quillen functor sends a fibration to a fibration. -/
lemma map_fibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y) [Fibration f] :
    Fibration (G.map f) := by
  rw [fibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsRightQuillen.fibrations_le _ (mem_fibrations f))

/-- A right Quillen functor sends a trivial fibration to a trivial fibration. -/
lemma map_trivialFibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y)
    (hf : trivialFibrations D f) : trivialFibrations C (G.map f) :=
  (MorphismProperty.inverseImage_iff _ _ _).1 (IsRightQuillen.trivialFibrations_le _ hf)

end IsRightQuillen

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- For an adjunction between model categories, preservation of cofibrations by the left adjoint
is equivalent to preservation of trivial fibrations by the right adjoint. -/
lemma cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage :
    cofibrations C ≤ (cofibrations D).inverseImage F ↔
      trivialFibrations D ≤ (trivialFibrations C).inverseImage G := by
  constructor
  · intro hF X Y p hp
    simp only [MorphismProperty.inverseImage_iff]
    rw [← cofibrations_rlp]
    intro A B i hi
    exact (adj.hasLiftingProperty_iff i p).1
      (hasLiftingProperty_of_wfs _ _ (hF _ hi) hp)
  · intro hG A B i hi
    simp only [MorphismProperty.inverseImage_iff]
    rw [← trivialFibrations_llp]
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2
      (hasLiftingProperty_of_wfs _ _ hi (hG _ hp))

/-- For an adjunction between model categories, preservation of trivial cofibrations by the left
adjoint is equivalent to preservation of fibrations by the right adjoint. -/
lemma trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F ↔
      fibrations D ≤ (fibrations C).inverseImage G := by
  constructor
  · intro hF X Y p hp
    simp only [MorphismProperty.inverseImage_iff]
    rw [← trivialCofibrations_rlp]
    intro A B i hi
    exact (adj.hasLiftingProperty_iff i p).1
      (hasLiftingProperty_of_wfs _ _ (hF _ hi) hp)
  · intro hG A B i hi
    simp only [MorphismProperty.inverseImage_iff]
    rw [← fibrations_llp]
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2
      (hasLiftingProperty_of_wfs _ _ hi (hG _ hp))

end CategoryTheory.Adjunction

namespace HomotopicalAlgebra

open CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- In an adjunction the left adjoint is left Quillen exactly when the right adjoint is right
Quillen. -/
theorem isLeftQuillen_iff_isRightQuillen {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsLeftQuillen F ↔ IsRightQuillen G := by
  constructor
  · rintro ⟨hc, htc⟩
    exact ⟨(adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1 htc,
      (adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).1 hc⟩
  · rintro ⟨hf, htf⟩
    exact ⟨(adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).2 htf,
      (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).2 hf⟩

/-- An adjunction has a left Quillen left adjoint exactly when the left adjoint preserves
cofibrations and the right adjoint preserves fibrations. -/
theorem isLeftQuillen_iff_cofibrations_le_and_fibrations_le {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) : IsLeftQuillen F ↔
      cofibrations C ≤ (cofibrations D).inverseImage F ∧
        fibrations D ≤ (fibrations C).inverseImage G := by
  constructor
  · intro h
    exact ⟨h.cofibrations_le,
      (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1
        h.trivialCofibrations_le⟩
  · rintro ⟨hc, hf⟩
    exact ⟨hc, (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).2 hf⟩

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- An adjunction between model categories is Quillen when its left adjoint is left Quillen. -/
class IsQuillen (adj : F ⊣ G) : Prop where
  isLeftQuillen : IsLeftQuillen F

instance instIsQuillen (adj : F ⊣ G) [IsLeftQuillen F] : adj.IsQuillen where
  isLeftQuillen := inferInstance

/-- A Quillen adjunction has a left Quillen left adjoint. -/
lemma isLeftQuillen (adj : F ⊣ G) [adj.IsQuillen] : IsLeftQuillen F :=
  IsQuillen.isLeftQuillen adj

/-- A Quillen adjunction has a right Quillen right adjoint. -/
lemma isRightQuillen (adj : F ⊣ G) [adj.IsQuillen] : IsRightQuillen G :=
  (HomotopicalAlgebra.isLeftQuillen_iff_isRightQuillen adj).1 adj.isLeftQuillen

/-- An adjunction is Quillen exactly when its left adjoint is left Quillen. -/
lemma isQuillen_iff_isLeftQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ IsLeftQuillen F :=
  ⟨fun h ↦ h.isLeftQuillen, IsQuillen.mk⟩

/-- An adjunction is Quillen exactly when its right adjoint is right Quillen. -/
lemma isQuillen_iff_isRightQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ IsRightQuillen G :=
  adj.isQuillen_iff_isLeftQuillen.trans
    (HomotopicalAlgebra.isLeftQuillen_iff_isRightQuillen adj)

/-- An adjunction is Quillen exactly when its left adjoint preserves cofibrations and its right
adjoint preserves fibrations. -/
lemma isQuillen_iff_cofibrations_le_and_fibrations_le (adj : F ⊣ G) : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      fibrations D ≤ (fibrations C).inverseImage G :=
  adj.isQuillen_iff_isLeftQuillen.trans
    (HomotopicalAlgebra.isLeftQuillen_iff_cofibrations_le_and_fibrations_le adj)

end CategoryTheory.Adjunction

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- The identity functor and identity adjunction on any model category are Quillen. -/
example : IsLeftQuillen (𝟭 C) ∧ IsRightQuillen (𝟭 C) ∧
    (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillen := by
  have h : IsLeftQuillen (𝟭 C) :=
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }
  have hQ : (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillen :=
    (CategoryTheory.Adjunction.isQuillen_iff_isLeftQuillen _).2 h
  exact ⟨h, (isLeftQuillen_iff_isRightQuillen CategoryTheory.Adjunction.id).1 h, hQ⟩

end HomotopicalAlgebra

/-! ## Identity, composite and opposite -/

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {E : Type u''} [Category.{v''} E] [ModelCategory E]

/-- The identity adjunction on a model category is a Quillen adjunction. -/
lemma isQuillen_id (C : Type u) [Category.{v} C] [ModelCategory C] :
    (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillen := by
  apply (CategoryTheory.Adjunction.isQuillen_iff_isLeftQuillen _).2
  exact
    { cofibrations_le := by simp
      trivialCofibrations_le := by simp }

/-- The composite of two Quillen adjunctions is a Quillen adjunction. -/
lemma IsQuillen.comp {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {adj₁ : F ⊣ G} {adj₂ : H ⊣ I} (h₁ : adj₁.IsQuillen) (h₂ : adj₂.IsQuillen) :
    (adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G).IsQuillen := by
  have hF : IsLeftQuillen F := (adj₁.isQuillen_iff_isLeftQuillen).1 h₁
  have hH : IsLeftQuillen H := (adj₂.isQuillen_iff_isLeftQuillen).1 h₂
  apply ((adj₁.comp adj₂).isQuillen_iff_isLeftQuillen).2
  exact
    { cofibrations_le := fun _ _ _ hf ↦ hH.cofibrations_le _ (hF.cofibrations_le _ hf)
      trivialCofibrations_le := fun _ _ _ hf ↦
        hH.trivialCofibrations_le _ (hF.trivialCofibrations_le _ hf) }

/-- The opposite of a Quillen adjunction is a Quillen adjunction. -/
lemma IsQuillen.op {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G}
    (h : adj.IsQuillen) : (adj.op : G.op ⊣ F.op).IsQuillen := by
  have hG : IsRightQuillen G := (adj.isQuillen_iff_isRightQuillen).1 h
  apply (adj.op.isQuillen_iff_isLeftQuillen).2
  -- The canonical opposite model structures make these goals definitionally the preservation
  -- of fibrations and trivial fibrations by `G`, after unfolding `Functor.op` on morphisms.
  exact
    { cofibrations_le := fun _ _ _ hf ↦ hG.fibrations_le _ hf
      trivialCofibrations_le := fun _ _ _ hf ↦ hG.trivialFibrations_le _ hf }

end CategoryTheory.Adjunction

/-! ## Quillen adjunctions on slice categories -/

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]

/-- Postcomposition by a left Quillen functor is left Quillen on over categories. -/
lemma IsLeftQuillen.overPost {F : C ⥤ D} (hF : IsLeftQuillen F) (X : C) :
    IsLeftQuillen (Over.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    exact hF.cofibrations_le f.left hf
  · intro A B f hf
    exact hF.trivialCofibrations_le f.left hf

/-- Postcomposition by a left Quillen functor is left Quillen on under categories. -/
lemma IsLeftQuillen.underPost {F : C ⥤ D} (hF : IsLeftQuillen F) (X : C) :
    IsLeftQuillen (Under.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    exact hF.cofibrations_le f.right hf
  · intro A B f hf
    exact hF.trivialCofibrations_le f.right hf

/-- Postcomposition by a right Quillen functor is right Quillen on over categories. -/
lemma IsRightQuillen.overPost {G : D ⥤ C} (hG : IsRightQuillen G) (Y : D) :
    IsRightQuillen (Over.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    exact hG.fibrations_le f.left hf
  · intro A B f hf
    exact hG.trivialFibrations_le f.left hf

/-- Postcomposition by a right Quillen functor is right Quillen on under categories. -/
lemma IsRightQuillen.underPost {G : D ⥤ C} (hG : IsRightQuillen G) (Y : D) :
    IsRightQuillen (Under.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    exact hG.fibrations_le f.right hf
  · intro A B f hf
    exact hG.trivialFibrations_le f.right hf

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- The over-category adjunction induced at `Y : D` by a Quillen adjunction.
Its left adjoint sends `f : A ⟶ G.obj Y` to
`F.map f ≫ adj.counit.app Y`; its right adjoint is `Over.post G`. -/
lemma isQuillen_overPostAdjunctionRight (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Over.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  rw [isQuillen_iff_isRightQuillen]
  exact adj.isRightQuillen.overPost Y

/-- The under-category adjunction induced at `X : C` by a Quillen adjunction.
Its left adjoint is `Under.post F`; its right adjoint sends `g : F.obj X ⟶ B` to
`adj.unit.app X ≫ G.map g`. -/
lemma isQuillen_underPostAdjunctionLeft (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Under.postAdjunctionLeft (Y := X) adj).IsQuillen := by
  rw [isQuillen_iff_isLeftQuillen]
  exact adj.isLeftQuillen.underPost X

end CategoryTheory.Adjunction

namespace CategoryTheory.Under

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- Changing the base of an under category by precomposition preserves fibrations and
trivial fibrations. -/
lemma isRightQuillen_map {X X' : C} (x : X ⟶ X') :
    IsRightQuillen (Under.map x) := by
  apply IsRightQuillen.of
  -- Both fields hold definitionally: `Under.map` is the identity on underlying right
  -- morphisms, and both properties on an under category are defined on those morphisms.
  · intro A B f hf
    exact hf
  · intro A B f hf
    exact hf

/-- For every morphism `x : X ⟶ X'` in a model category, pushout along `x` and
precomposition with `x` form a Quillen adjunction between `Under X` and `Under X'`. -/
lemma isQuillen_mapPushoutAdj {X X' : C} (x : X ⟶ X') :
    (Under.mapPushoutAdj x).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  exact isRightQuillen_map x

end CategoryTheory.Under
