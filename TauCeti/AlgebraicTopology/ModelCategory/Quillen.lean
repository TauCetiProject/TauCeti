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
public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Quillen functors and Quillen adjunctions

A left Quillen functor preserves cofibrations and trivial cofibrations, while a right Quillen
functor preserves fibrations and trivial fibrations. An adjunction is Quillen when its left
adjoint is left Quillen. The two weak factorization systems of a model category, together with
the lifting-property formulation of adjunction, give the equivalent characterizations by the
right adjoint and by preservation of only cofibrations and fibrations. Identity and composite
Quillen adjunctions are Quillen, as are their opposites and the adjunctions obtained by
postcomposition on over and under categories.

Separately, for a morphism `x : X ⟶ X'`, postcomposition with `x` and pullback along `x` form
a Quillen adjunction between over categories. For under categories, pushout along `x` is left
adjoint to precomposition with `x` (`Under.map x`), and this change-of-base adjunction is
Quillen. The latter uses pushout along `x`; it is not composition of adjunctions.

## References

* D.-C. Cisinski, *Higher Categories and Homotopical Algebra*, Definition 2.3.7 and Remark 2.3.8.
* M. Hovey, *Model categories*, Definition 1.3.1 and Lemma 1.3.4.
-/

public section

open CategoryTheory MorphismProperty

universe v v' v'' u u' u''

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A left Quillen functor preserves cofibrations and trivial cofibrations. The definition only
needs classes of cofibrations and weak equivalences on `C` and `D`, not model structures. -/
class IsLeftQuillen [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D) : Prop where
  cofibrations_le : cofibrations C ≤ (cofibrations D).inverseImage F
  trivialCofibrations_le : trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F

/-- A right Quillen functor preserves fibrations and trivial fibrations. The definition only
needs classes of fibrations and weak equivalences on `C` and `D`, not model structures. -/
class IsRightQuillen [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] (G : D ⥤ C) : Prop where
  fibrations_le : fibrations D ≤ (fibrations C).inverseImage G
  trivialFibrations_le : trivialFibrations D ≤ (trivialFibrations C).inverseImage G

namespace IsLeftQuillen

variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D)

/-- Construct a left Quillen functor from its two preservation properties on morphisms. -/
lemma of (h₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), cofibrations C f → cofibrations D (F.map f))
    (h₂ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y),
      trivialCofibrations C f → trivialCofibrations D (F.map f)) : IsLeftQuillen F where
  cofibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₁ _ hf)
  trivialCofibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₂ _ hf)

/-- A left Quillen functor `F` sends every cofibration `f` to a cofibration `F.map f`. -/
instance map_cofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y) [Cofibration f] :
    Cofibration (F.map f) := by
  rw [cofibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsLeftQuillen.cofibrations_le _ (mem_cofibrations f))

/-- A left Quillen functor sends a trivial cofibration to a trivial cofibration. -/
lemma map_trivialCofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y)
    (hf : trivialCofibrations C f) : trivialCofibrations D (F.map f) :=
  (MorphismProperty.inverseImage_iff _ _ _).1 (IsLeftQuillen.trivialCofibrations_le _ hf)

/-- A left Quillen functor `F` sends a cofibration `f` which is a weak equivalence to the weak
equivalence `F.map f`. -/
instance map_weakEquivalence_of_cofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y)
    [Cofibration f] [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  rw [weakEquivalence_iff]
  exact (IsLeftQuillen.map_trivialCofibration F f (mem_trivialCofibrations f)).2

end IsLeftQuillen

namespace IsRightQuillen

variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] (G : D ⥤ C)

/-- Construct a right Quillen functor from its two preservation properties on morphisms. -/
lemma of (h₁ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), fibrations D f → fibrations C (G.map f))
    (h₂ : ∀ ⦃X Y : D⦄ (f : X ⟶ Y),
      trivialFibrations D f → trivialFibrations C (G.map f)) : IsRightQuillen G where
  fibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₁ _ hf)
  trivialFibrations_le _ _ _ hf := (MorphismProperty.inverseImage_iff _ _ _).2 (h₂ _ hf)

/-- A right Quillen functor `G` sends every fibration `f` to a fibration `G.map f`. -/
instance map_fibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y) [Fibration f] :
    Fibration (G.map f) := by
  rw [fibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsRightQuillen.fibrations_le _ (mem_fibrations f))

/-- A right Quillen functor sends a trivial fibration to a trivial fibration. -/
lemma map_trivialFibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y)
    (hf : trivialFibrations D f) : trivialFibrations C (G.map f) :=
  (MorphismProperty.inverseImage_iff _ _ _).1 (IsRightQuillen.trivialFibrations_le _ hf)

/-- A right Quillen functor `G` sends a fibration `f` which is a weak equivalence to the weak
equivalence `G.map f`. -/
instance map_weakEquivalence_of_fibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y)
    [Fibration f] [WeakEquivalence f] : WeakEquivalence (G.map f) := by
  rw [weakEquivalence_iff]
  exact (IsRightQuillen.map_trivialFibration G f (mem_trivialFibrations f)).2

end IsRightQuillen

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

/-- Let `adj : F ⊣ G` be an adjunction and let `(L, R)` on `C` and `(L', R')` on `D` be
weak factorization systems. Then `F` maps `L` into `L'` exactly when `G` maps `R'` into `R`.
This is the lifting-property form of Hovey, Lemma 1.3.4. -/
lemma le_inverseImage_iff_of_wfs {L R : MorphismProperty C} {L' R' : MorphismProperty D}
    [IsWeakFactorizationSystem L R] [IsWeakFactorizationSystem L' R'] :
    L ≤ L'.inverseImage F ↔ R' ≤ R.inverseImage G := by
  constructor
  · intro hF
    rw [← rlp_eq_of_wfs L' R', ← rlp_eq_of_wfs L R, ← adj.rlp_strictMap]
    exact antitone_rlp ((strictMap_le_iff_le_inverseImage _ _ _).2 hF)
  · intro hG
    rw [← llp_eq_of_wfs L R, ← llp_eq_of_wfs L' R', ← strictMap_le_iff_le_inverseImage]
    exact adj.strictMap_llp_le_llp hG

variable [ModelCategory C] [ModelCategory D]

/-- For an adjunction `adj : F ⊣ G` between model categories, preservation of cofibrations by `F`
is equivalent to preservation of trivial fibrations by `G`. -/
lemma cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage :
    cofibrations C ≤ (cofibrations D).inverseImage F ↔
      trivialFibrations D ≤ (trivialFibrations C).inverseImage G :=
  adj.le_inverseImage_iff_of_wfs
    (L := cofibrations C) (R := trivialFibrations C)
    (L' := cofibrations D) (R' := trivialFibrations D)

/-- For an adjunction `adj : F ⊣ G` between model categories, preservation of trivial
cofibrations by `F` is equivalent to preservation of fibrations by `G`. -/
lemma trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F ↔
      fibrations D ≤ (fibrations C).inverseImage G :=
  adj.le_inverseImage_iff_of_wfs
    (L := trivialCofibrations C) (R := fibrations C)
    (L' := trivialCofibrations D) (R' := fibrations D)

/-- In an adjunction `adj : F ⊣ G` between model categories, `F` is left Quillen exactly when `G`
is right Quillen. -/
theorem isLeftQuillen_iff_isRightQuillen :
    IsLeftQuillen F ↔ IsRightQuillen G := by
  constructor
  · rintro ⟨hc, htc⟩
    exact ⟨(adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1 htc,
      (adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).1 hc⟩
  · rintro ⟨hf, htf⟩
    exact ⟨(adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).2 htf,
      (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).2 hf⟩

/-- An adjunction `adj : F ⊣ G` between model categories has a left Quillen left adjoint exactly
when `F` preserves cofibrations and `G` preserves fibrations. -/
theorem isLeftQuillen_iff_cofibrations_le_and_fibrations_le : IsLeftQuillen F ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      fibrations D ≤ (fibrations C).inverseImage G := by
  constructor
  · intro h
    exact ⟨h.cofibrations_le,
      (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1
        h.trivialCofibrations_le⟩
  · rintro ⟨hc, hf⟩
    exact ⟨hc, (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).2 hf⟩

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- An adjunction between model categories is Quillen when its left adjoint is left Quillen. -/
class IsQuillen (adj : F ⊣ G) : Prop where
  isLeftQuillen : IsLeftQuillen F

/-- An adjunction `adj : F ⊣ G` whose left adjoint `F` is left Quillen is a Quillen adjunction. -/
instance isQuillen_of_isLeftQuillen (adj : F ⊣ G) [IsLeftQuillen F] : adj.IsQuillen where
  isLeftQuillen := inferInstance

/-- A Quillen adjunction has a left Quillen left adjoint. -/
lemma isLeftQuillen (adj : F ⊣ G) [adj.IsQuillen] : IsLeftQuillen F :=
  IsQuillen.isLeftQuillen adj

/-- A Quillen adjunction has a right Quillen right adjoint. -/
lemma isRightQuillen (adj : F ⊣ G) [adj.IsQuillen] : IsRightQuillen G :=
  (adj.isLeftQuillen_iff_isRightQuillen).1 adj.isLeftQuillen

/-- An adjunction is Quillen exactly when its left adjoint is left Quillen. -/
lemma isQuillen_iff_isLeftQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ IsLeftQuillen F :=
  ⟨fun h ↦ h.isLeftQuillen, IsQuillen.mk⟩

/-- An adjunction is Quillen exactly when its right adjoint is right Quillen. -/
lemma isQuillen_iff_isRightQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ IsRightQuillen G :=
  adj.isQuillen_iff_isLeftQuillen.trans
    adj.isLeftQuillen_iff_isRightQuillen

/-- An adjunction is Quillen exactly when its left adjoint preserves cofibrations and its right
adjoint preserves fibrations. -/
lemma isQuillen_iff_cofibrations_le_and_fibrations_le (adj : F ⊣ G) : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      fibrations D ≤ (fibrations C).inverseImage G :=
  adj.isQuillen_iff_isLeftQuillen.trans
    adj.isLeftQuillen_iff_cofibrations_le_and_fibrations_le

end CategoryTheory.Adjunction

/-! ## Identity, composite and opposite -/

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]

namespace IsLeftQuillen

/-- The identity functor on a category `C` with cofibrations and weak equivalences is left
Quillen. -/
instance id (C : Type u) [Category.{v} C] [CategoryWithCofibrations C]
    [CategoryWithWeakEquivalences C] :
    IsLeftQuillen (𝟭 C) where
  cofibrations_le := by simp
  trivialCofibrations_le := by simp

/-- If `F : C ⥤ D` and `H : D ⥤ E` are left Quillen, then `F ⋙ H` is left Quillen. -/
instance comp [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    [CategoryWithCofibrations E] [CategoryWithWeakEquivalences E]
    {F : C ⥤ D} {H : D ⥤ E} [IsLeftQuillen F] [IsLeftQuillen H] :
    IsLeftQuillen (F ⋙ H) where
  cofibrations_le _ _ _ hf :=
    (inferInstance : IsLeftQuillen H).cofibrations_le _
      ((inferInstance : IsLeftQuillen F).cofibrations_le _ hf)
  trivialCofibrations_le _ _ _ hf :=
    (inferInstance : IsLeftQuillen H).trivialCofibrations_le _
      ((inferInstance : IsLeftQuillen F).trivialCofibrations_le _ hf)

/-- If `G : D ⥤ C` is right Quillen, then `G.op : Dᵒᵖ ⥤ Cᵒᵖ` is left Quillen. -/
instance op [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    {G : D ⥤ C} [IsRightQuillen G] : IsLeftQuillen G.op where
  cofibrations_le := by
    intro X Y f hf
    simp only [cofibrations_op, MorphismProperty.op] at hf
    simp only [MorphismProperty.inverseImage_iff, cofibrations_op, MorphismProperty.op,
      Functor.op_map]
    exact (inferInstance : IsRightQuillen G).fibrations_le _ hf
  trivialCofibrations_le := by
    intro X Y f hf
    simp only [trivialCofibrations_op, MorphismProperty.op] at hf
    simp only [MorphismProperty.inverseImage_iff, trivialCofibrations_op, MorphismProperty.op,
      Functor.op_map]
    exact (inferInstance : IsRightQuillen G).trivialFibrations_le _ hf

end IsLeftQuillen

namespace IsRightQuillen

/-- The identity functor on a category `C` with fibrations and weak equivalences is right
Quillen. -/
instance id (C : Type u) [Category.{v} C] [CategoryWithFibrations C]
    [CategoryWithWeakEquivalences C] :
    IsRightQuillen (𝟭 C) where
  fibrations_le := by simp
  trivialFibrations_le := by simp

/-- If `F : C ⥤ D` and `G : D ⥤ E` are right Quillen, then `F ⋙ G` is right Quillen. -/
instance comp [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    [CategoryWithFibrations E] [CategoryWithWeakEquivalences E]
    {F : C ⥤ D} {G : D ⥤ E} [IsRightQuillen F] [IsRightQuillen G] :
    IsRightQuillen (F ⋙ G) where
  fibrations_le _ _ _ hf :=
    (inferInstance : IsRightQuillen G).fibrations_le _
      ((inferInstance : IsRightQuillen F).fibrations_le _ hf)
  trivialFibrations_le _ _ _ hf :=
    (inferInstance : IsRightQuillen G).trivialFibrations_le _
      ((inferInstance : IsRightQuillen F).trivialFibrations_le _ hf)

/-- If `F : C ⥤ D` is left Quillen, then `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is right Quillen. -/
instance op [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    {F : C ⥤ D} [IsLeftQuillen F] : IsRightQuillen F.op where
  fibrations_le := by
    intro X Y f hf
    simp only [fibrations_op, MorphismProperty.op] at hf
    simp only [MorphismProperty.inverseImage_iff, fibrations_op, MorphismProperty.op,
      Functor.op_map]
    exact (inferInstance : IsLeftQuillen F).cofibrations_le _ hf
  trivialFibrations_le := by
    intro X Y f hf
    simp only [trivialFibrations_op, MorphismProperty.op] at hf
    simp only [MorphismProperty.inverseImage_iff, trivialFibrations_op, MorphismProperty.op,
      Functor.op_map]
    exact (inferInstance : IsLeftQuillen F).trivialCofibrations_le _ hf

end IsRightQuillen

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {E : Type u''} [Category.{v''} E] [ModelCategory E]

/-- The identity adjunction `Adjunction.id` on a model category `C` is a Quillen adjunction. -/
instance IsQuillen.id (C : Type u) [Category.{v} C] [ModelCategory C] :
    (CategoryTheory.Adjunction.id : (𝟭 C) ⊣ (𝟭 C)).IsQuillen :=
  isQuillen_of_isLeftQuillen _

/-- If `adj₁ : F ⊣ G` and `adj₂ : H ⊣ I` are Quillen adjunctions, then their composite
`adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G` is a Quillen adjunction. -/
instance IsQuillen.comp {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {adj₁ : F ⊣ G} {adj₂ : H ⊣ I} [adj₁.IsQuillen] [adj₂.IsQuillen] :
    (adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G).IsQuillen := by
  let _ := adj₁.isLeftQuillen
  let _ := adj₂.isLeftQuillen
  exact isQuillen_of_isLeftQuillen _

/-- If `adj : F ⊣ G` is a Quillen adjunction, then `adj.op : G.op ⊣ F.op` is a Quillen
adjunction between the opposite model categories. -/
instance IsQuillen.op {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} [adj.IsQuillen] :
    (adj.op : G.op ⊣ F.op).IsQuillen := by
  let _ := adj.isRightQuillen
  exact isQuillen_of_isLeftQuillen _

end CategoryTheory.Adjunction

/-! ## Quillen adjunctions on slice categories -/

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- If `F : C ⥤ D` is left Quillen and `X : C`, postcomposition with `F` is left Quillen
from `Over X` to `Over (F.obj X)`. -/
instance IsLeftQuillen.overPost [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] {F : C ⥤ D}
    [hF : IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Over.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    rw [cofibrations_over_def, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.post_map, Over.homMk_left, MorphismProperty.inverseImage_iff]
      using hF.cofibrations_le f.left hf
  · intro A B f hf
    rw [trivialCofibrations_over_eq, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.post_map, Over.homMk_left, MorphismProperty.inverseImage_iff]
      using hF.trivialCofibrations_le f.left hf

/-- If `F : C ⥤ D` is left Quillen and `X : C`, postcomposition with `F` is left Quillen
from `Under X` to `Under (F.obj X)`. -/
instance IsLeftQuillen.underPost [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] {F : C ⥤ D}
    [hF : IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Under.post (X := X) F) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    rw [cofibrations_under_def, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.post_map, Under.homMk_right, MorphismProperty.inverseImage_iff]
      using hF.cofibrations_le f.right hf
  · intro A B f hf
    rw [trivialCofibrations_under_eq, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.post_map, Under.homMk_right, MorphismProperty.inverseImage_iff]
      using hF.trivialCofibrations_le f.right hf

/-- If `G : D ⥤ C` is right Quillen and `Y : D`, postcomposition with `G` is right Quillen
from `Over Y` to `Over (G.obj Y)`. -/
instance IsRightQuillen.overPost [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] {G : D ⥤ C}
    [hG : IsRightQuillen G] (Y : D) :
    IsRightQuillen (Over.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    rw [fibrations_over_def, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.post_map, Over.homMk_left, MorphismProperty.inverseImage_iff]
      using hG.fibrations_le f.left hf
  · intro A B f hf
    rw [trivialFibrations_over_eq, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.post_map, Over.homMk_left, MorphismProperty.inverseImage_iff]
      using hG.trivialFibrations_le f.left hf

/-- If `G : D ⥤ C` is right Quillen and `Y : D`, postcomposition with `G` is right Quillen
from `Under Y` to `Under (G.obj Y)`. -/
instance IsRightQuillen.underPost [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] {G : D ⥤ C}
    [hG : IsRightQuillen G] (Y : D) :
    IsRightQuillen (Under.post (X := Y) G) := by
  apply IsRightQuillen.of
  · intro A B f hf
    rw [fibrations_under_def, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.post_map, Under.homMk_right, MorphismProperty.inverseImage_iff]
      using hG.fibrations_le f.right hf
  · intro A B f hf
    rw [trivialFibrations_under_eq, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.post_map, Under.homMk_right, MorphismProperty.inverseImage_iff]
      using hG.trivialFibrations_le f.right hf

end HomotopicalAlgebra

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  {D : Type u'} [Category.{v'} D] [ModelCategory D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- A Quillen adjunction `adj : F ⊣ G` between model categories `C` and `D` and an object
`Y : D` induce a Quillen adjunction `Over.postAdjunctionRight adj` between `Over (G.obj Y)` and
`Over Y`. Its left adjoint sends `f : A ⟶ G.obj Y` to `F.map f ≫ adj.counit.app Y`; its right
adjoint is `Over.post G`. -/
instance isQuillen_overPostAdjunctionRight (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Over.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  rw [isQuillen_iff_isRightQuillen]
  exact IsRightQuillen.overPost (hG := adj.isRightQuillen) Y

/-- A Quillen adjunction `adj : F ⊣ G` between model categories `C` and `D` and an object
`X : C` induce a Quillen adjunction `Over.postAdjunctionLeft adj` between `Over X` and
`Over (F.obj X)`. Its left adjoint is `Over.post F`; the model category structure on `C`
supplies the pullbacks used by its right adjoint. -/
instance isQuillen_overPostAdjunctionLeft (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Over.postAdjunctionLeft (X := X) adj).IsQuillen := by
  rw [isQuillen_iff_isLeftQuillen]
  exact IsLeftQuillen.overPost (hF := adj.isLeftQuillen) X

/-- A Quillen adjunction `adj : F ⊣ G` between model categories `C` and `D` and an object
`X : C` induce a Quillen adjunction `Under.postAdjunctionLeft adj` between `Under X` and
`Under (F.obj X)`. Its left adjoint is `Under.post F`; its right adjoint sends
`g : F.obj X ⟶ B` to `adj.unit.app X ≫ G.map g`. -/
instance isQuillen_underPostAdjunctionLeft (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Under.postAdjunctionLeft (Y := X) adj).IsQuillen := by
  rw [isQuillen_iff_isLeftQuillen]
  exact IsLeftQuillen.underPost (hF := adj.isLeftQuillen) X

/-- A Quillen adjunction `adj : F ⊣ G` between model categories `C` and `D` and an object
`Y : D` induce a Quillen adjunction `Under.postAdjunctionRight adj` between
`Under (G.obj Y)` and `Under Y`. Its right adjoint is `Under.post G`; the model category
structure on `D` supplies the pushouts used by its left adjoint. -/
instance isQuillen_underPostAdjunctionRight (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Under.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  rw [isQuillen_iff_isRightQuillen]
  exact IsRightQuillen.underPost (hG := adj.isRightQuillen) Y

end CategoryTheory.Adjunction

namespace CategoryTheory.Over

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- For a morphism `x : X ⟶ X'` in a category `C` with cofibrations and weak equivalences,
postcomposition with `x` is left Quillen from `Over X` to `Over X'`. -/
instance isLeftQuillen_map [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    {X X' : C} (x : X ⟶ X') :
    IsLeftQuillen (Over.map x) := by
  apply IsLeftQuillen.of
  · intro A B f hf
    rw [cofibrations_over_def, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.map_map_left] using hf
  · intro A B f hf
    rw [trivialCofibrations_over_eq, MorphismProperty.over_iff] at hf ⊢
    simpa only [Over.map_map_left] using hf

/-- For a morphism `x : X ⟶ X'` in a model category `C`, postcomposition with `x` and pullback
along `x` form a Quillen adjunction `Over.mapPullbackAdj x` between `Over X` and `Over X'`.
The model category structure on `C` supplies the pullbacks used by the right adjoint. -/
instance isQuillen_mapPullbackAdj [ModelCategory C] {X X' : C} (x : X ⟶ X') :
    (Over.mapPullbackAdj x).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isLeftQuillen]
  infer_instance

end CategoryTheory.Over

namespace CategoryTheory.Under

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- For a morphism `x : X ⟶ X'` in a category `C` with fibrations and weak equivalences,
precomposition with `x` is right Quillen from `Under X'` to `Under X`. -/
instance isRightQuillen_map [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {X X' : C} (x : X ⟶ X') :
    IsRightQuillen (Under.map x) := by
  apply IsRightQuillen.of
  · intro A B f hf
    rw [fibrations_under_def, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.map_map_right] using hf
  · intro A B f hf
    rw [trivialFibrations_under_eq, MorphismProperty.under_iff] at hf ⊢
    simpa only [Under.map_map_right] using hf

/-- For a morphism `x : X ⟶ X'` in a model category `C`, pushout along `x` and precomposition
with `x` form a Quillen adjunction `Under.mapPushoutAdj x` between `Under X` and `Under X'`.
The model category structure on `C` supplies the pushouts used by the left adjoint. -/
instance isQuillen_mapPushoutAdj [ModelCategory C] {X X' : C} (x : X ⟶ X') :
    (Under.mapPushoutAdj x).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

end CategoryTheory.Under
