/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import TauCeti.CategoryTheory.MorphismProperty.InverseImage
public import TauCeti.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Quillen functors and Quillen adjunctions

A left Quillen functor preserves cofibrations and trivial cofibrations, while a right Quillen
functor preserves fibrations and trivial fibrations. An adjunction is Quillen when its left
adjoint is left Quillen. Hovey also requires a left Quillen functor to be a left adjoint, and a
right Quillen functor to be a right adjoint. The predicates `CategoryTheory.Functor.IsLeftQuillen`
and `CategoryTheory.Functor.IsRightQuillen` do not, and a functor can satisfy one of them without
having the adjoint; the adjunction is an argument where a result needs it. The two weak
factorization systems of a model category, together with the lifting-property formulation of
adjunction, give the equivalent characterizations by the right adjoint and by preservation of only
cofibrations and fibrations. Identity and composite Quillen adjunctions are Quillen, as are their
opposites and the adjunctions obtained by postcomposition on over and under categories. The
definitions and most of these results only need the relevant classes of morphisms, or weak
factorization systems, and not model structures.

An adjunction whose left adjoint is left Quillen is Quillen by instance search. This covers the
identity adjunction and the adjunction `Over.map x ⊣ Over.pullback x`.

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

namespace CategoryTheory.Functor

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A left Quillen functor preserves cofibrations and trivial cofibrations. The definition only
needs classes of cofibrations and weak equivalences on `C` and `D`, not model structures. It does
not require `F` to be a left adjoint, as Hovey's Definition 1.3.1 does. -/
class IsLeftQuillen [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D) : Prop where
  cofibrations_le : cofibrations C ≤ (cofibrations D).inverseImage F
  trivialCofibrations_le : trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F

/-- A right Quillen functor preserves fibrations and trivial fibrations. The definition only
needs classes of fibrations and weak equivalences on `C` and `D`, not model structures. It does
not require `G` to be a right adjoint, as Hovey's Definition 1.3.1 does. -/
class IsRightQuillen [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] (G : D ⥤ C) : Prop where
  fibrations_le : fibrations D ≤ (fibrations C).inverseImage G
  trivialFibrations_le : trivialFibrations D ≤ (trivialFibrations C).inverseImage G

namespace IsLeftQuillen

variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] (F : C ⥤ D)

/-- A left Quillen functor `F` sends every cofibration `f` to a cofibration `F.map f`. -/
instance map_cofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y) [Cofibration f] :
    Cofibration (F.map f) := by
  rw [cofibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsLeftQuillen.cofibrations_le _ (mem_cofibrations f))

/-- A left Quillen functor `F` sends a cofibration `f` which is a weak equivalence to the weak
equivalence `F.map f`. -/
instance map_weakEquivalence_of_cofibration [IsLeftQuillen F] {X Y : C} (f : X ⟶ Y)
    [Cofibration f] [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  rw [weakEquivalence_iff]
  exact ((MorphismProperty.inverseImage_iff _ _ _).1
    (IsLeftQuillen.trivialCofibrations_le _ (mem_trivialCofibrations f))).2

end IsLeftQuillen

namespace IsRightQuillen

variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] (G : D ⥤ C)

/-- A right Quillen functor `G` sends every fibration `f` to a fibration `G.map f`. -/
instance map_fibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y) [Fibration f] :
    Fibration (G.map f) := by
  rw [fibration_iff]
  exact (MorphismProperty.inverseImage_iff _ _ _).1
    (IsRightQuillen.fibrations_le _ (mem_fibrations f))

/-- A right Quillen functor `G` sends a fibration `f` which is a weak equivalence to the weak
equivalence `G.map f`. -/
instance map_weakEquivalence_of_fibration [IsRightQuillen G] {X Y : D} (f : X ⟶ Y)
    [Fibration f] [WeakEquivalence f] : WeakEquivalence (G.map f) := by
  rw [weakEquivalence_iff]
  exact ((MorphismProperty.inverseImage_iff _ _ _).1
    (IsRightQuillen.trivialFibrations_le _ (mem_trivialFibrations f))).2

end IsRightQuillen

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)

include adj

variable [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations D] [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]

/-- For an adjunction `adj : F ⊣ G` between categories in which cofibrations and trivial
fibrations form a weak factorization system, preservation of cofibrations by `F` is equivalent
to preservation of trivial fibrations by `G`. -/
lemma cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)] :
    cofibrations C ≤ (cofibrations D).inverseImage F ↔
      trivialFibrations D ≤ (trivialFibrations C).inverseImage G :=
  adj.le_inverseImage_iff_of_wfs
    (L := cofibrations C) (R := trivialFibrations C)
    (L' := cofibrations D) (R' := trivialFibrations D)

/-- For an adjunction `adj : F ⊣ G` between categories in which trivial cofibrations and
fibrations form a weak factorization system, preservation of trivial cofibrations by `F` is
equivalent to preservation of fibrations by `G`. -/
lemma trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)] :
    trivialCofibrations C ≤ (trivialCofibrations D).inverseImage F ↔
      fibrations D ≤ (fibrations C).inverseImage G :=
  adj.le_inverseImage_iff_of_wfs
    (L := trivialCofibrations C) (R := fibrations C)
    (L' := trivialCofibrations D) (R' := fibrations D)

/-- In an adjunction `adj : F ⊣ G` between categories in which cofibrations and trivial
fibrations, as well as trivial cofibrations and fibrations, form weak factorization systems
(for example model categories), `F` is left Quillen exactly when `G` is right Quillen. -/
theorem isLeftQuillen_iff_isRightQuillen
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)] :
    F.IsLeftQuillen ↔ G.IsRightQuillen := by
  constructor
  · rintro ⟨hc, htc⟩
    exact ⟨(adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).1 htc,
      (adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).1 hc⟩
  · rintro ⟨hf, htf⟩
    exact ⟨(adj.cofibrations_le_inverseImage_iff_trivialFibrations_le_inverseImage).2 htf,
      (adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage).2 hf⟩

/-- In an adjunction `adj : F ⊣ G` between categories in which trivial cofibrations and
fibrations form a weak factorization system, `F` is left Quillen exactly when `F` preserves
cofibrations and `G` preserves fibrations. -/
theorem isLeftQuillen_iff_cofibrations_le_and_fibrations_le
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)] :
    F.IsLeftQuillen ↔
      cofibrations C ≤ (cofibrations D).inverseImage F ∧
        fibrations D ≤ (fibrations C).inverseImage G := by
  rw [← adj.trivialCofibrations_le_inverseImage_iff_fibrations_le_inverseImage]
  exact ⟨fun ⟨hc, htc⟩ ↦ ⟨hc, htc⟩, fun ⟨hc, htc⟩ ↦ ⟨hc, htc⟩⟩

end CategoryTheory.Adjunction

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C]
  {D : Type u'} [Category.{v'} D] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  {F : C ⥤ D} {G : D ⥤ C}

/-- An adjunction is Quillen when its left adjoint is left Quillen. The definition only needs
classes of cofibrations and weak equivalences. Between model categories it is equivalent to the
right adjoint being right Quillen (`Adjunction.isQuillen_iff_isRightQuillen`). -/
class IsQuillen (adj : F ⊣ G) : Prop where
  isLeftQuillen : F.IsLeftQuillen

/-- An adjunction `adj : F ⊣ G` whose left adjoint `F` is left Quillen is a Quillen adjunction. -/
instance isQuillen_of_isLeftQuillen (adj : F ⊣ G) [F.IsLeftQuillen] : adj.IsQuillen where
  isLeftQuillen := inferInstance

/-- An adjunction is Quillen exactly when its left adjoint is left Quillen. -/
@[simp]
lemma isQuillen_iff_isLeftQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ F.IsLeftQuillen :=
  ⟨fun h ↦ h.isLeftQuillen, IsQuillen.mk⟩

variable [CategoryWithFibrations C] [CategoryWithFibrations D]
  [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
  [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)]

/-- An adjunction between categories in which trivial cofibrations and fibrations form a weak
factorization system (for example model categories) is Quillen exactly when its left adjoint
preserves cofibrations and its right adjoint preserves fibrations. -/
lemma isQuillen_iff_cofibrations_le_and_fibrations_le (adj : F ⊣ G) : adj.IsQuillen ↔
    cofibrations C ≤ (cofibrations D).inverseImage F ∧
      fibrations D ≤ (fibrations C).inverseImage G :=
  adj.isQuillen_iff_isLeftQuillen.trans adj.isLeftQuillen_iff_cofibrations_le_and_fibrations_le

variable [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
  [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)]

/-- An adjunction between categories in which cofibrations and trivial fibrations, as well as
trivial cofibrations and fibrations, form weak factorization systems (for example model
categories) is Quillen exactly when its right adjoint is right Quillen. -/
lemma isQuillen_iff_isRightQuillen (adj : F ⊣ G) : adj.IsQuillen ↔ G.IsRightQuillen :=
  adj.isQuillen_iff_isLeftQuillen.trans adj.isLeftQuillen_iff_isRightQuillen

/-- A Quillen adjunction between categories in which cofibrations and trivial fibrations, as
well as trivial cofibrations and fibrations, form weak factorization systems (for example model
categories) has a right Quillen right adjoint. -/
lemma isRightQuillen (adj : F ⊣ G) [adj.IsQuillen] : G.IsRightQuillen :=
  adj.isQuillen_iff_isRightQuillen.1 inferInstance

end CategoryTheory.Adjunction

/-! ## Identity, composite and opposite -/

namespace CategoryTheory.Functor

open HomotopicalAlgebra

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

/-- If `F : C ⥤ D` is left Quillen, then `F.op : Cᵒᵖ ⥤ Dᵒᵖ` is right Quillen. -/
instance op [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
    {F : C ⥤ D} [IsLeftQuillen F] : IsRightQuillen F.op where
  fibrations_le := by
    rw [fibrations_op, fibrations_op]
    exact op_le_inverseImage_op (inferInstance : IsLeftQuillen F).cofibrations_le
  trivialFibrations_le := by
    rw [trivialFibrations_op, trivialFibrations_op]
    exact op_le_inverseImage_op (inferInstance : IsLeftQuillen F).trivialCofibrations_le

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

/-- If `G : D ⥤ C` is right Quillen, then `G.op : Dᵒᵖ ⥤ Cᵒᵖ` is left Quillen. -/
instance op [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D]
    {G : D ⥤ C} [IsRightQuillen G] : IsLeftQuillen G.op where
  cofibrations_le := by
    rw [cofibrations_op, cofibrations_op]
    exact op_le_inverseImage_op (inferInstance : IsRightQuillen G).fibrations_le
  trivialCofibrations_le := by
    rw [trivialCofibrations_op, trivialCofibrations_op]
    exact op_le_inverseImage_op (inferInstance : IsRightQuillen G).trivialFibrations_le

end IsRightQuillen

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C]
  {D : Type u'} [Category.{v'} D] [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]
  {E : Type u''} [Category.{v''} E] [CategoryWithCofibrations E] [CategoryWithWeakEquivalences E]

/-- If `adj₁ : F ⊣ G` and `adj₂ : H ⊣ I` are Quillen adjunctions, then their composite
`adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G` is a Quillen adjunction. -/
instance IsQuillen.comp {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    {adj₁ : F ⊣ G} {adj₂ : H ⊣ I} [adj₁.IsQuillen] [adj₂.IsQuillen] :
    (adj₁.comp adj₂ : F ⋙ H ⊣ I ⋙ G).IsQuillen := by
  let _ := IsQuillen.isLeftQuillen adj₁
  let _ := IsQuillen.isLeftQuillen adj₂
  exact isQuillen_of_isLeftQuillen _

/-- If `adj : F ⊣ G` is a Quillen adjunction between categories in which cofibrations and trivial
fibrations, as well as trivial cofibrations and fibrations, form weak factorization systems (for
example model categories), then `adj.op : G.op ⊣ F.op` is a Quillen adjunction between the
opposite categories. -/
instance IsQuillen.op [CategoryWithFibrations C] [CategoryWithFibrations D]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)]
    {F : C ⥤ D} {G : D ⥤ C} {adj : F ⊣ G} [adj.IsQuillen] :
    (adj.op : G.op ⊣ F.op).IsQuillen := by
  let _ := adj.isRightQuillen
  exact isQuillen_of_isLeftQuillen _

end CategoryTheory.Adjunction

/-! ## Quillen adjunctions on slice categories -/

namespace CategoryTheory.Functor

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- If `F : C ⥤ D` is left Quillen and `X : C`, postcomposition with `F` is left Quillen
from `Over X` to `Over (F.obj X)`. -/
instance IsLeftQuillen.overPost [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] {F : C ⥤ D}
    [hF : IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Over.post (X := X) F) where
  cofibrations_le := by
    rw [cofibrations_over_def, cofibrations_over_def]
    exact over_le_inverseImage_post hF.cofibrations_le X
  trivialCofibrations_le := by
    rw [trivialCofibrations_over_eq, trivialCofibrations_over_eq]
    exact over_le_inverseImage_post hF.trivialCofibrations_le X

/-- If `F : C ⥤ D` is left Quillen and `X : C`, postcomposition with `F` is left Quillen
from `Under X` to `Under (F.obj X)`. -/
instance IsLeftQuillen.underPost [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D] {F : C ⥤ D}
    [hF : IsLeftQuillen F] (X : C) :
    IsLeftQuillen (Under.post (X := X) F) where
  cofibrations_le := by
    rw [cofibrations_under_def, cofibrations_under_def]
    exact under_le_inverseImage_post hF.cofibrations_le X
  trivialCofibrations_le := by
    rw [trivialCofibrations_under_eq, trivialCofibrations_under_eq]
    exact under_le_inverseImage_post hF.trivialCofibrations_le X

/-- If `G : D ⥤ C` is right Quillen and `Y : D`, postcomposition with `G` is right Quillen
from `Over Y` to `Over (G.obj Y)`. -/
instance IsRightQuillen.overPost [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] {G : D ⥤ C}
    [hG : IsRightQuillen G] (Y : D) :
    IsRightQuillen (Over.post (X := Y) G) where
  fibrations_le := by
    rw [fibrations_over_def, fibrations_over_def]
    exact over_le_inverseImage_post hG.fibrations_le Y
  trivialFibrations_le := by
    rw [trivialFibrations_over_eq, trivialFibrations_over_eq]
    exact over_le_inverseImage_post hG.trivialFibrations_le Y

/-- If `G : D ⥤ C` is right Quillen and `Y : D`, postcomposition with `G` is right Quillen
from `Under Y` to `Under (G.obj Y)`. -/
instance IsRightQuillen.underPost [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [CategoryWithFibrations D] [CategoryWithWeakEquivalences D] {G : D ⥤ C}
    [hG : IsRightQuillen G] (Y : D) :
    IsRightQuillen (Under.post (X := Y) G) where
  fibrations_le := by
    rw [fibrations_under_def, fibrations_under_def]
    exact under_le_inverseImage_post hG.fibrations_le Y
  trivialFibrations_le := by
    rw [trivialFibrations_under_eq, trivialFibrations_under_eq]
    exact under_le_inverseImage_post hG.trivialFibrations_le Y

end CategoryTheory.Functor

namespace CategoryTheory.Over

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- If cofibrations and trivial fibrations form a weak factorization system on `C`, then they do
so on `Over X`. -/
instance isWeakFactorizationSystem_cofibrations_trivialFibrations [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)] (X : C) :
    IsWeakFactorizationSystem (cofibrations (Over X)) (trivialFibrations (Over X)) := by
  rw [cofibrations_over_def, trivialFibrations_over_eq]
  infer_instance

/-- If trivial cofibrations and fibrations form a weak factorization system on `C`, then they do
so on `Over X`. -/
instance isWeakFactorizationSystem_trivialCofibrations_fibrations [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)] (X : C) :
    IsWeakFactorizationSystem (trivialCofibrations (Over X)) (fibrations (Over X)) := by
  rw [trivialCofibrations_over_eq, fibrations_over_def]
  infer_instance

/-- For a morphism `x : X ⟶ X'` in a category `C` with cofibrations and weak equivalences,
postcomposition with `x` is left Quillen from `Over X` to `Over X'`. -/
instance isLeftQuillen_map [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
    {X X' : C} (x : X ⟶ X') :
    (Over.map x).IsLeftQuillen where
  cofibrations_le := by
    rw [cofibrations_over_def, cofibrations_over_def, inverseImage_over_map]
  trivialCofibrations_le := by
    rw [trivialCofibrations_over_eq, trivialCofibrations_over_eq, inverseImage_over_map]

end CategoryTheory.Over

namespace CategoryTheory.Under

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C]

/-- If cofibrations and trivial fibrations form a weak factorization system on `C`, then they do
so on `Under X`. -/
instance isWeakFactorizationSystem_cofibrations_trivialFibrations [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)] (X : C) :
    IsWeakFactorizationSystem (cofibrations (Under X)) (trivialFibrations (Under X)) := by
  rw [cofibrations_under_def, trivialFibrations_under_eq]
  infer_instance

/-- If trivial cofibrations and fibrations form a weak factorization system on `C`, then they do
so on `Under X`. -/
instance isWeakFactorizationSystem_trivialCofibrations_fibrations [CategoryWithCofibrations C]
    [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)] (X : C) :
    IsWeakFactorizationSystem (trivialCofibrations (Under X)) (fibrations (Under X)) := by
  rw [trivialCofibrations_under_eq, fibrations_under_def]
  infer_instance

/-- For a morphism `x : X ⟶ X'` in a category `C` with fibrations and weak equivalences,
precomposition with `x` is right Quillen from `Under X'` to `Under X`. -/
instance isRightQuillen_map [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    {X X' : C} (x : X ⟶ X') :
    (Under.map x).IsRightQuillen where
  fibrations_le := by
    rw [fibrations_under_def, fibrations_under_def, inverseImage_under_map]
  trivialFibrations_le := by
    rw [trivialFibrations_under_eq, trivialFibrations_under_eq, inverseImage_under_map]

/-- Let `C` be a category in which cofibrations and trivial fibrations, as well as trivial
cofibrations and fibrations, form weak factorization systems (for example a model category), and
let `x : X ⟶ X'` be a morphism along which pushouts exist. Then pushout along `x` and
precomposition with `x` form a Quillen adjunction `Under.mapPushoutAdj x` between `Under X` and
`Under X'`. -/
instance isQuillen_mapPushoutAdj
    [CategoryWithCofibrations C] [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    [IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C)]
    {X X' : C} (x : X ⟶ X') [Limits.HasPushoutsAlong x] :
    (Under.mapPushoutAdj x).IsQuillen := by
  rw [Adjunction.isQuillen_iff_isRightQuillen]
  infer_instance

end CategoryTheory.Under

namespace CategoryTheory.Adjunction

open HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {F : C ⥤ D} {G : D ⥤ C}

variable [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C]
  [CategoryWithCofibrations D] [CategoryWithWeakEquivalences D]

/-- A Quillen adjunction `adj : F ⊣ G` and an object `Y : D` induce a Quillen adjunction
`Over.postAdjunctionRight adj` between `Over (G.obj Y)` and `Over Y`. Its left adjoint sends
`f : A ⟶ G.obj Y` to `F.map f ≫ adj.counit.app Y`; its right adjoint is `Over.post G`. -/
instance isQuillen_overPostAdjunctionRight (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Over.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  let _ := IsQuillen.isLeftQuillen adj
  exact isQuillen_of_isLeftQuillen _

/-- A Quillen adjunction `adj : F ⊣ G` and an object `X : C` induce a Quillen adjunction
`Over.postAdjunctionLeft adj` between `Over X` and `Over (F.obj X)`. Its left adjoint is
`Over.post F`; its right adjoint uses pullbacks in `C`. -/
instance isQuillen_overPostAdjunctionLeft [Limits.HasPullbacks C] (adj : F ⊣ G)
    [adj.IsQuillen] (X : C) :
    (Over.postAdjunctionLeft (X := X) adj).IsQuillen := by
  let _ := IsQuillen.isLeftQuillen adj
  exact isQuillen_of_isLeftQuillen _

/-- A Quillen adjunction `adj : F ⊣ G` and an object `X : C` induce a Quillen adjunction
`Under.postAdjunctionLeft adj` between `Under X` and `Under (F.obj X)`. Its left adjoint is
`Under.post F`; its right adjoint sends `g : F.obj X ⟶ B` to `adj.unit.app X ≫ G.map g`. -/
instance isQuillen_underPostAdjunctionLeft (adj : F ⊣ G) [adj.IsQuillen] (X : C) :
    (Under.postAdjunctionLeft (Y := X) adj).IsQuillen := by
  let _ := IsQuillen.isLeftQuillen adj
  exact isQuillen_of_isLeftQuillen _

/-- Let `D` be a category with pushouts in which cofibrations and trivial fibrations, as well as
trivial cofibrations and fibrations, form weak factorization systems (for example a model
category). A Quillen adjunction `adj : F ⊣ G` and an object `Y : D` induce a Quillen adjunction
`Under.postAdjunctionRight adj` between `Under (G.obj Y)` and `Under Y`. Its right adjoint is
`Under.post G`; its left adjoint is `Under.post F` followed by pushout along
`adj.counit.app Y`. -/
instance isQuillen_underPostAdjunctionRight [CategoryWithFibrations D]
    [IsWeakFactorizationSystem (cofibrations D) (trivialFibrations D)]
    [IsWeakFactorizationSystem (trivialCofibrations D) (fibrations D)]
    [Limits.HasPushouts D] (adj : F ⊣ G) [adj.IsQuillen] (Y : D) :
    (Under.postAdjunctionRight (Y := Y) adj).IsQuillen := by
  let _ := IsQuillen.isLeftQuillen adj
  let _ := IsQuillen.isLeftQuillen (Under.mapPushoutAdj (adj.counit.app Y))
  exact isQuillen_of_isLeftQuillen _

end CategoryTheory.Adjunction
