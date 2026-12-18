/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Transformation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Prelax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Adjunctions induced on span double categories

An ordinary adjunction induces compatible adjunctions on the tight categories and on the
categories of loose arrows of the span double categories. The unit and counit act on the two
endpoints and the apex of each span by their ordinary components.

When the left adjoint preserves pullbacks, both induced double functors are pseudo: the right
adjoint preserves pullbacks automatically. The lifted unit is a tight transformation, so the
compatible ordinary adjunctions give an adjunction in `DblCat`.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §4.1, for the compatible tight and
  loose-arrow description of adjunctions.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738,
  [arXiv:0706.1286v2](https://arxiv.org/abs/0706.1286v2), Examples 6.4 and 6.20, §8.
-/

public section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Adjunction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Span
open TauCeti TauCeti.SpanDbl
open PseudoDoubleCategoryStruct PseudoDoubleCategory

section

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {L : C ⥤ D} {R : D ⥤ C}

private theorem span_left_triangle (adj : L ⊣ R) (a : SpanDbl C) :
    (mapPrelax L).map ((mapNatTrans adj.unit).app a) ≫
      (mapNatTrans adj.counit).app ((mapPrelax L).obj a) = 𝟙 ((mapPrelax L).obj a) := by
  apply InducedCategory.hom_ext
  rw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom,
    mapNatTrans_app_hom, mapNatTrans_app_hom]
  exact adj.left_triangle_components a.of

private theorem span_right_triangle (adj : L ⊣ R) (a : SpanDbl D) :
    (mapNatTrans adj.unit).app ((mapPrelax R).obj a) ≫
      (mapPrelax R).map ((mapNatTrans adj.counit).app a) = 𝟙 ((mapPrelax R).obj a) := by
  apply InducedCategory.hom_ext
  rw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom,
    mapNatTrans_app_hom, mapNatTrans_app_hom]
  exact adj.right_triangle_components a.of

private theorem span_left_triangle_cell (adj : L ⊣ R) {a b : SpanDbl C} (m : Loose a b) :
    vcomp ((mapPrelax L).mapCell ((mapNatTrans adj.unit).appLoose m))
      ((mapNatTrans adj.counit).appLoose ((mapPrelax L).mapLoose m))
      (span_left_triangle adj a) (span_left_triangle adj b) =
        cellId ((mapPrelax L).mapLoose m) := by
  apply cell_ext
  apply (vcomp_hom _ _ _ _).trans
  simp only [mapPrelax_mapCell_hom, mapNatTrans_appLoose_hom, cellId_hom]
  dsimp only [mapPrelax, Span.map]
  exact adj.left_triangle_components m.apex

private theorem span_right_triangle_cell (adj : L ⊣ R) {a b : SpanDbl D} (m : Loose a b) :
    vcomp ((mapNatTrans adj.unit).appLoose ((mapPrelax R).mapLoose m))
      ((mapPrelax R).mapCell ((mapNatTrans adj.counit).appLoose m))
      (span_right_triangle adj a) (span_right_triangle adj b) =
        cellId ((mapPrelax R).mapLoose m) := by
  apply cell_ext
  apply (vcomp_hom _ _ _ _).trans
  simp only [mapPrelax_mapCell_hom, mapNatTrans_appLoose_hom, cellId_hom]
  dsimp only [mapPrelax, Span.map]
  exact adj.right_triangle_components m.apex

/-- An ordinary adjunction acts on span endpoints and apexes to give compatible tight and
loose-arrow adjunctions. No preservation of pullbacks by the left adjoint is needed here. -/
noncomputable def toSpanPrelax (adj : L ⊣ R) :
    PrelaxAdjunction (mapPrelax L) (mapPrelax R) :=
  PrelaxAdjunction.ofPrelaxTightTrans _ _
    (mapNatTrans adj.unit).toPrelaxTightTrans (mapNatTrans adj.counit).toPrelaxTightTrans
    (span_left_triangle adj) (span_right_triangle adj)
    (span_left_triangle_cell adj) (span_right_triangle_cell adj)

/-- The lifted prelax unit is the span transformation induced by the ordinary unit. -/
@[simp]
theorem toSpanPrelax_unit (adj : L ⊣ R) :
    (toSpanPrelax adj).unit = (mapNatTrans adj.unit).toPrelaxTightTrans :=
  PrelaxAdjunction.ofPrelaxTightTrans_unit _ _ _ _
    (span_left_triangle adj) (span_right_triangle adj)
    (span_left_triangle_cell adj) (span_right_triangle_cell adj)

/-- The lifted prelax counit is the span transformation induced by the ordinary counit. -/
@[simp]
theorem toSpanPrelax_counit (adj : L ⊣ R) :
    (toSpanPrelax adj).counit = (mapNatTrans adj.counit).toPrelaxTightTrans :=
  PrelaxAdjunction.ofPrelaxTightTrans_counit _ _ _ _
    (span_left_triangle adj) (span_right_triangle adj)
    (span_left_triangle_cell adj) (span_right_triangle_cell adj)

section Pseudo

variable [PreservesLimitsOfShape WalkingCospan L] [PreservesLimitsOfShape WalkingCospan R]

/-- The unit induced on span double categories, including compatibility with loose composition. -/
noncomputable def toSpanUnit (adj : L ⊣ R) :
    PseudoDoubleFunctor.id (SpanDbl C) ⟶ (mapPseudo L).comp (mapPseudo R) :=
  eqToHom mapPseudo_id.symm ≫ mapPseudoNatTrans adj.unit ≫ eqToHom (mapPseudo_comp L R)

/-- Forgetting the comparison compatibility recovers the unit of the induced prelax adjunction. -/
@[simp]
theorem toSpanUnit_toPrelaxTightTrans (adj : L ⊣ R) :
    (toSpanUnit adj).toPrelaxTightTrans = (toSpanPrelax adj).unit := by
  simp only [toSpanUnit, PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans,
    toSpanPrelax_unit]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- The counit induced on span double categories, including compatibility with loose composition. -/
noncomputable def toSpanCounit (adj : L ⊣ R) :
    (mapPseudo R).comp (mapPseudo L) ⟶ PseudoDoubleFunctor.id (SpanDbl D) :=
  eqToHom (mapPseudo_comp R L).symm ≫ mapPseudoNatTrans adj.counit ≫ eqToHom mapPseudo_id

/-- Forgetting the comparison compatibility recovers the counit of the induced prelax adjunction. -/
@[simp]
theorem toSpanCounit_toPrelaxTightTrans (adj : L ⊣ R) :
    (toSpanCounit adj).toPrelaxTightTrans = (toSpanPrelax adj).counit := by
  simp only [toSpanCounit, PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans,
    toSpanPrelax_counit]
  exact PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end Pseudo

end

section

variable {C D : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  [Category.{v₁} D] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C}
  [PreservesLimitsOfShape WalkingCospan L]

private noncomputable def spanData (adj : L ⊣ R) :
    letI := adj.isRightAdjoint
    DblCat.AdjunctionData (D := DblCat.of (SpanDbl C)) (E := DblCat.of (SpanDbl D))
      (mapPseudo L) (mapPseudo R) := by
  letI := adj.isRightAdjoint
  exact
    { tight := (toSpanPrelax adj).adj₀
      looseArrow := (toSpanPrelax adj).adj₁
      unit := toSpanUnit adj
      counit := toSpanCounit adj
      unit_tight := (congrArg PrelaxTightTrans.toNatTrans
        (toSpanUnit_toPrelaxTightTrans adj)).trans (toSpanPrelax adj).unit_toNatTrans
      counit_tight := (congrArg PrelaxTightTrans.toNatTrans
        (toSpanCounit_toPrelaxTightTrans adj)).trans (toSpanPrelax adj).counit_toNatTrans
      unit_looseArrow := (congrArg PrelaxTightTrans.toLooseArrowNatTrans
        (toSpanUnit_toPrelaxTightTrans adj)).trans (toSpanPrelax adj).unit_toLooseArrowNatTrans
      counit_looseArrow := (congrArg PrelaxTightTrans.toLooseArrowNatTrans
        (toSpanCounit_toPrelaxTightTrans adj)).trans
          (toSpanPrelax adj).counit_toLooseArrowNatTrans }

/-- A pullback-preserving left adjoint induces an adjunction of span double categories.
The right adjoint's preservation of pullbacks follows from the ordinary adjunction. -/
noncomputable def toSpan (adj : L ⊣ R) :
    letI := adj.isRightAdjoint
    @Bicategory.Adjunction DblCat _ (DblCat.of (SpanDbl C)) (DblCat.of (SpanDbl D))
      (mapPseudo L) (mapPseudo R) :=
  (spanData adj).toAdjunction

/-- The unit of the span double adjunction is induced by the ordinary unit. -/
@[simp]
theorem toSpan_unit (adj : L ⊣ R) :
    letI := adj.isRightAdjoint
    (toSpan adj).unit = toSpanUnit adj := by
  let := adj.isRightAdjoint
  exact (spanData adj).toAdjunction_unit

/-- The counit of the span double adjunction is induced by the ordinary counit. -/
@[simp]
theorem toSpan_counit (adj : L ⊣ R) :
    letI := adj.isRightAdjoint
    (toSpan adj).counit = toSpanCounit adj := by
  let := adj.isRightAdjoint
  exact (spanData adj).toAdjunction_counit

/-- The loose unit of the span double adjunction is the original unit at the apex. -/
@[simp]
theorem toSpan_unit_appLoose_hom (adj : L ⊣ R) {a b : SpanDbl C} (m : Loose a b) :
    FramedHom.hom ((toSpan adj).unit.appLoose m) = adj.unit.app m.apex := by
  let := adj.isRightAdjoint
  rw [toSpan_unit]
  exact (congrArg (fun τ ↦ FramedHom.hom (τ.appLoose m))
    (toSpanUnit_toPrelaxTightTrans adj)).trans
    ((congrArg (fun τ ↦ FramedHom.hom (τ.appLoose m)) (toSpanPrelax_unit adj)).trans
      (mapNatTrans_appLoose_hom _ _))

/-- The loose counit of the span double adjunction is the original counit at the apex. -/
@[simp]
theorem toSpan_counit_appLoose_hom (adj : L ⊣ R) {a b : SpanDbl D} (m : Loose a b) :
    FramedHom.hom ((toSpan adj).counit.appLoose m) = adj.counit.app m.apex := by
  let := adj.isRightAdjoint
  rw [toSpan_counit]
  exact (congrArg (fun τ ↦ FramedHom.hom (τ.appLoose m))
    (toSpanCounit_toPrelaxTightTrans adj)).trans
    ((congrArg (fun τ ↦ FramedHom.hom (τ.appLoose m)) (toSpanPrelax_counit adj)).trans
      (mapNatTrans_appLoose_hom _ _))

end

end CategoryTheory.Adjunction
