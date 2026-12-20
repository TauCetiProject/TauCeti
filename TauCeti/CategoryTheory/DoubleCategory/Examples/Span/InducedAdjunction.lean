/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Composition
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Transformation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.DblCat.Doctrinal
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Adjunctions induced on span double categories

An ordinary adjunction acts on the objects, legs and apexes of spans. Its unit and counit
therefore give compatible adjunctions on the tight category and the category of loose arrows.
If the left adjoint preserves pullbacks, both induced span double functors are pseudo, and
these adjunctions assemble into an adjunction in `TauCeti.DblCat`. The right adjoint preserves
pullbacks automatically.

## References

* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of
  Categories **20** (2008), no. 18, 650–738, Examples 6.4 and 6.20.
* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §4.1.
-/

public section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Adjunction

open CategoryTheory.Limits TauCeti TauCeti.SpanDbl
open TauCeti.PseudoDoubleCategoryStruct

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
  {L : C ⥤ D} {R : D ⥤ C}

-- The mapped identity and composite functors have definitionally equal endpoints.
-- erw allows the projection lemmas to use these endpoint identifications.
private theorem mapSpan_left_triangle_tight (adj : L ⊣ R) (a : SpanDbl C) :
    (mapPrelax L).map ((mapNatTrans adj.unit).app a) ≫
      (mapNatTrans adj.counit).app ((mapPrelax L).obj a) = 𝟙 ((mapPrelax L).obj a) := by
  apply InducedCategory.hom_ext
  erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapPrelax_map_hom,
    mapNatTrans_app_hom, mapNatTrans_app_hom]
  exact adj.left_triangle_components a.of

private theorem mapSpan_right_triangle_tight (adj : L ⊣ R) (b : SpanDbl D) :
    (mapNatTrans adj.unit).app ((mapPrelax R).obj b) ≫
      (mapPrelax R).map ((mapNatTrans adj.counit).app b) = 𝟙 ((mapPrelax R).obj b) := by
  apply InducedCategory.hom_ext
  erw [InducedCategory.comp_hom, InducedCategory.id_hom, mapNatTrans_app_hom,
    mapPrelax_map_hom, mapNatTrans_app_hom]
  exact adj.right_triangle_components b.of

private theorem mapSpan_left_triangle_cell (adj : L ⊣ R) {a b : SpanDbl C} (m : Loose a b) :
    vcomp ((mapPrelax L).mapCell ((mapNatTrans adj.unit).appLoose m))
      ((mapNatTrans adj.counit).appLoose ((mapPrelax L).mapLoose m))
      (mapSpan_left_triangle_tight adj a) (mapSpan_left_triangle_tight adj b) =
        cellId ((mapPrelax L).mapLoose m) := by
  -- Cell extensionality reduces the loose triangle to the triangle at the apex.
  apply SpanDbl.cell_ext
  erw [vcomp_hom, mapPrelax_mapCell_hom, mapNatTrans_appLoose_hom,
    mapNatTrans_appLoose_hom, cellId_hom]
  exact adj.left_triangle_components m.apex

private theorem mapSpan_right_triangle_cell (adj : L ⊣ R) {a b : SpanDbl D} (n : Loose a b) :
    vcomp ((mapNatTrans adj.unit).appLoose ((mapPrelax R).mapLoose n))
      ((mapPrelax R).mapCell ((mapNatTrans adj.counit).appLoose n))
      (mapSpan_right_triangle_tight adj a) (mapSpan_right_triangle_tight adj b) =
        cellId ((mapPrelax R).mapLoose n) := by
  apply SpanDbl.cell_ext
  erw [vcomp_hom, mapPrelax_mapCell_hom, mapNatTrans_appLoose_hom,
    mapNatTrans_appLoose_hom, cellId_hom]
  exact adj.right_triangle_components n.apex

/-- An adjunction induces compatible adjunctions on the tight and loose-arrow categories of
spans, without any pullback-preservation assumption on its left adjoint. -/
noncomputable def mapSpanPrelax (adj : L ⊣ R) :
    PrelaxAdjunction (mapPrelax L) (mapPrelax R) :=
  PrelaxAdjunction.ofPrelaxTightTrans (mapPrelax L) (mapPrelax R)
    (mapNatTrans adj.unit).toPrelaxTightTrans (mapNatTrans adj.counit).toPrelaxTightTrans
    (mapSpan_left_triangle_tight adj) (mapSpan_right_triangle_tight adj)
    (mapSpan_left_triangle_cell adj) (mapSpan_right_triangle_cell adj)

/-- The unit of the span prelax adjunction is induced by the original unit. -/
@[simp]
theorem mapSpanPrelax_unit (adj : L ⊣ R) :
    adj.mapSpanPrelax.unit = (mapNatTrans adj.unit).toPrelaxTightTrans := by
  unfold mapSpanPrelax
  exact PrelaxAdjunction.ofPrelaxTightTrans_unit _ _ _ _
    (mapSpan_left_triangle_tight adj) (mapSpan_right_triangle_tight adj)
    (mapSpan_left_triangle_cell adj) (mapSpan_right_triangle_cell adj)

/-- The counit of the span prelax adjunction is induced by the original counit. -/
@[simp]
theorem mapSpanPrelax_counit (adj : L ⊣ R) :
    adj.mapSpanPrelax.counit = (mapNatTrans adj.counit).toPrelaxTightTrans := by
  unfold mapSpanPrelax
  exact PrelaxAdjunction.ofPrelaxTightTrans_counit _ _ _ _
    (mapSpan_left_triangle_tight adj) (mapSpan_right_triangle_tight adj)
    (mapSpan_left_triangle_cell adj) (mapSpan_right_triangle_cell adj)

/-- With a pullback-preserving left adjoint, the induced span adjunction is an oplax–lax
adjunction between the canonical pseudo double functors. -/
noncomputable def mapSpanOplaxLax (adj : L ⊣ R) [PreservesLimitsOfShape WalkingCospan L] :
    letI := adj.isRightAdjoint
    OplaxLaxAdjunction (mapPseudo L).toOplax (mapPseudo R).toLax := by
  letI := adj.isRightAdjoint
  let η : PseudoDoubleFunctor.id (SpanDbl C) ⟶ (mapPseudo L).comp (mapPseudo R) :=
    eqToHom mapPseudo_id.symm ≫ mapPseudoNatTrans adj.unit ≫ eqToHom (mapPseudo_comp L R)
  refine OplaxLaxAdjunction.ofPseudoUnit adj.mapSpanPrelax η ?_
  dsimp only [η]
  simp only [PseudoDoubleFunctor.comp_toPrelaxTightTrans,
    PseudoDoubleFunctor.eqToHom_toPrelaxTightTrans, mapPseudoNatTrans_toPrelaxTightTrans]
  exact (PrelaxTightTrans.eqToHom_comp_comp_eqToHom _ _ (fun _ ↦ HEq.rfl)
    (fun _ ↦ HEq.rfl)).trans (mapSpanPrelax_unit adj).symm

/-- Forgetting the comparison-cell compatibility recovers the componentwise span adjunction. -/
@[simp]
theorem mapSpanOplaxLax_toPrelaxAdjunction (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    adj.mapSpanOplaxLax.toPrelaxAdjunction = adj.mapSpanPrelax := by
  unfold mapSpanOplaxLax
  erw [OplaxLaxAdjunction.ofPseudoUnit_toPrelaxAdjunction]

section Bundled

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D]
  [HasPullbacks C] [HasPullbacks D] {L : C ⥤ D} {R : D ⥤ C}

/-- An adjunction whose left adjoint preserves pullbacks induces an adjunction of span
double categories in `DblCat`. No preservation assumption is required on the right adjoint. -/
noncomputable def mapSpan (adj : L ⊣ R) [PreservesLimitsOfShape WalkingCospan L] :
    letI := adj.isRightAdjoint
    @Bicategory.Adjunction DblCat _ (DblCat.of (SpanDbl C)) (DblCat.of (SpanDbl D))
      (mapPseudo L) (mapPseudo R) := by
  letI := adj.isRightAdjoint
  exact DblCat.adjunctionOfOplaxLax adj.mapSpanOplaxLax

/-- The unit of the induced double adjunction acts by the original unit on endpoints and
apexes. -/
@[simp]
theorem mapSpan_unit_toPrelaxTightTrans (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    adj.mapSpan.unit.toPrelaxTightTrans = (mapNatTrans adj.unit).toPrelaxTightTrans := by
  rw [mapSpan, DblCat.adjunctionOfOplaxLax_unit]
  exact (OplaxLaxAdjunction.pseudoUnit_toPrelaxTightTrans adj.mapSpanOplaxLax).trans
    ((congrArg PrelaxAdjunction.unit (mapSpanOplaxLax_toPrelaxAdjunction adj)).trans
      (mapSpanPrelax_unit adj))

/-- The counit of the induced double adjunction acts by the original counit on endpoints and
apexes. -/
@[simp]
theorem mapSpan_counit_toPrelaxTightTrans (adj : L ⊣ R)
    [PreservesLimitsOfShape WalkingCospan L] :
    adj.mapSpan.counit.toPrelaxTightTrans = (mapNatTrans adj.counit).toPrelaxTightTrans := by
  rw [mapSpan, DblCat.adjunctionOfOplaxLax_counit]
  exact (OplaxLaxAdjunction.pseudoCounit_toPrelaxTightTrans adj.mapSpanOplaxLax).trans
    ((congrArg PrelaxAdjunction.counit (mapSpanOplaxLax_toPrelaxAdjunction adj)).trans
      (mapSpanPrelax_counit adj))

end Bundled

end CategoryTheory.Adjunction
