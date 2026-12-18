/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.Relation
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Span.OfRelation
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.OplaxLax

/-!
# The span–relation adjunction

Taking the relation represented by a span is left adjoint to taking the span of related
pairs. The unit sends an apex element to the pair given by its legs; the counit says that
the relation represented by the span of a relation is contained in that relation.

The adjunctions on tight categories and on categories of loose arrows have matching frames.
The oplax comparisons of `SpanDbl.toRel.toOplax` are mates of the lax comparisons of
`RelDbl.toSpanLax`, giving an `OplaxLaxAdjunction`.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **45** (2004), no. 3, 193–240, §3.
-/

public section

universe u

namespace TauCeti.SpanDbl

open _root_.CategoryTheory _root_.CategoryTheory.Span
open PseudoDoubleCategoryStruct

/-- The unit of the span–relation adjunction sends each apex element to its pair of legs. -/
noncomputable def relationUnit :
    PrelaxDoubleFunctor.id (SpanDbl (Type u)) ⟶
      toRelPrelax.{u}.comp RelDbl.toSpanPrelax.{u} where
  app a := 𝟙 a
  naturality _ := by intros; rfl
  appLoose m := RelDbl.spanLift.{u} (toRelPrelax.{u}.mapLoose m) m (𝟙 _) (𝟙 _)
    fun p ↦ ⟨p, rfl, rfl⟩
  naturality_cell _ := (RelDbl.subsingleton_spanCell _ _ _ _).elim _ _

@[simp]
theorem relationUnit_app (a : SpanDbl (Type u)) : relationUnit.app a = 𝟙 a := (rfl)

/-- The apex map of the unit records the two legs of the span. -/
@[simp]
theorem relationUnit_appLoose_hom_apply {a b : SpanDbl (Type u)} (m : Loose a b)
    (p : m.apex) :
    (relationUnit.appLoose m).hom p = ⟨(m.l p, m.r p), ⟨p, rfl, rfl⟩⟩ := by
  dsimp only [relationUnit]
  exact RelDbl.spanLift_hom_apply.{u} _ _ _ _ _ _

/-- The counit evaluates a witness in the span of related pairs. -/
noncomputable def relationCounit :
    RelDbl.toSpanPrelax.{u}.comp toRelPrelax.{u} ⟶ PrelaxDoubleFunctor.id RelDbl.{u} where
  app X := 𝟙 X
  naturality _ := by intros; rfl
  appLoose R := RelDbl.cellMk fun x y ⟨p, hp, hq⟩ ↦ by
    exact hp ▸ hq ▸ p.property
  naturality_cell _ := @Subsingleton.elim _ (IsFlat.instSubsingletonCell (D := RelDbl.{u})) _ _

@[simp]
theorem relationCounit_app (X : RelDbl.{u}) : relationCounit.app X = 𝟙 X := (rfl)

private theorem relation_left_triangle_appLoose {a b : SpanDbl (Type u)} (m : Loose a b) :
    vcomp (toRelPrelax.{u}.mapCell (relationUnit.{u}.appLoose m))
      (relationCounit.{u}.appLoose (toRelPrelax.{u}.mapLoose m)) (by rfl) (by rfl) =
        cellId (toRelPrelax.{u}.mapLoose m) :=
  @Subsingleton.elim _ (IsFlat.instSubsingletonCell (D := RelDbl.{u})) _ _

private theorem relation_right_triangle_appLoose {X Y : RelDbl.{u}} (R : Loose X Y) :
    vcomp (relationUnit.{u}.appLoose (RelDbl.toSpanPrelax.{u}.mapLoose R))
      (RelDbl.toSpanPrelax.{u}.mapCell (relationCounit.{u}.appLoose R)) (by rfl) (by rfl) =
        cellId (RelDbl.toSpanPrelax.{u}.mapLoose R) :=
  (RelDbl.subsingleton_spanCell _ R _ _).elim _ _

/-- The compatible adjunctions on tight categories and on categories of loose arrows. -/
noncomputable def relationPrelaxAdjunction :
    PrelaxAdjunction toRelPrelax.{u} RelDbl.toSpanPrelax :=
  PrelaxAdjunction.ofPrelaxTightTrans _ _ relationUnit relationCounit
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_adj₀_unit :
    relationPrelaxAdjunction.{u}.adj₀.unit = relationUnit.{u}.toNatTrans := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_adj₀_unit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_adj₀_counit :
    relationPrelaxAdjunction.{u}.adj₀.counit = relationCounit.toNatTrans := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_adj₀_counit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_adj₁_unit :
    relationPrelaxAdjunction.{u}.adj₁.unit = relationUnit.{u}.toLooseArrowNatTrans := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_adj₁_unit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_adj₁_counit :
    relationPrelaxAdjunction.{u}.adj₁.counit = relationCounit.toLooseArrowNatTrans := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_adj₁_counit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_unit :
    relationPrelaxAdjunction.{u}.unit = relationUnit := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_unit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

@[simp]
theorem relationPrelaxAdjunction_counit :
    relationPrelaxAdjunction.{u}.counit = relationCounit := by
  exact PrelaxAdjunction.ofPrelaxTightTrans_counit toRelPrelax.{u} RelDbl.toSpanPrelax
    relationUnit relationCounit (fun _ ↦ rfl) (fun _ ↦ rfl)
    relation_left_triangle_appLoose relation_right_triangle_appLoose

/-- Taking the represented relation is oplax left adjoint to taking the span of related
pairs. The comparisons correspond under mates on the loose-arrow categories. -/
noncomputable def relationAdjunction :
    OplaxLaxAdjunction toRel.{u}.toOplax RelDbl.toSpanLax where
  toPrelaxAdjunction := relationPrelaxAdjunction
  mateEquiv_mapUnitNatTrans := by
    apply NatTrans.ext
    funext X
    refine LooseArrow.Hom.ext ?_ ?_ ?_
    -- Normalize tight frames before expanding the entire loose unit transformation.
    · simp [mateEquiv, Functor.whiskerRight, PrelaxAdjunction.adj₁_unit_app_left,
        -relationPrelaxAdjunction_adj₁_unit]
      -- Unit comparison frames and tight maps reduce to identity functions.
      rfl
    · simp [mateEquiv, Functor.whiskerRight, PrelaxAdjunction.adj₁_unit_app_right,
        -relationPrelaxAdjunction_adj₁_unit]
      -- Unit comparison frames and tight maps reduce to identity functions.
      rfl
    · exact (RelDbl.subsingleton_spanCell _ _ _ _).elim _ _
  mateEquiv_mapCompNatTrans := by
    -- Normalize the inherited prelax functors before simplifying the dependent pair frames.
    change mateEquiv relationPrelaxAdjunction.{u}.adjPair relationPrelaxAdjunction.{u}.adj₁
      toRel.{u}.toOplax.mapCompNatTrans = RelDbl.toSpanLax.{u}.mapCompNatTrans
    apply NatTrans.ext
    funext X
    refine LooseArrow.Hom.ext ?_ ?_ ?_
    -- Normalize tight frames before expanding the entire loose unit transformation.
    · simp [mateEquiv, Functor.whiskerRight, PrelaxAdjunction.adj₁_unit_app_left,
        -relationPrelaxAdjunction_adj₁_unit]
      -- Composition endpoints are the outer pair endpoints; tight maps are identity functions.
      rfl
    · simp [mateEquiv, Functor.whiskerRight, PrelaxAdjunction.adj₁_unit_app_right,
        -relationPrelaxAdjunction_adj₁_unit]
      -- Composition endpoints are the outer pair endpoints; tight maps are identity functions.
      rfl
    · exact (RelDbl.subsingleton_spanCell _ _ _ _).elim _ _

@[simp]
theorem relationAdjunction_toPrelaxAdjunction :
    relationAdjunction.{u}.toPrelaxAdjunction = relationPrelaxAdjunction := (rfl)

end TauCeti.SpanDbl
