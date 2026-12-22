/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.OplaxLax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo
import TauCeti.CategoryTheory.Adjunction.Mates

/-!
# Oplax–lax adjunctions between pseudo double functors

When `F : PseudoDoubleFunctor D E` and `G : PseudoDoubleFunctor E D` are pseudo double functors,
the mate conditions defining an oplax–lax adjunction `OplaxLaxAdjunction F.toOplax G.toLax` are
equivalent to asking that the underlying prelax unit lifts to a tight transformation
`PseudoDoubleFunctor.id D ⟶ F.comp G` (`OplaxLaxAdjunction.pseudoUnit`,
`OplaxLaxAdjunction.ofPseudoUnit`), and equivalently that the underlying prelax counit lifts to a
tight transformation `G.comp F ⟶ PseudoDoubleFunctor.id E` (`OplaxLaxAdjunction.pseudoCounit`,
`OplaxLaxAdjunction.ofPseudoCounit`).

## Main declarations

* `TauCeti.OplaxLaxAdjunction.pseudoUnit` and `TauCeti.OplaxLaxAdjunction.pseudoCounit`: the unit
  and counit tight transformations induced by an oplax–lax adjunction between pseudo double
  functors.
* `TauCeti.OplaxLaxAdjunction.ofPseudoUnit` and `TauCeti.OplaxLaxAdjunction.ofPseudoCounit`:
  reconstruction of an oplax–lax adjunction from a prelax adjunction whose unit or counit is a
  tight transformation of pseudo double functors.
* `TauCeti.PrelaxAdjunction.exists_pseudoUnit_iff_oplaxLax`,
  `TauCeti.PrelaxAdjunction.exists_pseudoCounit_iff_oplaxLax`, and
  `TauCeti.PrelaxAdjunction.exists_pseudoUnit_iff_exists_pseudoCounit`: equivalence between
  oplax–lax compatibility and unit/counit compatibility for a prelax adjunction of pseudo double
  functors.

## References

* M. Grandis and R. Paré, *Adjoint for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §4.1.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory
open scoped PseudoDoubleCategoryStruct

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

namespace OplaxLaxAdjunction

private theorem mateEquiv_iff_unit_compat_of_natIso
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    {A : Type*} [Category A] {B : Type*} [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adjA : L ⊣ R)
    {P : A ⥤ LooseArrow D} {Q : B ⥤ LooseArrow E}
    (e : L ⋙ Q ≅ P ⋙ F.mapLooseArrow)
    (ψ : R ⋙ P ⟶ Q ⋙ G.mapLooseArrow)
    (φ_id : P ⟶ P) (hφ_id : φ_id = 𝟙 P)
    (φ_comp : (L ⋙ R) ⋙ P ⟶ P ⋙ (F.mapLooseArrow ⋙ G.mapLooseArrow))
    (hφ_comp : φ_comp = Functor.whiskerLeft L ψ ≫ Functor.whiskerRight e.hom G.mapLooseArrow)
    (ηA : 𝟭 A ⟶ L ⋙ R) (hηA : ηA = adjA.unit) :
    mateEquiv adjA adj.adj₁ e.inv = ψ ↔
      ∀ x : A, φ_id.app x ≫ adj.unit.toLooseArrowNatTrans.app (P.obj x) =
        P.map (ηA.app x) ≫ φ_comp.app x := by
  refine (CategoryTheory.Adjunction.mateEquiv_eq_iff_unit_compat adjA adj.adj₁ e.symm ψ).trans
    (forall_congr' fun x => ?_)
  have hL : φ_id.app x ≫ adj.unit.toLooseArrowNatTrans.app (P.obj x) =
      adj.adj₁.unit.app (P.obj x) :=
    (congrArg₂ (· ≫ ·) (NatTrans.congr_app hφ_id x)
      (NatTrans.congr_app adj.unit_toLooseArrowNatTrans (P.obj x))).trans (Category.id_comp _)
  rw [hL, hφ_comp, hηA]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_inv]
  exact Iff.rfl

private theorem mateEquiv_iff_counit_compat_of_natIso
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    {A : Type*} [Category A] {B : Type*} [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (adjA : L ⊣ R)
    {P : A ⥤ LooseArrow D} {Q : B ⥤ LooseArrow E}
    (e : L ⋙ Q ≅ P ⋙ F.mapLooseArrow)
    (ψ : R ⋙ P ⟶ Q ⋙ G.mapLooseArrow)
    (φ_comp : (R ⋙ L) ⋙ Q ⟶ Q ⋙ (G.mapLooseArrow ⋙ F.mapLooseArrow))
    (hφ_comp : φ_comp = Functor.whiskerLeft R e.hom ≫ Functor.whiskerRight ψ F.mapLooseArrow)
    (φ_id : Q ⟶ Q) (hφ_id : φ_id = 𝟙 Q)
    (εA : R ⋙ L ⟶ 𝟭 B) (hεA : εA = adjA.counit) :
    mateEquiv adjA adj.adj₁ e.inv = ψ ↔
      ∀ y : B, φ_comp.app y ≫ adj.counit.toLooseArrowNatTrans.app (Q.obj y) =
        Q.map (εA.app y) ≫ φ_id.app y := by
  refine (CategoryTheory.Adjunction.mateEquiv_eq_iff_counit_compat adjA adj.adj₁ e.symm ψ).trans
    (forall_congr' fun y => ?_)
  have hL : φ_comp.app y ≫ adj.counit.toLooseArrowNatTrans.app (Q.obj y) =
      (e.symm.inv.app (R.obj y) ≫ F.mapLooseArrow.map (ψ.app y)) ≫
        adj.adj₁.counit.app (Q.obj y) :=
    congrArg₂ (· ≫ ·) (NatTrans.congr_app hφ_comp y)
      (NatTrans.congr_app adj.counit_toLooseArrowNatTrans (Q.obj y))
  have hR : Q.map (εA.app y) ≫ φ_id.app y = Q.map (adjA.counit.app y) :=
    (congrArg₂ (· ≫ ·) (congrArg Q.map (NatTrans.congr_app hεA y))
      (NatTrans.congr_app hφ_id y)).trans (Category.comp_id _)
  rw [hL, hR]
  exact Iff.rfl

private theorem mateEquiv_mapUnitNatTrans_iff_unit_mapUnit_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
      ∀ a : D,
        vcomp ((PseudoDoubleFunctor.id D).toLax.mapUnit a) (adj.unit.appLoose (looseId a))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (unitCell (adj.unit.app a)) ((F.comp G).toLax.mapUnit a)
            (Category.comp_id _) (Category.comp_id _) := by
  rw [← F.mapUnitNatIso_inv]
  refine (mateEquiv_iff_unit_compat_of_natIso adj adj.adj₀ F.mapUnitNatIso
    G.toLax.mapUnitNatTrans (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans ?_
    (F.comp G).toLax.mapUnitNatTrans ?_ adj.unit.toNatTrans adj.unit_toNatTrans).trans
    (forall_congr' fun a => ?_)
  · rw [← PseudoDoubleFunctor.mapUnitNatIso_hom, PseudoDoubleFunctor.id_mapUnitNatIso,
      Iso.refl_hom]
  · rw [← PseudoDoubleFunctor.mapUnitNatIso_hom (F.comp G), PseudoDoubleFunctor.comp_mapUnitNatIso,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      PseudoDoubleFunctor.mapUnitNatIso_hom, PseudoDoubleFunctor.mapUnitNatIso_hom]
  · exact (LaxTightTrans.mapUnit_compat_iff_looseArrow
      (F := (PseudoDoubleFunctor.id D).toLax) (G := (F.comp G).toLax) adj.unit a).symm

private theorem mateEquiv_mapCompNatTrans_iff_unit_mapComp_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans = G.toLax.mapCompNatTrans ↔
      ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
        vcomp ((PseudoDoubleFunctor.id D).toLax.mapComp m n) (adj.unit.appLoose (m ⊙ n))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (PseudoDoubleCategoryStruct.hcomp (adj.unit.appLoose m) (adj.unit.appLoose n))
              ((F.comp G).toLax.mapComp m n) (Category.comp_id _) (Category.comp_id _) := by
  rw [← F.mapCompNatIso_inv]
  refine (mateEquiv_iff_unit_compat_of_natIso adj adj.adjPair F.mapCompNatIso
    G.toLax.mapCompNatTrans (PseudoDoubleFunctor.id D).toLax.mapCompNatTrans ?_
    (F.comp G).toLax.mapCompNatTrans ?_ adj.unit.toComposablePairNatTrans
    adj.adjPair_unit.symm).trans ?_
  · rw [← PseudoDoubleFunctor.mapCompNatIso_hom, PseudoDoubleFunctor.id_mapCompNatIso,
      Iso.refl_hom]
  · rw [← PseudoDoubleFunctor.mapCompNatIso_hom (F.comp G), PseudoDoubleFunctor.comp_mapCompNatIso,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      PseudoDoubleFunctor.mapCompNatIso_hom, PseudoDoubleFunctor.mapCompNatIso_hom]
  · exact ⟨fun hu {a b c} m n => (LaxTightTrans.mapComp_compat_iff_looseArrow
        (F := (PseudoDoubleFunctor.id D).toLax) (G := (F.comp G).toLax) adj.unit m n).mpr
        (hu ⟨a, b, c, m, n⟩),
      fun hc ⟨a, b, c, m, n⟩ => (LaxTightTrans.mapComp_compat_iff_looseArrow
        (F := (PseudoDoubleFunctor.id D).toLax) (G := (F.comp G).toLax) adj.unit m n).mp
        (hc m n)⟩

private theorem mateEquiv_mapUnitNatTrans_iff_counit_mapUnit_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
      ∀ b : E,
        vcomp ((G.comp F).toLax.mapUnit b) (adj.counit.appLoose (looseId b))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (unitCell (adj.counit.app b)) ((PseudoDoubleFunctor.id E).toLax.mapUnit b)
            (Category.comp_id _) (Category.comp_id _) := by
  rw [← F.mapUnitNatIso_inv]
  refine (mateEquiv_iff_counit_compat_of_natIso adj adj.adj₀ F.mapUnitNatIso
    G.toLax.mapUnitNatTrans (G.comp F).toLax.mapUnitNatTrans ?_
    (PseudoDoubleFunctor.id E).toLax.mapUnitNatTrans ?_ adj.counit.toNatTrans
    adj.counit_toNatTrans).trans (forall_congr' fun b => ?_)
  · rw [← PseudoDoubleFunctor.mapUnitNatIso_hom (G.comp F), PseudoDoubleFunctor.comp_mapUnitNatIso,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      PseudoDoubleFunctor.mapUnitNatIso_hom, PseudoDoubleFunctor.mapUnitNatIso_hom]
  · rw [← PseudoDoubleFunctor.mapUnitNatIso_hom, PseudoDoubleFunctor.id_mapUnitNatIso,
      Iso.refl_hom]
  · exact (LaxTightTrans.mapUnit_compat_iff_looseArrow
      (F := (G.comp F).toLax) (G := (PseudoDoubleFunctor.id E).toLax) adj.counit b).symm

private theorem mateEquiv_mapCompNatTrans_iff_counit_mapComp_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans = G.toLax.mapCompNatTrans ↔
      ∀ {a b c : E} (m : Loose a b) (n : Loose b c),
        vcomp ((G.comp F).toLax.mapComp m n) (adj.counit.appLoose (m ⊙ n))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (PseudoDoubleCategoryStruct.hcomp (adj.counit.appLoose m)
              (adj.counit.appLoose n))
              ((PseudoDoubleFunctor.id E).toLax.mapComp m n)
              (Category.comp_id _) (Category.comp_id _) := by
  rw [← F.mapCompNatIso_inv]
  refine (mateEquiv_iff_counit_compat_of_natIso adj adj.adjPair F.mapCompNatIso
    G.toLax.mapCompNatTrans (G.comp F).toLax.mapCompNatTrans ?_
    (PseudoDoubleFunctor.id E).toLax.mapCompNatTrans ?_ adj.counit.toComposablePairNatTrans
    adj.adjPair_counit.symm).trans ?_
  · rw [← PseudoDoubleFunctor.mapCompNatIso_hom (G.comp F), PseudoDoubleFunctor.comp_mapCompNatIso,
      Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      PseudoDoubleFunctor.mapCompNatIso_hom, PseudoDoubleFunctor.mapCompNatIso_hom]
  · rw [← PseudoDoubleFunctor.mapCompNatIso_hom, PseudoDoubleFunctor.id_mapCompNatIso,
      Iso.refl_hom]
  · exact ⟨fun hc {a b c} m n => (LaxTightTrans.mapComp_compat_iff_looseArrow
        (F := (G.comp F).toLax) (G := (PseudoDoubleFunctor.id E).toLax) adj.counit m n).mpr
        (hc ⟨a, b, c, m, n⟩),
      fun hu ⟨a, b, c, m, n⟩ => (LaxTightTrans.mapComp_compat_iff_looseArrow
        (F := (G.comp F).toLax) (G := (PseudoDoubleFunctor.id E).toLax) adj.counit m n).mp
        (hu m n)⟩

/-- The unit of an oplax–lax adjunction between pseudo double functors lifts to a tight
transformation `PseudoDoubleFunctor.id D ⟶ F.comp G`. -/
def pseudoUnit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : PseudoDoubleFunctor.id D ⟶ F.comp G where
  __ := adj.unit
  mapUnit_compat a :=
    (mateEquiv_mapUnitNatTrans_iff_unit_mapUnit_compat adj.toPrelaxAdjunction).mp
      adj.mateEquiv_mapUnitNatTrans a
  mapComp_compat m n :=
    (mateEquiv_mapCompNatTrans_iff_unit_mapComp_compat adj.toPrelaxAdjunction).mp
      adj.mateEquiv_mapCompNatTrans m n

@[simp]
theorem pseudoUnit_toPrelaxTightTrans {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    adj.pseudoUnit.toPrelaxTightTrans = adj.unit :=
  (rfl)

theorem pseudoUnit_app {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) (a : D) :
    adj.pseudoUnit.app a = adj.adj₀.unit.app a :=
  (rfl)

theorem pseudoUnit_toLooseArrowNatTrans {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    adj.pseudoUnit.toPrelaxTightTrans.toLooseArrowNatTrans = adj.adj₁.unit :=
  adj.unit_toLooseArrowNatTrans

/-- The counit of an oplax–lax adjunction between pseudo double functors lifts to a tight
transformation `G.comp F ⟶ PseudoDoubleFunctor.id E`. -/
def pseudoCounit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : G.comp F ⟶ PseudoDoubleFunctor.id E where
  __ := adj.counit
  mapUnit_compat b :=
    (mateEquiv_mapUnitNatTrans_iff_counit_mapUnit_compat adj.toPrelaxAdjunction).mp
      adj.mateEquiv_mapUnitNatTrans b
  mapComp_compat m n :=
    (mateEquiv_mapCompNatTrans_iff_counit_mapComp_compat adj.toPrelaxAdjunction).mp
      adj.mateEquiv_mapCompNatTrans m n

@[simp]
theorem pseudoCounit_toPrelaxTightTrans {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    adj.pseudoCounit.toPrelaxTightTrans = adj.counit :=
  (rfl)

theorem pseudoCounit_app {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) (b : E) :
    adj.pseudoCounit.app b = adj.adj₀.counit.app b :=
  (rfl)

theorem pseudoCounit_toLooseArrowNatTrans {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D} (adj : OplaxLaxAdjunction F.toOplax G.toLax) :
    adj.pseudoCounit.toPrelaxTightTrans.toLooseArrowNatTrans = adj.adj₁.counit :=
  adj.counit_toLooseArrowNatTrans

/-- A prelax adjunction between pseudo double functors whose unit lifts to a tight
transformation `PseudoDoubleFunctor.id D ⟶ F.comp G` is an oplax–lax adjunction. -/
def ofPseudoUnit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    OplaxLaxAdjunction F.toOplax G.toLax where
  toPrelaxAdjunction := adj
  mateEquiv_mapUnitNatTrans :=
    (mateEquiv_mapUnitNatTrans_iff_unit_mapUnit_compat adj).mpr fun a => by
      rw [← hη]
      exact η.mapUnit_compat a
  mateEquiv_mapCompNatTrans :=
    (mateEquiv_mapCompNatTrans_iff_unit_mapComp_compat adj).mpr fun m n => by
      rw [← hη]
      exact η.mapComp_compat m n

@[simp]
theorem ofPseudoUnit_toPrelaxAdjunction {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    (ofPseudoUnit adj η hη).toPrelaxAdjunction = adj :=
  (rfl)

/-- A prelax adjunction between pseudo double functors whose counit lifts to a tight
transformation `G.comp F ⟶ PseudoDoubleFunctor.id E` is an oplax–lax adjunction. -/
def ofPseudoCounit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (ε : G.comp F ⟶ PseudoDoubleFunctor.id E) (hε : ε.toPrelaxTightTrans = adj.counit) :
    OplaxLaxAdjunction F.toOplax G.toLax where
  toPrelaxAdjunction := adj
  mateEquiv_mapUnitNatTrans :=
    (mateEquiv_mapUnitNatTrans_iff_counit_mapUnit_compat adj).mpr fun b => by
      rw [← hε]
      exact ε.mapUnit_compat b
  mateEquiv_mapCompNatTrans :=
    (mateEquiv_mapCompNatTrans_iff_counit_mapComp_compat adj).mpr fun m n => by
      rw [← hε]
      exact ε.mapComp_compat m n

@[simp]
theorem ofPseudoCounit_toPrelaxAdjunction {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (ε : G.comp F ⟶ PseudoDoubleFunctor.id E) (hε : ε.toPrelaxTightTrans = adj.counit) :
    (ofPseudoCounit adj ε hε).toPrelaxAdjunction = adj :=
  (rfl)

end OplaxLaxAdjunction

namespace PrelaxAdjunction

/-- A prelax adjunction between pseudo double functors extends to an oplax–lax adjunction iff
its unit lifts to a tight transformation `PseudoDoubleFunctor.id D ⟶ F.comp G`. -/
theorem exists_pseudoUnit_iff_oplaxLax {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    (∃ η : PseudoDoubleFunctor.id D ⟶ F.comp G, η.toPrelaxTightTrans = adj.unit) ↔
      ∃ adj' : OplaxLaxAdjunction F.toOplax G.toLax, adj'.toPrelaxAdjunction = adj :=
  ⟨fun ⟨η, hη⟩ => ⟨OplaxLaxAdjunction.ofPseudoUnit adj η hη, rfl⟩,
    fun ⟨adj', h⟩ => ⟨adj'.pseudoUnit, by subst h; rfl⟩⟩

/-- A prelax adjunction between pseudo double functors extends to an oplax–lax adjunction iff
its counit lifts to a tight transformation `G.comp F ⟶ PseudoDoubleFunctor.id E`. -/
theorem exists_pseudoCounit_iff_oplaxLax {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    (∃ ε : G.comp F ⟶ PseudoDoubleFunctor.id E, ε.toPrelaxTightTrans = adj.counit) ↔
      ∃ adj' : OplaxLaxAdjunction F.toOplax G.toLax, adj'.toPrelaxAdjunction = adj :=
  ⟨fun ⟨ε, hε⟩ => ⟨OplaxLaxAdjunction.ofPseudoCounit adj ε hε, rfl⟩,
    fun ⟨adj', h⟩ => ⟨adj'.pseudoCounit, by subst h; rfl⟩⟩

/-- For a prelax adjunction between pseudo double functors, lifting the unit to a tight
transformation is equivalent to lifting the counit. -/
theorem exists_pseudoUnit_iff_exists_pseudoCounit {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    (∃ η : PseudoDoubleFunctor.id D ⟶ F.comp G, η.toPrelaxTightTrans = adj.unit) ↔
      ∃ ε : G.comp F ⟶ PseudoDoubleFunctor.id E, ε.toPrelaxTightTrans = adj.counit :=
  adj.exists_pseudoUnit_iff_oplaxLax.trans adj.exists_pseudoCounit_iff_oplaxLax.symm

end PrelaxAdjunction

end

end TauCeti
