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

private theorem mateEquiv_mapUnitNatTrans_iff_unit_mapUnit_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
      ∀ a : D,
        vcomp ((PseudoDoubleFunctor.id D).toLax.mapUnit a) (adj.unit.appLoose (looseId a))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (unitCell (adj.unit.app a)) ((F.comp G).toLax.mapUnit a)
            (Category.comp_id _) (Category.comp_id _) := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  let e : PseudoDoubleCategory.unit D ⋙ F.toOplax.mapLooseArrow ≅
      F.toOplax.toFunctor ⋙ PseudoDoubleCategory.unit E :=
    ⟨F.toOplax.mapUnitNatTrans, F.toLax.mapUnitNatTrans,
      F.toOplax_mapUnitNatTrans_comp_toLax, F.toLax_mapUnitNatTrans_comp_toOplax⟩
  have hm :
      mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
        ∀ a : D,
          adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) =
            (PseudoDoubleCategory.unit D).map (adj.adj₀.unit.app a) ≫
              G.toLax.mapUnitNatTrans.app (F.obj a) ≫
                G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    CategoryTheory.Adjunction.mateEquiv_eq_iff_unit_compat adj'.adj₀ adj'.adj₁ e
      G.toLax.mapUnitNatTrans
  refine hm.trans (forall_congr' fun a => ?_)
  refine .trans ?_ (LaxTightTrans.mapUnit_compat_iff_looseArrow
    (F := (PseudoDoubleFunctor.id D).toLax) (G := (F.comp G).toLax) adj.unit a).symm
  have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := D)) a
  have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans F G) a
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
  have h3 := NatTrans.congr_app adj.unit_toLooseArrowNatTrans
    ((PseudoDoubleCategory.unit D).obj a)
  have h4 := NatTrans.congr_app adj.unit_toNatTrans a
  have hL :
      (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans.app a ≫
          (PrelaxTightTrans.toLooseArrowNatTrans
            (F := (PseudoDoubleFunctor.id D).toLax.toPrelaxDoubleFunctor)
            (G := (F.comp G).toLax.toPrelaxDoubleFunctor) adj.unit).app
            ((PseudoDoubleCategory.unit D).obj a) =
        adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) :=
    (congrArg₂ (· ≫ ·) h1 h3).trans (Category.id_comp _)
  have hR :
      (PseudoDoubleCategory.unit D).map (adj.unit.app a) ≫
          (F.comp G).toLax.mapUnitNatTrans.app a =
        (PseudoDoubleCategory.unit D).map (adj.adj₀.unit.app a) ≫
          G.toLax.mapUnitNatTrans.app (F.obj a) ≫
            G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.unit D).map h4) h2
  exact ⟨fun hu => (hL.trans hu).trans hR.symm, fun hc => (hL.symm.trans hc).trans hR⟩

private theorem mateEquiv_mapCompNatTrans_iff_unit_mapComp_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans = G.toLax.mapCompNatTrans ↔
      ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
        vcomp ((PseudoDoubleFunctor.id D).toLax.mapComp m n) (adj.unit.appLoose (m ⊙ n))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (PseudoDoubleCategoryStruct.hcomp (adj.unit.appLoose m) (adj.unit.appLoose n))
              ((F.comp G).toLax.mapComp m n) (Category.comp_id _) (Category.comp_id _) := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  let e : PseudoDoubleCategory.hcompFunctor D ⋙ F.toOplax.mapLooseArrow ≅
      F.toOplax.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E :=
    ⟨F.toOplax.mapCompNatTrans, F.toLax.mapCompNatTrans,
      F.toOplax_mapCompNatTrans_comp_toLax, F.toLax_mapCompNatTrans_comp_toOplax⟩
  have hm :
      mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans = G.toLax.mapCompNatTrans ↔
        ∀ X : LooseArrow.ComposablePair D,
          adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj X) =
            (PseudoDoubleCategory.hcompFunctor D).map (adj.adjPair.unit.app X) ≫
              G.toLax.mapCompNatTrans.app (F.mapComposablePair.obj X) ≫
                G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app X) :=
    CategoryTheory.Adjunction.mateEquiv_eq_iff_unit_compat adj'.adjPair adj'.adj₁ e
      G.toLax.mapCompNatTrans
  have key : ∀ {a b c : D} (m : Loose a b) (n : Loose b c),
      (adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩) =
        (PseudoDoubleCategory.hcompFunctor D).map (adj.adjPair.unit.app ⟨a, b, c, m, n⟩) ≫
          G.toLax.mapCompNatTrans.app (F.mapComposablePair.obj ⟨a, b, c, m, n⟩) ≫
            G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩)) ↔
        vcomp ((PseudoDoubleFunctor.id D).toLax.mapComp m n) (adj.unit.appLoose (m ⊙ n))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (PseudoDoubleCategoryStruct.hcomp (adj.unit.appLoose m) (adj.unit.appLoose n))
              ((F.comp G).toLax.mapComp m n) (Category.comp_id _) (Category.comp_id _) := by
    intro a b c m n
    refine .trans ?_ (LaxTightTrans.mapComp_compat_iff_looseArrow
      (F := (PseudoDoubleFunctor.id D).toLax) (G := (F.comp G).toLax) adj.unit m n).symm
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := D))
      ⟨a, b, c, m, n⟩
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans F G)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
    have h3 := NatTrans.congr_app adj.unit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩)
    have h4 := NatTrans.congr_app adj.adjPair_unit.symm ⟨a, b, c, m, n⟩
    have hL :
        (PseudoDoubleFunctor.id D).toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩ ≫
            (PrelaxTightTrans.toLooseArrowNatTrans
              (F := (PseudoDoubleFunctor.id D).toLax.toPrelaxDoubleFunctor)
              (G := (F.comp G).toLax.toPrelaxDoubleFunctor) adj.unit).app
              ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩) =
          adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩) :=
      (congrArg₂ (· ≫ ·) h1 h3).trans (Category.id_comp _)
    have hR :
        (PseudoDoubleCategory.hcompFunctor D).map
            ((PrelaxTightTrans.toComposablePairNatTrans
              (F := (PseudoDoubleFunctor.id D).toLax.toPrelaxDoubleFunctor)
              (G := (F.comp G).toLax.toPrelaxDoubleFunctor) adj.unit).app ⟨a, b, c, m, n⟩) ≫
            (F.comp G).toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩ =
          (PseudoDoubleCategory.hcompFunctor D).map (adj.adjPair.unit.app ⟨a, b, c, m, n⟩) ≫
            G.toLax.mapCompNatTrans.app (F.mapComposablePair.obj ⟨a, b, c, m, n⟩) ≫
              G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩) :=
      congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.hcompFunctor D).map h4) h2
    exact ⟨fun hu => (hL.trans hu).trans hR.symm, fun hc => (hL.symm.trans hc).trans hR⟩
  exact hm.trans ⟨fun hu {a b c} m n => (key m n).mp (hu ⟨a, b, c, m, n⟩),
    fun hc ⟨a, b, c, m, n⟩ => (key m n).mpr (hc m n)⟩

private theorem mateEquiv_mapUnitNatTrans_iff_counit_mapUnit_compat
    {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor) :
    mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
      ∀ b : E,
        vcomp ((G.comp F).toLax.mapUnit b) (adj.counit.appLoose (looseId b))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (unitCell (adj.counit.app b)) ((PseudoDoubleFunctor.id E).toLax.mapUnit b)
            (Category.comp_id _) (Category.comp_id _) := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  let e : PseudoDoubleCategory.unit D ⋙ F.toOplax.mapLooseArrow ≅
      F.toOplax.toFunctor ⋙ PseudoDoubleCategory.unit E :=
    ⟨F.toOplax.mapUnitNatTrans, F.toLax.mapUnitNatTrans,
      F.toOplax_mapUnitNatTrans_comp_toLax, F.toLax_mapUnitNatTrans_comp_toOplax⟩
  have hm :
      mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans = G.toLax.mapUnitNatTrans ↔
        ∀ b : E,
          (F.toLax.mapUnitNatTrans.app (G.obj b) ≫
              F.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b)) ≫
            adj.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) =
            (PseudoDoubleCategory.unit E).map (adj.adj₀.counit.app b) :=
    CategoryTheory.Adjunction.mateEquiv_eq_iff_counit_compat adj'.adj₀ adj'.adj₁ e
      G.toLax.mapUnitNatTrans
  refine hm.trans (forall_congr' fun b => ?_)
  refine .trans ?_ (LaxTightTrans.mapUnit_compat_iff_looseArrow
    (F := (G.comp F).toLax) (G := (PseudoDoubleFunctor.id E).toLax) adj.counit b).symm
  have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans G F) b
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
  have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := E)) b
  have h3 := NatTrans.congr_app adj.counit_toLooseArrowNatTrans
    ((PseudoDoubleCategory.unit E).obj b)
  have h4 := NatTrans.congr_app adj.counit_toNatTrans b
  have hL :
      (G.comp F).toLax.mapUnitNatTrans.app b ≫
          (PrelaxTightTrans.toLooseArrowNatTrans
            (F := (G.comp F).toLax.toPrelaxDoubleFunctor)
            (G := (PseudoDoubleFunctor.id E).toLax.toPrelaxDoubleFunctor) adj.counit).app
            ((PseudoDoubleCategory.unit E).obj b) =
        (F.toLax.mapUnitNatTrans.app (G.obj b) ≫
            F.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b)) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) :=
    congrArg₂ (· ≫ ·) h1 h3
  have hR :
      (PseudoDoubleCategory.unit E).map (adj.counit.app b) ≫
          (PseudoDoubleFunctor.id E).toLax.mapUnitNatTrans.app b =
        (PseudoDoubleCategory.unit E).map (adj.adj₀.counit.app b) :=
    (congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.unit E).map h4) h2).trans
      (Category.comp_id _)
  exact ⟨fun hc => (hL.trans hc).trans hR.symm, fun hu => (hL.symm.trans hu).trans hR⟩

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
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  let e : PseudoDoubleCategory.hcompFunctor D ⋙ F.toOplax.mapLooseArrow ≅
      F.toOplax.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E :=
    ⟨F.toOplax.mapCompNatTrans, F.toLax.mapCompNatTrans,
      F.toOplax_mapCompNatTrans_comp_toLax, F.toLax_mapCompNatTrans_comp_toOplax⟩
  have hm :
      mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans = G.toLax.mapCompNatTrans ↔
        ∀ Y : LooseArrow.ComposablePair E,
          (F.toLax.mapCompNatTrans.app (G.mapComposablePair.obj Y) ≫
              F.mapLooseArrow.map (G.toLax.mapCompNatTrans.app Y)) ≫
            adj.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj Y) =
            (PseudoDoubleCategory.hcompFunctor E).map (adj.adjPair.counit.app Y) :=
    CategoryTheory.Adjunction.mateEquiv_eq_iff_counit_compat adj'.adjPair adj'.adj₁ e
      G.toLax.mapCompNatTrans
  have key : ∀ {a b c : E} (m : Loose a b) (n : Loose b c),
      ((F.toLax.mapCompNatTrans.app (G.mapComposablePair.obj ⟨a, b, c, m, n⟩) ≫
          F.mapLooseArrow.map (G.toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩)) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩) =
        (PseudoDoubleCategory.hcompFunctor E).map (adj.adjPair.counit.app ⟨a, b, c, m, n⟩)) ↔
        vcomp ((G.comp F).toLax.mapComp m n) (adj.counit.appLoose (m ⊙ n))
            (Category.id_comp _) (Category.id_comp _) =
          vcomp (PseudoDoubleCategoryStruct.hcomp (adj.counit.appLoose m)
              (adj.counit.appLoose n))
              ((PseudoDoubleFunctor.id E).toLax.mapComp m n)
              (Category.comp_id _) (Category.comp_id _) := by
    intro a b c m n
    refine .trans ?_ (LaxTightTrans.mapComp_compat_iff_looseArrow
      (F := (G.comp F).toLax) (G := (PseudoDoubleFunctor.id E).toLax) adj.counit m n).symm
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans G F)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := E))
      ⟨a, b, c, m, n⟩
    have h3 := NatTrans.congr_app adj.counit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩)
    have h4 := NatTrans.congr_app adj.adjPair_counit.symm ⟨a, b, c, m, n⟩
    have hL :
        (G.comp F).toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩ ≫
            (PrelaxTightTrans.toLooseArrowNatTrans
              (F := (G.comp F).toLax.toPrelaxDoubleFunctor)
              (G := (PseudoDoubleFunctor.id E).toLax.toPrelaxDoubleFunctor) adj.counit).app
              ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩) =
          (F.toLax.mapCompNatTrans.app (G.mapComposablePair.obj ⟨a, b, c, m, n⟩) ≫
              F.mapLooseArrow.map (G.toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩)) ≫
            adj.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩) :=
      congrArg₂ (· ≫ ·) h1 h3
    have hR :
        (PseudoDoubleCategory.hcompFunctor E).map
            ((PrelaxTightTrans.toComposablePairNatTrans
              (F := (G.comp F).toLax.toPrelaxDoubleFunctor)
              (G := (PseudoDoubleFunctor.id E).toLax.toPrelaxDoubleFunctor) adj.counit).app
              ⟨a, b, c, m, n⟩) ≫
            (PseudoDoubleFunctor.id E).toLax.mapCompNatTrans.app ⟨a, b, c, m, n⟩ =
          (PseudoDoubleCategory.hcompFunctor E).map (adj.adjPair.counit.app ⟨a, b, c, m, n⟩) :=
      (congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.hcompFunctor E).map h4) h2).trans
        (Category.comp_id _)
    exact ⟨fun hc => (hL.trans hc).trans hR.symm, fun hu => (hL.symm.trans hu).trans hR⟩
  exact hm.trans ⟨fun hc {a b c} m n => (key m n).mp (hc ⟨a, b, c, m, n⟩),
    fun hu ⟨a, b, c, m, n⟩ => (key m n).mpr (hu m n)⟩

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
