/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.OplaxLax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.TightTrans.Pseudo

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

namespace PseudoDoubleFunctor

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- Left-composing the lax and oplax unit comparison transformations gives `𝟙`. -/
@[simp]
theorem toLax_mapUnitNatTrans_comp_toOplax (F : PseudoDoubleFunctor D E) :
    F.toLax.mapUnitNatTrans ≫ F.toOplax.mapUnitNatTrans =
      𝟙 (F.toFunctor ⋙ PseudoDoubleCategory.unit E) := by
  apply NatTrans.ext
  funext a
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [LaxDoubleFunctor.mapUnitNatTrans_app, OplaxDoubleFunctor.mapUnitNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.hom_inv_id _)
    (Iso.hom_inv_id _)).trans (heq_of_eq (F.mapUnit a).hom_inv_id)

/-- Left-composing the oplax and lax unit comparison transformations gives `𝟙`. -/
@[simp]
theorem toOplax_mapUnitNatTrans_comp_toLax (F : PseudoDoubleFunctor D E) :
    F.toOplax.mapUnitNatTrans ≫ F.toLax.mapUnitNatTrans =
      𝟙 (PseudoDoubleCategory.unit D ⋙ F.mapLooseArrow) := by
  apply NatTrans.ext
  funext a
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [OplaxDoubleFunctor.mapUnitNatTrans_app, LaxDoubleFunctor.mapUnitNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.inv_hom_id _)
    (Iso.inv_hom_id _)).trans (heq_of_eq (F.mapUnit a).inv_hom_id)

/-- Left-composing the lax and oplax composition comparison transformations gives `𝟙`. -/
@[simp]
theorem toLax_mapCompNatTrans_comp_toOplax (F : PseudoDoubleFunctor D E) :
    F.toLax.mapCompNatTrans ≫ F.toOplax.mapCompNatTrans =
      𝟙 (F.mapComposablePair ⋙ PseudoDoubleCategory.hcompFunctor E) := by
  apply NatTrans.ext
  funext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [LaxDoubleFunctor.mapCompNatTrans_app, OplaxDoubleFunctor.mapCompNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.hom_inv_id _)
    (Iso.hom_inv_id _)).trans (heq_of_eq (F.mapComp X.fstLoose X.sndLoose).hom_inv_id)

/-- Left-composing the oplax and lax composition comparison transformations gives `𝟙`. -/
@[simp]
theorem toOplax_mapCompNatTrans_comp_toLax (F : PseudoDoubleFunctor D E) :
    F.toOplax.mapCompNatTrans ≫ F.toLax.mapCompNatTrans =
      𝟙 (PseudoDoubleCategory.hcompFunctor D ⋙ F.mapLooseArrow) := by
  apply NatTrans.ext
  funext X
  dsimp only [NatTrans.comp_app, NatTrans.id_app, toLax, toOplax]
  rw [OplaxDoubleFunctor.mapCompNatTrans_app, LaxDoubleFunctor.mapCompNatTrans_app]
  refine LooseArrow.Hom.ext' (Category.id_comp _) (Category.id_comp _) ?_
  exact (PseudoDoubleCategory.vcomp_heq_vcomp _ _ rfl rfl (Iso.inv_hom_id _)
    (Iso.inv_hom_id _)).trans (heq_of_eq (F.mapComp X.fstLoose X.sndLoose).inv_hom_id)

end PseudoDoubleFunctor

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

namespace OplaxLaxAdjunction

private theorem id_toLax_mapUnitNatTrans :
    (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans = 𝟙 (PseudoDoubleCategory.unit D) := by
  have h := congr_arg_heq LaxDoubleFunctor.mapUnitNatTrans (PseudoDoubleFunctor.id_toLax (D := D))
  exact (eq_of_heq h).trans LaxDoubleFunctor.id_mapUnitNatTrans

private theorem id_toLax_mapCompNatTrans :
    (PseudoDoubleFunctor.id D).toLax.mapCompNatTrans =
      𝟙 (PseudoDoubleCategory.hcompFunctor D) := by
  have h := congr_arg_heq LaxDoubleFunctor.mapCompNatTrans (PseudoDoubleFunctor.id_toLax (D := D))
  exact (eq_of_heq h).trans LaxDoubleFunctor.id_mapCompNatTrans

private theorem comp_toLax_mapUnitNatTrans (F : PseudoDoubleFunctor D E)
    (G : PseudoDoubleFunctor E D) :
    (F.comp G).toLax.mapUnitNatTrans =
      Functor.whiskerLeft F.toLax.toFunctor G.toLax.mapUnitNatTrans ≫
        Functor.whiskerRight F.toLax.mapUnitNatTrans G.toLax.mapLooseArrow := by
  have h := congr_arg_heq LaxDoubleFunctor.mapUnitNatTrans (PseudoDoubleFunctor.comp_toLax F G)
  exact (eq_of_heq h).trans (LaxDoubleFunctor.comp_mapUnitNatTrans F.toLax G.toLax)

private theorem comp_toLax_mapCompNatTrans (F : PseudoDoubleFunctor D E)
    (G : PseudoDoubleFunctor E D) :
    (F.comp G).toLax.mapCompNatTrans =
      Functor.whiskerLeft F.toLax.mapComposablePair G.toLax.mapCompNatTrans ≫
        Functor.whiskerRight F.toLax.mapCompNatTrans G.toLax.mapLooseArrow := by
  have h := congr_arg_heq LaxDoubleFunctor.mapCompNatTrans (PseudoDoubleFunctor.comp_toLax F G)
  exact (eq_of_heq h).trans (LaxDoubleFunctor.comp_mapCompNatTrans F.toLax G.toLax)

private theorem pseudoUnit_mapUnit_compat {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D} (adj : OplaxLaxAdjunction F.toOplax G.toLax) (a : D) :
    vcomp ((PseudoDoubleFunctor.id D).toLax.mapUnit a) (adj.unit.appLoose (looseId a))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitCell (adj.unit.app a)) ((F.comp G).toLax.mapUnit a)
        (Category.comp_id _) (Category.comp_id _) := by
  refine (LaxTightTrans.mapUnit_compat_iff_looseArrow (F := (PseudoDoubleFunctor.id D).toLax)
    (G := (F.comp G).toLax) adj.unit a).mpr ?_
  have hL : (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans.app a =
      𝟙 ((PseudoDoubleCategory.unit D).obj a) := NatTrans.congr_app id_toLax_mapUnitNatTrans a
  have hR : (F.comp G).toLax.mapUnitNatTrans.app a =
      G.toLax.mapUnitNatTrans.app (F.toOplax.obj a) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    NatTrans.congr_app (comp_toLax_mapUnitNatTrans F G) a
  have hunit : adj.unit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit D).obj a) =
      adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) :=
    NatTrans.congr_app adj.unit_toLooseArrowNatTrans _
  have hm := unit_mateEquiv adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans a
  rw [adj.mateEquiv_mapUnitNatTrans] at hm
  have hid : G.toLax.mapLooseArrow.map
        (F.toOplax.mapUnitNatTrans.app a ≫ F.toLax.mapUnitNatTrans.app a) =
      𝟙 (G.toLax.mapLooseArrow.obj
        ((PseudoDoubleCategory.unit D ⋙ F.toOplax.mapLooseArrow).obj a)) :=
    (congrArg G.toLax.mapLooseArrow.map
      (NatTrans.congr_app F.toOplax_mapUnitNatTrans_comp_toLax a)).trans
      (G.toLax.mapLooseArrow.map_id _)
  have hstep := congrArg (· ≫ G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a)) hm.symm
  have hlhs : (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans.app a ≫
        adj.unit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit D).obj a) =
      adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) :=
    (congrArg₂ (· ≫ ·) hL hunit).trans (Category.id_comp _)
  have hmid : adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) =
      (adj.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) ≫
        G.toLax.mapLooseArrow.map (F.toOplax.mapUnitNatTrans.app a)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    (Category.comp_id _).symm.trans ((congrArg (adj.adj₁.unit.app _ ≫ ·) hid.symm).trans
      ((congrArg (adj.adj₁.unit.app _ ≫ ·) (G.toLax.mapLooseArrow.map_comp _ _)).trans
        (Category.assoc _ _ _).symm))
  have hrhs : ((PseudoDoubleCategory.unit D).map (adj.adj₀.unit.app a) ≫
        G.toLax.mapUnitNatTrans.app (F.toOplax.obj a)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) =
      (PseudoDoubleCategory.unit D).map (adj.unit.app a) ≫
        (F.comp G).toLax.mapUnitNatTrans.app a :=
    (Category.assoc _ _ _).trans (congrArg _ hR.symm)
  exact hlhs.trans (hmid.trans (hstep.trans hrhs))

private theorem pseudoUnit_mapComp_compat {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D} (adj : OplaxLaxAdjunction F.toOplax G.toLax)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    vcomp ((PseudoDoubleFunctor.id D).toLax.mapComp m n) (adj.unit.appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (adj.unit.appLoose m) (adj.unit.appLoose n))
        ((F.comp G).toLax.mapComp m n) (Category.comp_id _) (Category.comp_id _) := by
  let X : LooseArrow.ComposablePair D := ⟨a, b, c, m, n⟩
  refine (LaxTightTrans.mapComp_compat_iff_looseArrow (F := (PseudoDoubleFunctor.id D).toLax)
    (G := (F.comp G).toLax) adj.unit m n).mpr ?_
  have hm := unit_mateEquiv adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans X
  rw [adj.mateEquiv_mapCompNatTrans] at hm
  have hid := (congrArg G.toLax.mapLooseArrow.map
    (NatTrans.congr_app F.toOplax_mapCompNatTrans_comp_toLax X)).trans
    (G.toLax.mapLooseArrow.map_id _)
  have hlhs : (PseudoDoubleFunctor.id D).toLax.mapCompNatTrans.app X ≫
        adj.unit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.hcompFunctor D).obj X) =
      adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj X) :=
    (congrArg₂ (· ≫ ·) (NatTrans.congr_app id_toLax_mapCompNatTrans X)
      (NatTrans.congr_app adj.unit_toLooseArrowNatTrans _)).trans (Category.id_comp _)
  have hmid : adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj X) =
      (adj.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj X) ≫
        G.toLax.mapLooseArrow.map (F.toOplax.mapCompNatTrans.app X)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app X) :=
    (Category.comp_id _).symm.trans ((congrArg (adj.adj₁.unit.app _ ≫ ·) hid.symm).trans
      ((congrArg (adj.adj₁.unit.app _ ≫ ·) (G.toLax.mapLooseArrow.map_comp _ _)).trans
        (Category.assoc _ _ _).symm))
  have hrhs : ((PseudoDoubleCategory.hcompFunctor D).map (adj.adjPair.unit.app X) ≫
        G.toLax.mapCompNatTrans.app (F.toOplax.mapComposablePair.obj X)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app X) =
      (PseudoDoubleCategory.hcompFunctor D).map (adj.unit.toComposablePairNatTrans.app X) ≫
        (F.comp G).toLax.mapCompNatTrans.app X :=
    (congrArg (· ≫ _) (congrArg (· ≫ _) (congrArg (PseudoDoubleCategory.hcompFunctor D).map
      ((adj.adjPair_unit_app X).trans
        (PrelaxTightTrans.toComposablePairNatTrans_app adj.unit X).symm)))).trans
      ((Category.assoc _ _ _).trans
        (congrArg _ (NatTrans.congr_app (comp_toLax_mapCompNatTrans F G) X).symm))
  exact hlhs.trans (hmid.trans ((congrArg
    (· ≫ G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app X)) hm.symm).trans hrhs))

/-- The unit of an oplax–lax adjunction between pseudo double functors lifts to a tight
transformation `PseudoDoubleFunctor.id D ⟶ F.comp G`. -/
def pseudoUnit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : PseudoDoubleFunctor.id D ⟶ F.comp G where
  __ := adj.unit
  mapUnit_compat a := pseudoUnit_mapUnit_compat adj a
  mapComp_compat m n := pseudoUnit_mapComp_compat adj m n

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

private theorem pseudoCounit_mapUnit_compat {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D} (adj : OplaxLaxAdjunction F.toOplax G.toLax) (b : E) :
    vcomp ((G.comp F).toLax.mapUnit b) (adj.counit.appLoose (looseId b))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (unitCell (adj.counit.app b)) ((PseudoDoubleFunctor.id E).toLax.mapUnit b)
        (Category.comp_id _) (Category.comp_id _) := by
  refine (LaxTightTrans.mapUnit_compat_iff_looseArrow (F := (G.comp F).toLax)
    (G := (PseudoDoubleFunctor.id E).toLax) adj.counit b).mpr ?_
  have hL : (G.comp F).toLax.mapUnitNatTrans.app b =
      F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        F.toLax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b) :=
    NatTrans.congr_app (comp_toLax_mapUnitNatTrans G F) b
  have hR : (PseudoDoubleFunctor.id E).toLax.mapUnitNatTrans.app b =
      𝟙 ((PseudoDoubleCategory.unit E).obj b) := NatTrans.congr_app id_toLax_mapUnitNatTrans b
  have hcounit : adj.counit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit E).obj b) =
      adj.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) :=
    NatTrans.congr_app adj.counit_toLooseArrowNatTrans _
  have hm := mateEquiv_counit adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans b
  rw [adj.mateEquiv_mapUnitNatTrans] at hm
  have hcomp : F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
      F.toOplax.mapUnitNatTrans.app (G.toLax.obj b) =
      𝟙 ((F.toLax.toFunctor ⋙ PseudoDoubleCategory.unit E).obj (G.toLax.obj b)) :=
    NatTrans.congr_app F.toLax_mapUnitNatTrans_comp_toOplax (G.toLax.obj b)
  have h1 : (G.comp F).toLax.mapUnitNatTrans.app b ≫
        adj.counit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.unit E).obj b) =
      F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        (F.toOplax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b)) :=
    (congrArg₂ (· ≫ ·) hL hcounit).trans (Category.assoc _ _ _)
  have h2 : F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        (F.toOplax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b)) =
      (F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        F.toOplax.mapUnitNatTrans.app (G.toLax.obj b)) ≫
        (PseudoDoubleCategory.unit E).map (adj.adj₀.counit.app b) :=
    (congrArg (F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫ ·) hm).trans
      (Category.assoc _ _ _).symm
  have h3 : (F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        F.toOplax.mapUnitNatTrans.app (G.toLax.obj b)) ≫
        (PseudoDoubleCategory.unit E).map (adj.adj₀.counit.app b) =
      (PseudoDoubleCategory.unit E).map (adj.counit.app b) ≫
        (PseudoDoubleFunctor.id E).toLax.mapUnitNatTrans.app b :=
    (congrArg (· ≫ _) hcomp).trans
      ((Category.id_comp _).trans ((congrArg (_ ≫ ·) hR).trans (Category.comp_id _)).symm)
  exact h1.trans (h2.trans h3)

private theorem pseudoCounit_mapComp_compat {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D} (adj : OplaxLaxAdjunction F.toOplax G.toLax)
    {a b c : E} (m : Loose a b) (n : Loose b c) :
    vcomp ((G.comp F).toLax.mapComp m n) (adj.counit.appLoose (m ⊙ n))
        (Category.id_comp _) (Category.id_comp _) =
      vcomp (hcomp (adj.counit.appLoose m) (adj.counit.appLoose n))
        ((PseudoDoubleFunctor.id E).toLax.mapComp m n)
        (Category.comp_id _) (Category.comp_id _) := by
  let Y : LooseArrow.ComposablePair E := ⟨a, b, c, m, n⟩
  refine (LaxTightTrans.mapComp_compat_iff_looseArrow (F := (G.comp F).toLax)
    (G := (PseudoDoubleFunctor.id E).toLax) adj.counit m n).mpr ?_
  have hm := mateEquiv_counit adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans Y
  rw [adj.mateEquiv_mapCompNatTrans] at hm
  have h1 : (G.comp F).toLax.mapCompNatTrans.app Y ≫
        adj.counit.toLooseArrowNatTrans.app ((PseudoDoubleCategory.hcompFunctor E).obj Y) =
      F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        (F.toOplax.mapLooseArrow.map (G.toLax.mapCompNatTrans.app Y) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj Y)) :=
    (congrArg₂ (· ≫ ·) (NatTrans.congr_app (comp_toLax_mapCompNatTrans G F) Y)
      (NatTrans.congr_app adj.counit_toLooseArrowNatTrans _)).trans (Category.assoc _ _ _)
  have h2 : F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        (F.toOplax.mapLooseArrow.map (G.toLax.mapCompNatTrans.app Y) ≫
          adj.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj Y)) =
      (F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        F.toOplax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y)) ≫
        (PseudoDoubleCategory.hcompFunctor E).map (adj.adjPair.counit.app Y) :=
    (congrArg (F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫ ·) hm).trans
      (Category.assoc _ _ _).symm
  have h3 : (F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        F.toOplax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y)) ≫
        (PseudoDoubleCategory.hcompFunctor E).map (adj.adjPair.counit.app Y) =
      (PseudoDoubleCategory.hcompFunctor E).map (adj.counit.toComposablePairNatTrans.app Y) ≫
        (PseudoDoubleFunctor.id E).toLax.mapCompNatTrans.app Y :=
    (congrArg (· ≫ _) (NatTrans.congr_app F.toLax_mapCompNatTrans_comp_toOplax
      (G.toLax.mapComposablePair.obj Y))).trans ((Category.id_comp _).trans
      ((congrArg (PseudoDoubleCategory.hcompFunctor E).map ((adj.adjPair_counit_app Y).trans
        (PrelaxTightTrans.toComposablePairNatTrans_app adj.counit Y).symm)).trans
        ((congrArg _ (NatTrans.congr_app id_toLax_mapCompNatTrans Y)).trans
          (Category.comp_id _)).symm))
  exact h1.trans (h2.trans h3)

/-- The counit of an oplax–lax adjunction between pseudo double functors lifts to a tight
transformation `G.comp F ⟶ PseudoDoubleFunctor.id E`. -/
def pseudoCounit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : G.comp F ⟶ PseudoDoubleFunctor.id E where
  __ := adj.counit
  mapUnit_compat b := pseudoCounit_mapUnit_compat adj b
  mapComp_compat m n := pseudoCounit_mapComp_compat adj m n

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

private theorem ofPseudoUnit_mateEquiv_mapUnitNatTrans {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    mateEquiv (adj : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor
      G.toLax.toPrelaxDoubleFunctor).adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans =
      G.toLax.mapUnitNatTrans := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  refine (mateEquiv adj'.adj₀ adj'.adj₁).eq_symm_apply.mp ?_
  apply NatTrans.ext
  funext a
  apply (adj'.adj₁.homEquiv _ _).injective
  have hm := unit_mateEquiv_symm adj'.adj₀ adj'.adj₁ G.toLax.mapUnitNatTrans a
  have hcompat := (LaxTightTrans.mapUnit_compat_iff_looseArrow η.toPrelaxTightTrans a).mp
    (η.mapUnit_compat a)
  have hL : (PseudoDoubleFunctor.id D).toLax.mapUnitNatTrans.app a =
      𝟙 ((PseudoDoubleCategory.unit D).obj a) := NatTrans.congr_app id_toLax_mapUnitNatTrans a
  have hR : (F.comp G).toLax.mapUnitNatTrans.app a =
      G.toLax.mapUnitNatTrans.app (F.toOplax.obj a) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    NatTrans.congr_app (comp_toLax_mapUnitNatTrans F G) a
  have hunit : η.toPrelaxTightTrans.toLooseArrowNatTrans.app
        ((PseudoDoubleCategory.unit D).obj a) =
      adj'.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) :=
    NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hη).trans
      adj'.unit_toLooseArrowNatTrans) _
  have heq : adj'.adj₁.unit.app ((PseudoDoubleCategory.unit D).obj a) =
      ((PseudoDoubleCategory.unit D).map (adj'.adj₀.unit.app a) ≫
        G.toLax.mapUnitNatTrans.app (F.toOplax.obj a)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapUnitNatTrans.app a) :=
    (Category.id_comp _).symm.trans ((congrArg₂ (· ≫ ·) hL hunit).symm.trans
      (hcompat.trans ((congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.unit D).map
        (congrArg (·.app a) (congrArg PrelaxTightTrans.toNatTrans hη))) hR).trans
        (Category.assoc _ _ _).symm)))
  have hid : G.toLax.mapLooseArrow.map
        (F.toLax.mapUnitNatTrans.app a ≫ F.toOplax.mapUnitNatTrans.app a) =
      𝟙 (G.toLax.mapLooseArrow.obj
        ((F.toLax.toFunctor ⋙ PseudoDoubleCategory.unit E).obj a)) :=
    (congrArg G.toLax.mapLooseArrow.map
      (NatTrans.congr_app F.toLax_mapUnitNatTrans_comp_toOplax a)).trans
      (G.toLax.mapLooseArrow.map_id _)
  have hlhs : adj'.adj₁.homEquiv _ _ (F.toOplax.mapUnitNatTrans.app a) =
      (PseudoDoubleCategory.unit D).map (adj'.adj₀.unit.app a) ≫
        G.toLax.mapUnitNatTrans.app (F.toOplax.obj a) :=
    (Adjunction.homEquiv_unit _ _ _ _).trans
      ((congrArg (· ≫ G.toLax.mapLooseArrow.map (F.toOplax.mapUnitNatTrans.app a)) heq).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ (G.toLax.mapLooseArrow.map_comp _ _).symm).trans
            ((congrArg _ hid).trans (Category.comp_id _)))))
  exact hlhs.trans (hm.trans (Adjunction.homEquiv_unit adj'.adj₁ _ _ _).symm)

private theorem ofPseudoUnit_mateEquiv_mapCompNatTrans {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    mateEquiv (adj : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor
      G.toLax.toPrelaxDoubleFunctor).adjPair adj.adj₁ F.toOplax.mapCompNatTrans =
      G.toLax.mapCompNatTrans := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  refine (mateEquiv adj'.adjPair adj'.adj₁).eq_symm_apply.mp ?_
  refine NatTrans.ext (funext fun X => (adj'.adj₁.homEquiv _ _).injective ?_)
  have hm := unit_mateEquiv_symm adj'.adjPair adj'.adj₁ G.toLax.mapCompNatTrans X
  have hcompat := (LaxTightTrans.mapComp_compat_iff_looseArrow η.toPrelaxTightTrans
    X.fstLoose X.sndLoose).mp (η.mapComp_compat X.fstLoose X.sndLoose)
  have hunit := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hη).trans
    adj'.unit_toLooseArrowNatTrans) ((PseudoDoubleCategory.hcompFunctor D).obj X)
  have hp : η.toPrelaxTightTrans.toComposablePairNatTrans.app X = adj'.adjPair.unit.app X :=
    (congrArg (fun τ : PrelaxDoubleFunctor.id D ⟶
      F.toOplax.toPrelaxDoubleFunctor.comp G.toLax.toPrelaxDoubleFunctor =>
      τ.toComposablePairNatTrans.app X) hη).trans
      ((PrelaxTightTrans.toComposablePairNatTrans_app adj'.unit X).trans
        (adj'.adjPair_unit_app X).symm)
  have heq : adj'.adj₁.unit.app ((PseudoDoubleCategory.hcompFunctor D).obj X) =
      ((PseudoDoubleCategory.hcompFunctor D).map (adj'.adjPair.unit.app X) ≫
        G.toLax.mapCompNatTrans.app (F.toOplax.mapComposablePair.obj X)) ≫
        G.toLax.mapLooseArrow.map (F.toLax.mapCompNatTrans.app X) :=
    (Category.id_comp _).symm.trans ((congrArg₂ (· ≫ ·)
      (NatTrans.congr_app id_toLax_mapCompNatTrans X) hunit).symm.trans
      (hcompat.trans ((congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.hcompFunctor D).map hp)
        (NatTrans.congr_app (comp_toLax_mapCompNatTrans F G) X)).trans
        (Category.assoc _ _ _).symm)))
  have hid := (congrArg G.toLax.mapLooseArrow.map
    (NatTrans.congr_app F.toLax_mapCompNatTrans_comp_toOplax X)).trans
    (G.toLax.mapLooseArrow.map_id _)
  have hlhs : adj'.adj₁.homEquiv _ _ (F.toOplax.mapCompNatTrans.app X) =
      (PseudoDoubleCategory.hcompFunctor D).map (adj'.adjPair.unit.app X) ≫
        G.toLax.mapCompNatTrans.app (F.toOplax.mapComposablePair.obj X) :=
    (Adjunction.homEquiv_unit _ _ _ _).trans
      ((congrArg (· ≫ G.toLax.mapLooseArrow.map (F.toOplax.mapCompNatTrans.app X)) heq).trans
        ((Category.assoc _ _ _).trans ((congrArg _ (G.toLax.mapLooseArrow.map_comp _ _).symm).trans
          ((congrArg _ hid).trans (Category.comp_id _)))))
  exact hlhs.trans (hm.trans (Adjunction.homEquiv_unit adj'.adj₁ _ _ _).symm)

/-- A prelax adjunction between pseudo double functors whose unit lifts to a tight
transformation `PseudoDoubleFunctor.id D ⟶ F.comp G` is an oplax–lax adjunction. -/
def ofPseudoUnit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    OplaxLaxAdjunction F.toOplax G.toLax where
  toPrelaxAdjunction := adj
  mateEquiv_mapUnitNatTrans := ofPseudoUnit_mateEquiv_mapUnitNatTrans adj η hη
  mateEquiv_mapCompNatTrans := ofPseudoUnit_mateEquiv_mapCompNatTrans adj η hη

@[simp]
theorem ofPseudoUnit_toPrelaxAdjunction {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (η : PseudoDoubleFunctor.id D ⟶ F.comp G) (hη : η.toPrelaxTightTrans = adj.unit) :
    (ofPseudoUnit adj η hη).toPrelaxAdjunction = adj :=
  (rfl)

private theorem ofPseudoCounit_mateEquiv_mapUnitNatTrans {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (ε : G.comp F ⟶ PseudoDoubleFunctor.id E) (hε : ε.toPrelaxTightTrans = adj.counit) :
    mateEquiv (adj : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor
      G.toLax.toPrelaxDoubleFunctor).adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans =
      G.toLax.mapUnitNatTrans := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  apply NatTrans.ext
  funext b
  apply (adj'.adj₁.homEquiv _ _).symm.injective
  have hm := mateEquiv_counit adj'.adj₀ adj'.adj₁ F.toOplax.mapUnitNatTrans b
  have hcompat := (LaxTightTrans.mapUnit_compat_iff_looseArrow ε.toPrelaxTightTrans b).mp
    (ε.mapUnit_compat b)
  have hL : (G.comp F).toLax.mapUnitNatTrans.app b =
      F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        F.toLax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b) :=
    NatTrans.congr_app (comp_toLax_mapUnitNatTrans G F) b
  have hR : (PseudoDoubleFunctor.id E).toLax.mapUnitNatTrans.app b =
      𝟙 ((PseudoDoubleCategory.unit E).obj b) := NatTrans.congr_app id_toLax_mapUnitNatTrans b
  have hcounit : ε.toPrelaxTightTrans.toLooseArrowNatTrans.app
        ((PseudoDoubleCategory.unit E).obj b) =
      adj'.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) :=
    NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hε).trans
      adj'.counit_toLooseArrowNatTrans) _
  have heq : (F.toLax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        F.toOplax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b)) ≫
        adj'.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) =
      (PseudoDoubleCategory.unit E).map (adj'.adj₀.counit.app b) :=
    (congrArg₂ (· ≫ ·) hL hcounit).symm.trans (hcompat.trans ((congrArg₂ (· ≫ ·)
      (congrArg (PseudoDoubleCategory.unit E).map
        (congrArg (·.app b) (congrArg PrelaxTightTrans.toNatTrans hε))) hR).trans
      (Category.comp_id _)))
  have hcomp : F.toOplax.mapUnitNatTrans.app (G.toLax.obj b) ≫
      F.toLax.mapUnitNatTrans.app (G.toLax.obj b) =
      𝟙 ((PseudoDoubleCategory.unit D ⋙ F.toOplax.mapLooseArrow).obj (G.toLax.obj b)) :=
    NatTrans.congr_app F.toOplax_mapUnitNatTrans_comp_toLax (G.toLax.obj b)
  have hrhs : F.toOplax.mapUnitNatTrans.app (G.toLax.obj b) ≫
        (PseudoDoubleCategory.unit E).map (adj'.adj₀.counit.app b) =
      F.toOplax.mapLooseArrow.map (G.toLax.mapUnitNatTrans.app b) ≫
        adj'.adj₁.counit.app ((PseudoDoubleCategory.unit E).obj b) :=
    ((congrArg (F.toOplax.mapUnitNatTrans.app (G.toLax.obj b) ≫ ·) heq.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp))).trans
        (congrArg (· ≫ _) (Category.id_comp _)))))
  exact (Adjunction.homEquiv_counit adj'.adj₁ _ _ _).trans
    (hm.trans (hrhs.trans (Adjunction.homEquiv_counit adj'.adj₁ _ _ _).symm))

private theorem ofPseudoCounit_mateEquiv_mapCompNatTrans {F : PseudoDoubleFunctor D E}
    {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (ε : G.comp F ⟶ PseudoDoubleFunctor.id E) (hε : ε.toPrelaxTightTrans = adj.counit) :
    mateEquiv (adj : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor
      G.toLax.toPrelaxDoubleFunctor).adjPair adj.adj₁ F.toOplax.mapCompNatTrans =
      G.toLax.mapCompNatTrans := by
  let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
  refine NatTrans.ext (funext fun Y => (adj'.adj₁.homEquiv _ _).symm.injective ?_)
  have hm := mateEquiv_counit adj'.adjPair adj'.adj₁ F.toOplax.mapCompNatTrans Y
  have hcompat := (LaxTightTrans.mapComp_compat_iff_looseArrow ε.toPrelaxTightTrans
    Y.fstLoose Y.sndLoose).mp (ε.mapComp_compat Y.fstLoose Y.sndLoose)
  have hcounit := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hε).trans
    adj'.counit_toLooseArrowNatTrans) ((PseudoDoubleCategory.hcompFunctor E).obj Y)
  have hp : ε.toPrelaxTightTrans.toComposablePairNatTrans.app Y = adj'.adjPair.counit.app Y :=
    (congrArg (fun τ : PrelaxDoubleFunctor.comp G.toLax.toPrelaxDoubleFunctor
        F.toOplax.toPrelaxDoubleFunctor ⟶ PrelaxDoubleFunctor.id E =>
      τ.toComposablePairNatTrans.app Y) hε).trans
      ((PrelaxTightTrans.toComposablePairNatTrans_app adj'.counit Y).trans
        (adj'.adjPair_counit_app Y).symm)
  have heq : (F.toLax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        F.toOplax.mapLooseArrow.map (G.toLax.mapCompNatTrans.app Y)) ≫
        adj'.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj Y) =
      (PseudoDoubleCategory.hcompFunctor E).map (adj'.adjPair.counit.app Y) :=
    (congrArg₂ (· ≫ ·) (NatTrans.congr_app (comp_toLax_mapCompNatTrans G F) Y)
      hcounit).symm.trans (hcompat.trans ((congrArg₂ (· ≫ ·)
      (congrArg (PseudoDoubleCategory.hcompFunctor E).map hp)
      (NatTrans.congr_app id_toLax_mapCompNatTrans Y)).trans (Category.comp_id _)))
  have hcomp := NatTrans.congr_app F.toOplax_mapCompNatTrans_comp_toLax
    (G.toLax.mapComposablePair.obj Y)
  have hrhs : F.toOplax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫
        (PseudoDoubleCategory.hcompFunctor E).map (adj'.adjPair.counit.app Y) =
      F.toOplax.mapLooseArrow.map (G.toLax.mapCompNatTrans.app Y) ≫
        adj'.adj₁.counit.app ((PseudoDoubleCategory.hcompFunctor E).obj Y) :=
    ((congrArg (F.toOplax.mapCompNatTrans.app (G.toLax.mapComposablePair.obj Y) ≫ ·)
      heq.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hcomp))).trans
        (congrArg (· ≫ _) (Category.id_comp _)))))
  exact (Adjunction.homEquiv_counit adj'.adj₁ _ _ _).trans
    (hm.trans (hrhs.trans (Adjunction.homEquiv_counit adj'.adj₁ _ _ _).symm))

/-- A prelax adjunction between pseudo double functors whose counit lifts to a tight
transformation `G.comp F ⟶ PseudoDoubleFunctor.id E` is an oplax–lax adjunction. -/
def ofPseudoCounit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor)
    (ε : G.comp F ⟶ PseudoDoubleFunctor.id E) (hε : ε.toPrelaxTightTrans = adj.counit) :
    OplaxLaxAdjunction F.toOplax G.toLax where
  toPrelaxAdjunction := adj
  mateEquiv_mapUnitNatTrans := ofPseudoCounit_mateEquiv_mapUnitNatTrans adj ε hε
  mateEquiv_mapCompNatTrans := ofPseudoCounit_mateEquiv_mapCompNatTrans adj ε hε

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
