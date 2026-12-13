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

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

namespace OplaxLaxAdjunction

private theorem mateEquiv_eq_iff_unit_compat
    {A B C D' : Type*} [Category A] [Category B] [Category C] [Category D']
    {L_A : A ⥤ B} {R_A : B ⥤ A} (adjA : L_A ⊣ R_A)
    {L₁ : C ⥤ D'} {R₁ : D' ⥤ C} (adj₁ : L₁ ⊣ R₁)
    {U_A : A ⥤ C} {U_B : B ⥤ D'}
    (φ_oplax : U_A ⋙ L₁ ⟶ L_A ⋙ U_B) (φ_lax : L_A ⋙ U_B ⟶ U_A ⋙ L₁)
    (hlo : φ_lax ≫ φ_oplax = 𝟙 _) (hol : φ_oplax ≫ φ_lax = 𝟙 _)
    (ψ : R_A ⋙ U_A ⟶ U_B ⋙ R₁) :
    mateEquiv adjA adj₁ φ_oplax = ψ ↔
      ∀ a : A, adj₁.unit.app (U_A.obj a) =
        U_A.map (adjA.unit.app a) ≫ ψ.app (L_A.obj a) ≫ R₁.map (φ_lax.app a) := by
  constructor
  · intro hm a
    have h := unit_mateEquiv adjA adj₁ φ_oplax a
    dsimp only [Functor.id_obj] at h
    rw [hm] at h
    have h' := congrArg (· ≫ R₁.map (φ_lax.app a)) h.symm
    have hcancel : φ_oplax.app a ≫ φ_lax.app a = 𝟙 (L₁.obj (U_A.obj a)) :=
      NatTrans.congr_app hol a
    rw [Category.assoc, Category.assoc, ← R₁.map_comp, hcancel, R₁.map_id] at h'
    simpa only [Functor.comp_obj, Category.comp_id] using h'
  · intro hu
    refine (mateEquiv adjA adj₁).eq_symm_apply.mp ?_
    apply NatTrans.ext
    funext a
    apply (adj₁.homEquiv _ _).injective
    have hm := unit_mateEquiv_symm adjA adj₁ ψ a
    have hcancel : φ_lax.app a ≫ φ_oplax.app a = 𝟙 (U_B.obj (L_A.obj a)) :=
      NatTrans.congr_app hlo a
    rw [Adjunction.homEquiv_unit]
    calc
      adj₁.unit.app (U_A.obj a) ≫ R₁.map (φ_oplax.app a)
        = (U_A.map (adjA.unit.app a) ≫ ψ.app (L_A.obj a) ≫ R₁.map (φ_lax.app a)) ≫
            R₁.map (φ_oplax.app a) := by rw [← hu a]
      _ = (U_A.map (adjA.unit.app a) ≫ ψ.app (L_A.obj a)) ≫
            R₁.map (φ_lax.app a ≫ φ_oplax.app a) := by
          simp only [Category.assoc, R₁.map_comp]
      _ = U_A.map (adjA.unit.app a) ≫ ψ.app (L_A.obj a) := by
          rw [hcancel, R₁.map_id]
          simp only [Functor.comp_obj, Category.comp_id]
      _ = adj₁.unit.app (U_A.obj a) ≫ R₁.map (((mateEquiv adjA adj₁).symm ψ).app a) := by
          simpa only [Functor.id_obj] using hm

private theorem mateEquiv_eq_iff_counit_compat
    {A B C D' : Type*} [Category A] [Category B] [Category C] [Category D']
    {L_A : A ⥤ B} {R_A : B ⥤ A} (adjA : L_A ⊣ R_A)
    {L₁ : C ⥤ D'} {R₁ : D' ⥤ C} (adj₁ : L₁ ⊣ R₁)
    {U_A : A ⥤ C} {U_B : B ⥤ D'}
    (φ_oplax : U_A ⋙ L₁ ⟶ L_A ⋙ U_B) (φ_lax : L_A ⋙ U_B ⟶ U_A ⋙ L₁)
    (hlo : φ_lax ≫ φ_oplax = 𝟙 _) (hol : φ_oplax ≫ φ_lax = 𝟙 _)
    (ψ : R_A ⋙ U_A ⟶ U_B ⋙ R₁) :
    mateEquiv adjA adj₁ φ_oplax = ψ ↔
      ∀ b : B, (φ_lax.app (R_A.obj b) ≫ L₁.map (ψ.app b)) ≫ adj₁.counit.app (U_B.obj b) =
        U_B.map (adjA.counit.app b) := by
  constructor
  · intro hm b
    have h := mateEquiv_counit adjA adj₁ φ_oplax b
    rw [hm] at h
    have hcancel : φ_lax.app (R_A.obj b) ≫ φ_oplax.app (R_A.obj b) = 𝟙 _ :=
      NatTrans.congr_app hlo (R_A.obj b)
    rw [Category.assoc, h, ← Category.assoc, hcancel, Category.id_comp]
  · intro hc
    apply NatTrans.ext
    funext b
    apply (adj₁.homEquiv _ _).symm.injective
    have hm := mateEquiv_counit adjA adj₁ φ_oplax b
    have hcancel : φ_oplax.app (R_A.obj b) ≫ φ_lax.app (R_A.obj b) = 𝟙 _ :=
      NatTrans.congr_app hol (R_A.obj b)
    rw [Adjunction.homEquiv_counit, hm, Adjunction.homEquiv_counit, ← hc b]
    simp only [← Category.assoc, hcancel, Category.id_comp]

/-- The unit of an oplax–lax adjunction between pseudo double functors lifts to a tight
transformation `PseudoDoubleFunctor.id D ⟶ F.comp G`. -/
def pseudoUnit {F : PseudoDoubleFunctor D E} {G : PseudoDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F.toOplax G.toLax) : PseudoDoubleFunctor.id D ⟶ F.comp G where
  __ := adj.unit
  mapUnit_compat a := by
    refine (LaxTightTrans.mapUnit_compat_iff_looseArrow (F := (PseudoDoubleFunctor.id D).toLax)
      (G := (F.comp G).toLax) adj.unit a).mpr ?_
    have hu := (mateEquiv_eq_iff_unit_compat adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans
      F.toLax.mapUnitNatTrans F.toLax_mapUnitNatTrans_comp_toOplax
      F.toOplax_mapUnitNatTrans_comp_toLax G.toLax.mapUnitNatTrans).mp
      adj.mateEquiv_mapUnitNatTrans a
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := D)) a
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans F G) a
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
    have h3 := NatTrans.congr_app adj.unit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.unit D).obj a)
    exact (congrArg₂ (· ≫ ·) h1 h3).trans ((Category.id_comp _).trans (hu.trans
      (congrArg _ h2.symm)))
  mapComp_compat {a b c} m n := by
    refine (LaxTightTrans.mapComp_compat_iff_looseArrow (F := (PseudoDoubleFunctor.id D).toLax)
      (G := (F.comp G).toLax) adj.unit m n).mpr ?_
    have hu := (mateEquiv_eq_iff_unit_compat adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans
      F.toLax.mapCompNatTrans F.toLax_mapCompNatTrans_comp_toOplax
      F.toOplax_mapCompNatTrans_comp_toLax G.toLax.mapCompNatTrans).mp
      adj.mateEquiv_mapCompNatTrans ⟨a, b, c, m, n⟩
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := D))
      ⟨a, b, c, m, n⟩
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans F G)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
    have h3 := NatTrans.congr_app adj.unit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩)
    have h4 := congrArg (PseudoDoubleCategory.hcompFunctor D).map
      ((PrelaxTightTrans.toComposablePairNatTrans_app adj.unit ⟨a, b, c, m, n⟩).trans
        (adj.adjPair_unit_app ⟨a, b, c, m, n⟩).symm)
    exact (congrArg₂ (· ≫ ·) h1 h3).trans ((Category.id_comp _).trans (hu.trans
      (congrArg₂ (· ≫ ·) h4.symm h2.symm)))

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
  mapUnit_compat b := by
    refine (LaxTightTrans.mapUnit_compat_iff_looseArrow (F := (G.comp F).toLax)
      (G := (PseudoDoubleFunctor.id E).toLax) adj.counit b).mpr ?_
    have hc := (mateEquiv_eq_iff_counit_compat adj.adj₀ adj.adj₁ F.toOplax.mapUnitNatTrans
      F.toLax.mapUnitNatTrans F.toLax_mapUnitNatTrans_comp_toOplax
      F.toOplax_mapUnitNatTrans_comp_toLax G.toLax.mapUnitNatTrans).mp
      adj.mateEquiv_mapUnitNatTrans b
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans G F) b
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := E)) b
    have h3 := NatTrans.congr_app adj.counit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.unit E).obj b)
    exact (congrArg₂ (· ≫ ·) h1 h3).trans (hc.trans
      ((congrArg (_ ≫ ·) h2).trans (Category.comp_id _)).symm)
  mapComp_compat {a b c} m n := by
    refine (LaxTightTrans.mapComp_compat_iff_looseArrow (F := (G.comp F).toLax)
      (G := (PseudoDoubleFunctor.id E).toLax) adj.counit m n).mpr ?_
    have hc := (mateEquiv_eq_iff_counit_compat adj.adjPair adj.adj₁ F.toOplax.mapCompNatTrans
      F.toLax.mapCompNatTrans F.toLax_mapCompNatTrans_comp_toOplax
      F.toOplax_mapCompNatTrans_comp_toLax G.toLax.mapCompNatTrans).mp
      adj.mateEquiv_mapCompNatTrans ⟨a, b, c, m, n⟩
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans G F)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := E))
      ⟨a, b, c, m, n⟩
    have h3 := NatTrans.congr_app adj.counit_toLooseArrowNatTrans
      ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩)
    have h4 := congrArg (PseudoDoubleCategory.hcompFunctor E).map
      ((PrelaxTightTrans.toComposablePairNatTrans_app adj.counit ⟨a, b, c, m, n⟩).trans
        (adj.adjPair_counit_app ⟨a, b, c, m, n⟩).symm)
    exact (congrArg₂ (· ≫ ·) h1 h3).trans (hc.trans
      ((congrArg₂ (· ≫ ·) h4 h2).trans (Category.comp_id _)).symm)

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
  mateEquiv_mapUnitNatTrans := by
    let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
    refine (mateEquiv_eq_iff_unit_compat adj'.adj₀ adj'.adj₁ F.toOplax.mapUnitNatTrans
      F.toLax.mapUnitNatTrans F.toLax_mapUnitNatTrans_comp_toOplax
      F.toOplax_mapUnitNatTrans_comp_toLax G.toLax.mapUnitNatTrans).mpr fun a => ?_
    have hcompat := (LaxTightTrans.mapUnit_compat_iff_looseArrow η.toPrelaxTightTrans a).mp
      (η.mapUnit_compat a)
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := D)) a
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans F G) a
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
    have h3 := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hη).trans
      adj'.unit_toLooseArrowNatTrans) ((PseudoDoubleCategory.unit D).obj a)
    have h4 : η.app a = adj'.adj₀.unit.app a :=
      (congrArg (fun τ : PrelaxDoubleFunctor.id D ⟶ _ => τ.app a) hη).trans
        (NatTrans.congr_app adj'.unit_toNatTrans a)
    exact (Category.id_comp _).symm.trans ((congrArg₂ (· ≫ ·) h1 h3).symm.trans
      (hcompat.trans (congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.unit D).map h4) h2)))
  mateEquiv_mapCompNatTrans := by
    let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
    refine (mateEquiv_eq_iff_unit_compat adj'.adjPair adj'.adj₁ F.toOplax.mapCompNatTrans
      F.toLax.mapCompNatTrans F.toLax_mapCompNatTrans_comp_toOplax
      F.toOplax_mapCompNatTrans_comp_toLax G.toLax.mapCompNatTrans).mpr fun X => ?_
    rcases X with ⟨a, b, c, m, n⟩
    have hcompat := (LaxTightTrans.mapComp_compat_iff_looseArrow η.toPrelaxTightTrans m n).mp
      (η.mapComp_compat m n)
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := D))
      ⟨a, b, c, m, n⟩
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans F G)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h2
    have h3 := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hη).trans
      adj'.unit_toLooseArrowNatTrans) ((PseudoDoubleCategory.hcompFunctor D).obj ⟨a, b, c, m, n⟩)
    have h4 : η.toPrelaxTightTrans.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩ =
        adj'.adjPair.unit.app ⟨a, b, c, m, n⟩ :=
      (congrArg (fun τ : PrelaxDoubleFunctor.id D ⟶ _ =>
        τ.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩) hη).trans
        ((PrelaxTightTrans.toComposablePairNatTrans_app adj'.unit ⟨a, b, c, m, n⟩).trans
          (adj'.adjPair_unit_app ⟨a, b, c, m, n⟩).symm)
    exact (Category.id_comp _).symm.trans ((congrArg₂ (· ≫ ·) h1 h3).symm.trans
      (hcompat.trans (congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.hcompFunctor D).map h4)
        h2)))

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
  mateEquiv_mapUnitNatTrans := by
    let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
    refine (mateEquiv_eq_iff_counit_compat adj'.adj₀ adj'.adj₁ F.toOplax.mapUnitNatTrans
      F.toLax.mapUnitNatTrans F.toLax_mapUnitNatTrans_comp_toOplax
      F.toOplax_mapUnitNatTrans_comp_toLax G.toLax.mapUnitNatTrans).mpr fun b => ?_
    have hcompat := (LaxTightTrans.mapUnit_compat_iff_looseArrow ε.toPrelaxTightTrans b).mp
      (ε.mapUnit_compat b)
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapUnitNatTrans G F) b
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapUnitNatTrans (D := E)) b
    have h3 := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hε).trans
      adj'.counit_toLooseArrowNatTrans) ((PseudoDoubleCategory.unit E).obj b)
    have h4 : ε.app b = adj'.adj₀.counit.app b :=
      (congrArg (fun τ : _ ⟶ PrelaxDoubleFunctor.id E => τ.app b) hε).trans
        (NatTrans.congr_app adj'.counit_toNatTrans b)
    exact (congrArg₂ (· ≫ ·) h1 h3).symm.trans
      (hcompat.trans ((congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.unit E).map h4) h2).trans
        (Category.comp_id _)))
  mateEquiv_mapCompNatTrans := by
    let adj' : PrelaxAdjunction F.toOplax.toPrelaxDoubleFunctor G.toLax.toPrelaxDoubleFunctor := adj
    refine (mateEquiv_eq_iff_counit_compat adj'.adjPair adj'.adj₁ F.toOplax.mapCompNatTrans
      F.toLax.mapCompNatTrans F.toLax_mapCompNatTrans_comp_toOplax
      F.toOplax_mapCompNatTrans_comp_toLax G.toLax.mapCompNatTrans).mpr fun Y => ?_
    rcases Y with ⟨a, b, c, m, n⟩
    have hcompat := (LaxTightTrans.mapComp_compat_iff_looseArrow ε.toPrelaxTightTrans m n).mp
      (ε.mapComp_compat m n)
    have h1 := NatTrans.congr_app (PseudoDoubleFunctor.comp_toLax_mapCompNatTrans G F)
      ⟨a, b, c, m, n⟩
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app] at h1
    have h2 := NatTrans.congr_app (PseudoDoubleFunctor.id_toLax_mapCompNatTrans (D := E))
      ⟨a, b, c, m, n⟩
    have h3 := NatTrans.congr_app ((congrArg PrelaxTightTrans.toLooseArrowNatTrans hε).trans
      adj'.counit_toLooseArrowNatTrans) ((PseudoDoubleCategory.hcompFunctor E).obj ⟨a, b, c, m, n⟩)
    have h4 : ε.toPrelaxTightTrans.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩ =
        adj'.adjPair.counit.app ⟨a, b, c, m, n⟩ :=
      (congrArg (fun τ : _ ⟶ PrelaxDoubleFunctor.id E =>
        τ.toComposablePairNatTrans.app ⟨a, b, c, m, n⟩) hε).trans
        ((PrelaxTightTrans.toComposablePairNatTrans_app adj'.counit ⟨a, b, c, m, n⟩).trans
          (adj'.adjPair_counit_app ⟨a, b, c, m, n⟩).symm)
    exact (congrArg₂ (· ≫ ·) h1 h3).symm.trans
      (hcompat.trans ((congrArg₂ (· ≫ ·) (congrArg (PseudoDoubleCategory.hcompFunctor E).map h4)
        h2).trans (Category.comp_id _)))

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
