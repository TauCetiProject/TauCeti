/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.OplaxLax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Pseudo

/-!
# Doctrinal adjunction for double categories

By the doctrinal adjunction construction for double categories (Grandis–Paré [GP04, §3.3(a)] for the
mate correspondence and the dual of [GP04, Theorem 3.6] for the construction from underlying
adjoints), given a prelax adjunction `adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor` where
`G : LaxDoubleFunctor E D` is lax, taking mates of `G.mapUnitNatTrans` and `G.mapCompNatTrans`
endows `F` with a canonical oplax double functor structure
`OplaxDoubleFunctor.ofLaxRightAdjoint G adj` such that `adj` upgrades to an oplax–lax adjunction
`OplaxLaxAdjunction.ofLaxRightAdjoint G adj`. Moreover, this oplax structure is unique
(`OplaxDoubleFunctor.eq_ofLaxRightAdjoint`).

When both inverse-mate natural transformations are isomorphisms, `F` upgrades to a pseudo double
functor `PseudoDoubleFunctor.ofLaxRightAdjoint G adj`; in particular, this holds automatically
when `G` has invertible unit and composition comparisons (`G.IsNormal` and invertible `G.mapComp`
cells) and `adj.adj₀.unit`, `adj.adj₁.unit`, and `adj.adj₁.counit` are isomorphisms
(`isIso_mateEquiv_symm_mapUnit`, `isIso_mateEquiv_symm_mapComp`).

## Main declarations

* `TauCeti.OplaxDoubleFunctor.ofLaxRightAdjoint`: canonical oplax double functor structure on the
  left adjoint of a lax double functor.
* `TauCeti.OplaxLaxAdjunction.ofLaxRightAdjoint`: canonical oplax–lax adjunction extending `adj`.
* `TauCeti.OplaxDoubleFunctor.eq_ofLaxRightAdjoint`: uniqueness of the oplax structure on the left
  adjoint in an oplax–lax adjunction.
* `TauCeti.PseudoDoubleFunctor.ofLaxRightAdjoint`: upgrade to a pseudo double functor when the
  inverse mates are isomorphisms.
* `TauCeti.isIso_mateEquiv_symm_mapUnit` and `TauCeti.isIso_mateEquiv_symm_mapComp`: automatic
  invertibility when `G` has invertible unit/composition comparisons and the relevant adjunction
  units and counits are isomorphisms.

## References

* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §3.3(a), Theorem 3.6.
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

/-! ### Extraction of globular comparisons from inverse mates -/

section Helpers

private theorem symm_mate_frame_eq {C K : Type*} [Category C] [Category K] (F : C ⥤ K)
    {x y : C} (η : x ⟶ y) (ε ε' : F.obj y ⟶ F.obj x)
    (hε : ε' = ε) (htri : F.map η ≫ ε = 𝟙 (F.obj x)) :
    𝟙 (F.obj x) ≫ F.map η ≫ 𝟙 (F.obj y) ≫ F.map (𝟙 y) ≫ F.map (𝟙 y) ≫ F.map (𝟙 y) ≫
      𝟙 (F.obj y) ≫ ε' ≫ 𝟙 (F.obj x) = 𝟙 (F.obj x) := by
  simp only [Functor.map_id, Category.id_comp, Category.comp_id, hε]
  exact htri

private theorem symm_mapUnitNatTrans_left {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).left = 𝟙 (F.obj a) := by
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, LooseArrow.comp_left,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LaxDoubleFunctor.mapUnitNatTrans_app, unit_map]
  exact symm_mate_frame_eq F.toFunctor (adj.adj₀.unit.app a) (adj.adj₀.counit.app (F.obj a))
    (adj.adj₁.counit.app ((F.toFunctor ⋙ unit E).obj a)).left (adj.counit_left _)
    (adj.adj₀.left_triangle_components a)

private theorem symm_mapUnitNatTrans_right {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).right = 𝟙 (F.obj a) := by
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, LooseArrow.comp_right,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LaxDoubleFunctor.mapUnitNatTrans_app, unit_map]
  exact symm_mate_frame_eq F.toFunctor (adj.adj₀.unit.app a) (adj.adj₀.counit.app (F.obj a))
    (adj.adj₁.counit.app ((F.toFunctor ⋙ unit E).obj a)).right (adj.counit_right _)
    (adj.adj₀.left_triangle_components a)

private theorem symm_mapCompNatTrans_left {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (X : LooseArrow.ComposablePair D) :
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app X).left = 𝟙 (F.obj X.left) := by
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, LooseArrow.comp_left,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LaxDoubleFunctor.mapCompNatTrans_app, hcompFunctor_map,
    PrelaxAdjunction.adjPair_unit_app, PrelaxAdjunction.unit_app]
  exact symm_mate_frame_eq F.toFunctor (adj.adj₀.unit.app X.left)
    (adj.adj₀.counit.app (F.obj X.left))
    (adj.adj₁.counit.app ((F.mapComposablePair ⋙ hcompFunctor E).obj X)).left
    (adj.counit_left _) (adj.adj₀.left_triangle_components X.left)

private theorem symm_mapCompNatTrans_right {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (X : LooseArrow.ComposablePair D) :
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app X).right =
      𝟙 (F.obj X.right) := by
  simp only [mateEquiv_symm_apply, NatTrans.comp_app, LooseArrow.comp_right,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_hom_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.comp_map,
    PrelaxDoubleFunctor.mapLooseArrow_map, LaxDoubleFunctor.mapCompNatTrans_app, hcompFunctor_map,
    PrelaxAdjunction.adjPair_unit_app, PrelaxAdjunction.unit_app]
  exact symm_mate_frame_eq F.toFunctor (adj.adj₀.unit.app X.right)
    (adj.adj₀.counit.app (F.obj X.right))
    (adj.adj₁.counit.app ((F.mapComposablePair ⋙ hcompFunctor E).obj X)).right
    (adj.counit_right _) (adj.adj₀.left_triangle_components X.right)

private def symmMapUnit {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (a : D) :
    Globular (F.mapLoose (looseId a)) (looseId (F.obj a)) :=
  (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).cell.cast
    (symm_mapUnitNatTrans_left G adj a) (symm_mapUnitNatTrans_right G adj a)

private def symmMapComp {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c : D} (m : Loose a b) (n : Loose b c) :
    Globular (F.mapLoose (m ⊙ n)) (F.mapLoose m ⊙ F.mapLoose n) :=
  (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app ⟨a, b, c, m, n⟩).cell.cast
    (symm_mapCompNatTrans_left G adj ⟨a, b, c, m, n⟩)
    (symm_mapCompNatTrans_right G adj ⟨a, b, c, m, n⟩)

private theorem vcomp_heq_of_comp_eq {A : Type*} [Category A] [PseudoDoubleCategory A]
    {X Y Z W : LooseArrow A}
    {φ₁ : X ⟶ Y} {ψ₁ : Y ⟶ Z} {φ₂ : X ⟶ W} {ψ₂ : W ⟶ Z}
    (h : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂)
    {f₁ : X.src ⟶ Y.src} {g₁ : X.tgt ⟶ Y.tgt}
    {f₁' : Y.src ⟶ Z.src} {g₁' : Y.tgt ⟶ Z.tgt}
    {f₂ : X.src ⟶ W.src} {g₂ : X.tgt ⟶ W.tgt}
    {f₂' : W.src ⟶ Z.src} {g₂' : W.tgt ⟶ Z.tgt}
    {c₁ : Cell X.loose Y.loose f₁ g₁} (hf₁ : φ₁.left = f₁) (hg₁ : φ₁.right = g₁)
    (hc₁ : φ₁.cell ≍ c₁)
    {d₁ : Cell Y.loose Z.loose f₁' g₁'} (hf₁' : ψ₁.left = f₁') (hg₁' : ψ₁.right = g₁')
    (hd₁ : ψ₁.cell ≍ d₁)
    {c₂ : Cell X.loose W.loose f₂ g₂} (hf₂ : φ₂.left = f₂) (hg₂ : φ₂.right = g₂)
    (hc₂ : φ₂.cell ≍ c₂)
    {d₂ : Cell W.loose Z.loose f₂' g₂'} (hf₂' : ψ₂.left = f₂') (hg₂' : ψ₂.right = g₂')
    (hd₂ : ψ₂.cell ≍ d₂)
    {fL fR : X.src ⟶ Z.src} {gL gR : X.tgt ⟶ Z.tgt}
    (hfL : f₁ ≫ f₁' = fL) (hgL : g₁ ≫ g₁' = gL)
    (hfR : f₂ ≫ f₂' = fR) (hgR : g₂ ≫ g₂' = gR) :
    vcomp c₁ d₁ hfL hgL ≍ vcomp c₂ d₂ hfR hgR := by
  have h1 : vcomp c₁ d₁ hfL hgL ≍ (φ₁ ≫ ψ₁).cell := by
    rw [LooseArrow.comp_cell]
    apply PseudoDoubleCategory.vcomp_heq_of_heq <;>
      first | rfl | exact hf₁.symm | exact hg₁.symm | exact hf₁'.symm | exact hg₁'.symm |
        exact hc₁.symm | exact hd₁.symm
  have h2 : (φ₂ ≫ ψ₂).cell ≍ vcomp c₂ d₂ hfR hgR := by
    rw [LooseArrow.comp_cell]
    apply PseudoDoubleCategory.vcomp_heq_of_heq <;>
      first | rfl | exact hf₂ | exact hg₂ | exact hf₂' | exact hg₂' | exact hc₂ | exact hd₂
  exact h1.trans ((congr_arg_heq LooseArrow.Hom.cell h).trans h2)

private theorem vcomp_eq_of_comp_eq {A : Type*} [Category A] [PseudoDoubleCategory A]
    {X Y Z W : LooseArrow A}
    {φ₁ : X ⟶ Y} {ψ₁ : Y ⟶ Z} {φ₂ : X ⟶ W} {ψ₂ : W ⟶ Z}
    (h : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂)
    {f₁ : X.src ⟶ Y.src} {g₁ : X.tgt ⟶ Y.tgt}
    {f₁' : Y.src ⟶ Z.src} {g₁' : Y.tgt ⟶ Z.tgt}
    {f₂ : X.src ⟶ W.src} {g₂ : X.tgt ⟶ W.tgt}
    {f₂' : W.src ⟶ Z.src} {g₂' : W.tgt ⟶ Z.tgt}
    {c₁ : Cell X.loose Y.loose f₁ g₁} (hf₁ : φ₁.left = f₁) (hg₁ : φ₁.right = g₁)
    (hc₁ : φ₁.cell ≍ c₁)
    {d₁ : Cell Y.loose Z.loose f₁' g₁'} (hf₁' : ψ₁.left = f₁') (hg₁' : ψ₁.right = g₁')
    (hd₁ : ψ₁.cell ≍ d₁)
    {c₂ : Cell X.loose W.loose f₂ g₂} (hf₂ : φ₂.left = f₂) (hg₂ : φ₂.right = g₂)
    (hc₂ : φ₂.cell ≍ c₂)
    {d₂ : Cell W.loose Z.loose f₂' g₂'} (hf₂' : ψ₂.left = f₂') (hg₂' : ψ₂.right = g₂')
    (hd₂ : ψ₂.cell ≍ d₂)
    {f : X.src ⟶ Z.src} {g : X.tgt ⟶ Z.tgt}
    (hfL : f₁ ≫ f₁' = f) (hgL : g₁ ≫ g₁' = g)
    (hfR : f₂ ≫ f₂' = f) (hgR : g₂ ≫ g₂' = g) :
    vcomp c₁ d₁ hfL hgL = vcomp c₂ d₂ hfR hgR :=
  eq_of_heq (vcomp_heq_of_comp_eq h hf₁ hg₁ hc₁ hf₁' hg₁' hd₁ hf₂ hg₂ hc₂ hf₂' hg₂' hd₂
    hfL hgL hfR hgR)

private theorem ofLaxRightAdjoint_mapUnit_naturality {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a c : D} (f : a ⟶ c) :
    vcomp (F.mapCell (unitCell f)) (symmMapUnit G adj c) (Category.comp_id _) (Category.comp_id _) =
      vcomp (symmMapUnit G adj a) (unitCell (F.map f)) (Category.id_comp _) (Category.id_comp _) :=
  vcomp_eq_of_comp_eq
    (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).naturality f)
    rfl rfl HEq.rfl (symm_mapUnitNatTrans_left G adj c) (symm_mapUnitNatTrans_right G adj c)
    (Cell.cast_heq _ _ _).symm
    (symm_mapUnitNatTrans_left G adj a) (symm_mapUnitNatTrans_right G adj a)
    (Cell.cast_heq _ _ _).symm rfl rfl HEq.rfl
    (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)

private theorem ofLaxRightAdjoint_mapComp_naturality {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c a' b' c' : D} {m : Loose a b} {m' : Loose b c}
    {n : Loose a' b'} {n' : Loose b' c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (α : Cell m n f g) (β : Cell m' n' g h) :
    vcomp (F.mapCell (hcomp α β)) (symmMapComp G adj n n')
        (Category.comp_id _) (Category.comp_id _) =
      vcomp (symmMapComp G adj m m') (hcomp (F.mapCell α) (F.mapCell β))
        (Category.id_comp _) (Category.id_comp _) := by
  let φ : (⟨a, b, c, m, m'⟩ : LooseArrow.ComposablePair D) ⟶ ⟨a', b', c', n, n'⟩ :=
    ⟨f, g, h, α, β⟩
  exact vcomp_eq_of_comp_eq
    (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).naturality φ)
    rfl rfl HEq.rfl (symm_mapCompNatTrans_left G adj ⟨a', b', c', n, n'⟩)
    (symm_mapCompNatTrans_right G adj ⟨a', b', c', n, n'⟩) (Cell.cast_heq _ _ _).symm
    (symm_mapCompNatTrans_left G adj ⟨a, b, c, m, m'⟩)
    (symm_mapCompNatTrans_right G adj ⟨a, b, c, m, m'⟩) (Cell.cast_heq _ _ _).symm
    rfl rfl HEq.rfl
    (Category.comp_id _) (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)

/-! ### LooseArrow coherence equations for lax and oplax functors -/

private theorem looseArrow_three_cell_heq {A : Type*} [Category A] [PseudoDoubleCategory A]
    {a b : A} {m₁ m₂ m₃ m₄ : Loose a b}
    (c₁ : Globular m₁ m₂) (c₂ : Globular m₂ m₃) (c₃ : Globular m₃ m₄)
    (φ : (⟨a, b, m₁⟩ : LooseArrow A) ⟶ ⟨a, b, m₂⟩)
    (ψ : (⟨a, b, m₂⟩ : LooseArrow A) ⟶ ⟨a, b, m₃⟩)
    (χ : (⟨a, b, m₃⟩ : LooseArrow A) ⟶ ⟨a, b, m₄⟩)
    (hc₁ : φ.cell ≍ c₁) (hc₂ : ψ.cell ≍ c₂) (hc₃ : χ.cell ≍ c₃)
    (hφL : φ.left = 𝟙 a) (hφR : φ.right = 𝟙 b)
    (hψL : ψ.left = 𝟙 a) (hψR : ψ.right = 𝟙 b)
    (hχL : χ.left = 𝟙 a) (hχR : χ.right = 𝟙 b) :
    (φ ≫ ψ ≫ χ).cell ≍ Globular.comp c₁ (Globular.comp c₂ c₃) := by
  have h23 : (ψ ≫ χ).cell ≍ Globular.comp c₂ c₃ := by
    rw [LooseArrow.comp_cell, Globular.comp_def]
    apply PseudoDoubleCategory.vcomp_heq_of_heq <;>
      first | rfl | exact hψL | exact hψR | exact hχL | exact hχR | exact hc₂ | exact hc₃
  have h23L : (ψ ≫ χ).left = 𝟙 a := by rw [LooseArrow.comp_left, hψL, hχL, Category.id_comp]
  have h23R : (ψ ≫ χ).right = 𝟙 b := by rw [LooseArrow.comp_right, hψR, hχR, Category.id_comp]
  rw [LooseArrow.comp_cell, Globular.comp_def]
  apply PseudoDoubleCategory.vcomp_heq_of_heq <;>
    first | rfl | exact hφL | exact hφR | exact h23L | exact h23R | exact hc₁ | exact h23

private theorem lax_mapUnit_left_hom (G : LaxDoubleFunctor E D) (Y : LooseArrow E) :
    (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapUnit Y.src, cellId (G.mapLoose Y.loose)⟩ :
        (leftUnitorPair D).obj (G.mapLooseArrow.obj Y) ⟶
          G.mapComposablePair.obj ((leftUnitorPair E).obj Y)) ≫
      G.mapCompNatTrans.app ((leftUnitorPair E).obj Y) ≫
      G.mapLooseArrow.map ((leftUnitorNatIso E).hom.app Y) =
    (leftUnitorNatIso D).hom.app (G.mapLooseArrow.obj Y) := by
  refine LooseArrow.Hom.ext'
    (by simp only [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, leftUnitorNatIso_hom_app]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id Y.src)))
    (by simp only [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, leftUnitorNatIso_hom_app]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id Y.tgt))) ?_
  have hL := looseArrow_three_cell_heq
    (Globular.whiskerRight (G.mapUnit Y.src) (G.mapLoose Y.loose))
    (G.mapComp (looseId Y.src) Y.loose) (G.mapGlobular (leftUnitor Y.loose))
    ((hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapUnit Y.src, cellId (G.mapLoose Y.loose)⟩ :
        (leftUnitorPair D).obj (G.mapLooseArrow.obj Y) ⟶
          G.mapComposablePair.obj ((leftUnitorPair E).obj Y)))
    (G.mapCompNatTrans.app ((leftUnitorPair E).obj Y))
    (G.mapLooseArrow.map ((leftUnitorNatIso E).hom.app Y))
    (by rw [Globular.whiskerRight_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]
        exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]; exact G.map_id Y.src)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]; exact G.map_id Y.tgt)
  refine hL.trans ((heq_of_eq (G.mapUnit_left Y.loose)).trans ?_)
  rw [leftUnitorNatIso_hom_app]
  rfl

private theorem lax_mapUnit_right_hom (G : LaxDoubleFunctor E D) (Y : LooseArrow E) :
    (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose Y.loose), G.mapUnit Y.tgt⟩ :
        (rightUnitorPair D).obj (G.mapLooseArrow.obj Y) ⟶
          G.mapComposablePair.obj ((rightUnitorPair E).obj Y)) ≫
      G.mapCompNatTrans.app ((rightUnitorPair E).obj Y) ≫
      G.mapLooseArrow.map ((rightUnitorNatIso E).hom.app Y) =
    (rightUnitorNatIso D).hom.app (G.mapLooseArrow.obj Y) := by
  refine LooseArrow.Hom.ext'
    (by simp only [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, rightUnitorNatIso_hom_app]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id Y.src)))
    (by simp only [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, rightUnitorNatIso_hom_app]
        exact (Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id Y.tgt))) ?_
  have hL := looseArrow_three_cell_heq
    (Globular.whiskerLeft (G.mapLoose Y.loose) (G.mapUnit Y.tgt))
    (G.mapComp Y.loose (looseId Y.tgt)) (G.mapGlobular (rightUnitor Y.loose))
    ((hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose Y.loose), G.mapUnit Y.tgt⟩ :
        (rightUnitorPair D).obj (G.mapLooseArrow.obj Y) ⟶
          G.mapComposablePair.obj ((rightUnitorPair E).obj Y)))
    (G.mapCompNatTrans.app ((rightUnitorPair E).obj Y))
    (G.mapLooseArrow.map ((rightUnitorNatIso E).hom.app Y))
    (by rw [Globular.whiskerLeft_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]
        exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]; exact G.map_id Y.src)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]; exact G.map_id Y.tgt)
  refine hL.trans ((heq_of_eq (G.mapUnit_right Y.loose)).trans ?_)
  rw [rightUnitorNatIso_hom_app]
  rfl

private theorem lax_mapComp_assoc_hom_left (G : LaxDoubleFunctor E D)
    (T : LooseArrow.ComposableTriple E) :
    ((associatorNatIso D).hom.app (G.mapComposableTriple.obj T) ≫
        (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose T.fstLoose),
            G.mapComp T.sndLoose T.thdLoose⟩ :
            (pairRight D).obj (G.mapComposableTriple.obj T) ⟶
              G.mapComposablePair.obj ((pairRight E).obj T)) ≫
        G.mapCompNatTrans.app ((pairRight E).obj T)).cell ≍
      Globular.comp
        (associator (G.mapLoose T.fstLoose) (G.mapLoose T.sndLoose) (G.mapLoose T.thdLoose))
        (Globular.comp
          (Globular.whiskerLeft (G.mapLoose T.fstLoose) (G.mapComp T.sndLoose T.thdLoose))
          (G.mapComp T.fstLoose (T.sndLoose ⊙ T.thdLoose))) :=
  looseArrow_three_cell_heq _ _ _ _ _ _
    (by rw [associatorNatIso_hom_app]; rfl) (by rw [Globular.whiskerLeft_def]; rfl) HEq.rfl
    (by rw [associatorNatIso_hom_app]; rfl) (by rw [associatorNatIso_hom_app]; rfl)
    rfl rfl rfl rfl

private theorem lax_mapComp_assoc_hom_right (G : LaxDoubleFunctor E D)
    (T : LooseArrow.ComposableTriple E) :
    ((hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapComp T.fstLoose T.sndLoose,
            cellId (G.mapLoose T.thdLoose)⟩ :
            (pairLeft D).obj (G.mapComposableTriple.obj T) ⟶
              G.mapComposablePair.obj ((pairLeft E).obj T)) ≫
        G.mapCompNatTrans.app ((pairLeft E).obj T) ≫
        G.mapLooseArrow.map ((associatorNatIso E).hom.app T)).cell ≍
      Globular.comp
        (Globular.whiskerRight (G.mapComp T.fstLoose T.sndLoose) (G.mapLoose T.thdLoose))
        (Globular.comp (G.mapComp (T.fstLoose ⊙ T.sndLoose) T.thdLoose)
          (G.mapGlobular (associator T.fstLoose T.sndLoose T.thdLoose))) :=
  looseArrow_three_cell_heq _ _ _ _ _ _ (by rw [Globular.whiskerRight_def]; rfl) HEq.rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]
        exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_globular _)).trans
          (Cell.cast_heq _ _ _))
    rfl rfl rfl rfl
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact G.map_id T.obj₀)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact G.map_id T.obj₃)

private theorem lax_mapComp_assoc_hom (G : LaxDoubleFunctor E D)
    (T : LooseArrow.ComposableTriple E) :
    (associatorNatIso D).hom.app (G.mapComposableTriple.obj T) ≫
      (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose T.fstLoose),
          G.mapComp T.sndLoose T.thdLoose⟩ :
          (pairRight D).obj (G.mapComposableTriple.obj T) ⟶
            G.mapComposablePair.obj ((pairRight E).obj T)) ≫
      G.mapCompNatTrans.app ((pairRight E).obj T) =
    (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapComp T.fstLoose T.sndLoose,
          cellId (G.mapLoose T.thdLoose)⟩ :
          (pairLeft D).obj (G.mapComposableTriple.obj T) ⟶
            G.mapComposablePair.obj ((pairLeft E).obj T)) ≫
      G.mapCompNatTrans.app ((pairLeft E).obj T) ≫
      G.mapLooseArrow.map ((associatorNatIso E).hom.app T) := by
  refine LooseArrow.Hom.ext'
    (by simp only [LooseArrow.comp_left, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, associatorNatIso_hom_app]
        exact ((Category.id_comp _).trans (Category.id_comp _)).trans
          ((Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id T.obj₀))).symm)
    (by simp only [LooseArrow.comp_right, PrelaxDoubleFunctor.mapLooseArrow_map,
          hcompFunctor_map, LaxDoubleFunctor.mapCompNatTrans_app, associatorNatIso_hom_app]
        exact ((Category.id_comp _).trans (Category.id_comp _)).trans
          ((Category.id_comp _).trans ((Category.id_comp _).trans (G.map_id T.obj₃))).symm)
    ((lax_mapComp_assoc_hom_left G T).trans
      ((heq_of_eq (G.mapComp_assoc T.fstLoose T.sndLoose T.thdLoose).symm).trans
        (lax_mapComp_assoc_hom_right G T).symm))

private theorem leftUnitor_unit_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (X : LooseArrow D) :
    let φ : (F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ⟶
        (leftUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapUnit G adj X.src, cellId (F.mapLoose X.loose)⟩
    adj.adjPair.unit.app ((leftUnitorPair D).obj X) ≫ G.mapComposablePair.map φ =
      (leftUnitorPair D).map (adj.adj₁.unit.app X) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapUnit (F.obj X.src), cellId (G.mapLoose (F.mapLoose X.loose))⟩ :
          (leftUnitorPair D).obj ((F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ⟶
            G.mapComposablePair.obj ((leftUnitorPair E).obj (F.mapLooseArrow.obj X))) := by
  intro φ
  refine LooseArrow.ComposablePair.Hom.ext'
    (by simp only [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, leftUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_left _).symm.trans (Category.comp_id _).symm))
    (by simp only [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, leftUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_left _).symm.trans (Category.comp_id _).symm))
    (by simp only [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, leftUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_right _).symm.trans (Category.comp_id _).symm))
    ?_ ?_
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.comp_fstCell]
    have hm := unit_mateEquiv_symm adj.adj₀ adj.adj₁ G.mapUnitNatTrans X.src
    dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
      unit_obj] at hm
    apply vcomp_heq_of_comp_eq hm.symm
    · exact adj.unit_left _
    · exact adj.unit_right _
    · exact (Cell.cast_heq _ _ _).symm
    · exact congrArg G.map (symm_mapUnitNatTrans_left G adj X.src)
    · exact congrArg G.map (symm_mapUnitNatTrans_right G adj X.src)
    · dsimp only [PrelaxDoubleFunctor.mapLooseArrow]
      exact (Cell.cast_heq _ _ _).symm.trans
        (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm)
    · exact (adj.unit_left X).symm
    · exact (adj.unit_left X).symm
    · exact congr_arg_heq unitCell (adj.unit_left X).symm
    · rfl
    · rfl
    · exact HEq.rfl
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.comp_sndCell]
    refine PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl (adj.unit_left X).symm
      (adj.unit_right X).symm (G.map_id _) (G.map_id _) (Cell.cast_heq _ _ _) ?_ rfl rfl rfl rfl
    exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_id _)).trans (Cell.cast_heq _ _ _)

private theorem ofLaxRightAdjoint_mapUnit_left_hom {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (X : LooseArrow D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φ : (F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ⟶
        (leftUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapUnit G adj X.src, cellId (F.mapLoose X.loose)⟩
    μ.app ((leftUnitorPair D).obj X) ≫ (hcompFunctor E).map φ ≫
        (leftUnitorNatIso E).hom.app (F.mapLooseArrow.obj X) =
      F.mapLooseArrow.map ((leftUnitorNatIso D).hom.app X) := by
  intro μ φ
  apply (adj.adj₁.homEquiv ((leftUnitorPair D ⋙ hcompFunctor D).obj X)
    (F.mapLooseArrow.obj X)).injective
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, G.mapLooseArrow.map_comp]
  have hmu := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans
    ((leftUnitorPair D).obj X)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hmu
  rw [← Category.assoc, ← Category.assoc, ← hmu]
  have hnat := G.mapCompNatTrans.naturality φ
  dsimp only [Functor.comp_map] at hnat
  rw [Category.assoc _ (G.mapCompNatTrans.app _), ← hnat]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, leftUnitor_unit_factor G adj X, Functor.map_comp_assoc]
  refine (congrArg (_ ≫ ·) (lax_mapUnit_left_hom G (F.mapLooseArrow.obj X))).trans ?_
  exact ((leftUnitorNatIso D).hom.naturality (adj.adj₁.unit.app X)).trans
    (adj.adj₁.unit.naturality ((leftUnitorNatIso D).hom.app X))

private theorem ofLaxRightAdjoint_mapUnit_left {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b : D} (m : Loose a b) :
    Globular.comp (symmMapComp G adj (looseId a) m)
        (Globular.comp (Globular.whiskerRight (symmMapUnit G adj a) (F.mapLoose m))
          (leftUnitor (F.mapLoose m))) =
      F.mapGlobular (leftUnitor m) := by
  let X : LooseArrow D := ⟨a, b, m⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φ : (F.mapComposablePair.obj ((leftUnitorPair D).obj X)) ⟶
      (leftUnitorPair E).obj (F.mapLooseArrow.obj X) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapUnit G adj a, cellId (F.mapLoose m)⟩
  have hL := looseArrow_three_cell_heq
    (symmMapComp G adj (looseId a) m)
    (Globular.whiskerRight (symmMapUnit G adj a) (F.mapLoose m))
    (leftUnitor (F.mapLoose m))
    (μ.app ((leftUnitorPair D).obj X)) ((hcompFunctor E).map φ)
    ((leftUnitorNatIso E).hom.app (F.mapLooseArrow.obj X))
    (Cell.cast_heq _ _ _).symm (by rw [Globular.whiskerRight_def]; rfl)
    (by rw [leftUnitorNatIso_hom_app]; rfl)
    (symm_mapCompNatTrans_left G adj _) (symm_mapCompNatTrans_right G adj _)
    rfl rfl (by rw [leftUnitorNatIso_hom_app]; rfl) (by rw [leftUnitorNatIso_hom_app]; rfl)
  have hR : (F.mapLooseArrow.map ((leftUnitorNatIso D).hom.app X)).cell ≍
      F.mapGlobular (leftUnitor m) := by
    rw [PrelaxDoubleFunctor.mapLooseArrow_map, leftUnitorNatIso_hom_app]
    exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell
    (ofLaxRightAdjoint_mapUnit_left_hom G adj X)).trans hR))

private theorem rightUnitor_unit_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (X : LooseArrow D) :
    let φ : (F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ⟶
        (rightUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose X.loose), symmMapUnit G adj X.tgt⟩
    adj.adjPair.unit.app ((rightUnitorPair D).obj X) ≫ G.mapComposablePair.map φ =
      (rightUnitorPair D).map (adj.adj₁.unit.app X) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose X.loose)), G.mapUnit (F.obj X.tgt)⟩ :
          (rightUnitorPair D).obj ((F.mapLooseArrow ⋙ G.mapLooseArrow).obj X) ⟶
            G.mapComposablePair.obj ((rightUnitorPair E).obj (F.mapLooseArrow.obj X))) := by
  intro φ
  refine LooseArrow.ComposablePair.Hom.ext'
    (by simp only [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, rightUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_left _).symm.trans (Category.comp_id _).symm))
    (by simp only [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, rightUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_right _).symm.trans (Category.comp_id _).symm))
    (by simp only [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, rightUnitorPair_map]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          ((adj.unit_right _).symm.trans (Category.comp_id _).symm))
    ?_ ?_
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.comp_fstCell]
    refine PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl (adj.unit_left X).symm
      (adj.unit_right X).symm (G.map_id _) (G.map_id _) (Cell.cast_heq _ _ _) ?_ rfl rfl rfl rfl
    exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_id _)).trans (Cell.cast_heq _ _ _)
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.comp_sndCell]
    have hm := unit_mateEquiv_symm adj.adj₀ adj.adj₁ G.mapUnitNatTrans X.tgt
    dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
      unit_obj] at hm
    apply vcomp_heq_of_comp_eq hm.symm
    · exact adj.unit_left _
    · exact adj.unit_right _
    · exact (Cell.cast_heq _ _ _).symm
    · exact congrArg G.map (symm_mapUnitNatTrans_left G adj X.tgt)
    · exact congrArg G.map (symm_mapUnitNatTrans_right G adj X.tgt)
    · dsimp only [PrelaxDoubleFunctor.mapLooseArrow]
      exact (Cell.cast_heq _ _ _).symm.trans
        (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm)
    · exact (adj.unit_right X).symm
    · exact (adj.unit_right X).symm
    · exact congr_arg_heq unitCell (adj.unit_right X).symm
    · rfl
    · rfl
    · exact HEq.rfl

private theorem ofLaxRightAdjoint_mapUnit_right_hom {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (X : LooseArrow D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φ : (F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ⟶
        (rightUnitorPair E).obj (F.mapLooseArrow.obj X) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose X.loose), symmMapUnit G adj X.tgt⟩
    μ.app ((rightUnitorPair D).obj X) ≫ (hcompFunctor E).map φ ≫
        (rightUnitorNatIso E).hom.app (F.mapLooseArrow.obj X) =
      F.mapLooseArrow.map ((rightUnitorNatIso D).hom.app X) := by
  intro μ φ
  apply (adj.adj₁.homEquiv ((rightUnitorPair D ⋙ hcompFunctor D).obj X)
    (F.mapLooseArrow.obj X)).injective
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, G.mapLooseArrow.map_comp]
  have hmu := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans
    ((rightUnitorPair D).obj X)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hmu
  rw [← Category.assoc, ← Category.assoc, ← hmu]
  have hnat := G.mapCompNatTrans.naturality φ
  dsimp only [Functor.comp_map] at hnat
  rw [Category.assoc _ (G.mapCompNatTrans.app _), ← hnat]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, rightUnitor_unit_factor G adj X, Functor.map_comp_assoc]
  refine (congrArg (_ ≫ ·) (lax_mapUnit_right_hom G (F.mapLooseArrow.obj X))).trans ?_
  exact ((rightUnitorNatIso D).hom.naturality (adj.adj₁.unit.app X)).trans
    (adj.adj₁.unit.naturality ((rightUnitorNatIso D).hom.app X))

private theorem ofLaxRightAdjoint_mapUnit_right {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b : D} (m : Loose a b) :
    Globular.comp (symmMapComp G adj m (looseId b))
        (Globular.comp (Globular.whiskerLeft (F.mapLoose m) (symmMapUnit G adj b))
          (rightUnitor (F.mapLoose m))) =
      F.mapGlobular (rightUnitor m) := by
  let X : LooseArrow D := ⟨a, b, m⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φ : (F.mapComposablePair.obj ((rightUnitorPair D).obj X)) ⟶
      (rightUnitorPair E).obj (F.mapLooseArrow.obj X) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose m), symmMapUnit G adj b⟩
  have hL := looseArrow_three_cell_heq
    (symmMapComp G adj m (looseId b))
    (Globular.whiskerLeft (F.mapLoose m) (symmMapUnit G adj b))
    (rightUnitor (F.mapLoose m))
    (μ.app ((rightUnitorPair D).obj X)) ((hcompFunctor E).map φ)
    ((rightUnitorNatIso E).hom.app (F.mapLooseArrow.obj X))
    (Cell.cast_heq _ _ _).symm (by rw [Globular.whiskerLeft_def]; rfl)
    (by rw [rightUnitorNatIso_hom_app]; rfl)
    (symm_mapCompNatTrans_left G adj _) (symm_mapCompNatTrans_right G adj _)
    rfl rfl (by rw [rightUnitorNatIso_hom_app]; rfl) (by rw [rightUnitorNatIso_hom_app]; rfl)
  have hR : (F.mapLooseArrow.map ((rightUnitorNatIso D).hom.app X)).cell ≍
      F.mapGlobular (rightUnitor m) := by
    rw [PrelaxDoubleFunctor.mapLooseArrow_map, rightUnitorNatIso_hom_app]
    exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell
    (ofLaxRightAdjoint_mapUnit_right_hom G adj X)).trans hR))

private theorem pairRight_comp_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (T : LooseArrow.ComposableTriple D) :
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    adj.adjPair.unit.app ((pairRight D).obj T) ≫ G.mapComposablePair.map φR =
      (pairRight D).map (adj.adjTriple.unit.app T) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose T.fstLoose)),
          G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose)⟩ :
          (pairRight D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairRight E).obj (F.mapComposableTriple.obj T))) := by
  intro φR
  refine LooseArrow.ComposablePair.Hom.ext'
    (by simp only [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairRight_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    (by simp only [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairRight_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    (by simp only [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairRight_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    ?_ ?_
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.comp_fstCell]
    refine PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl (G.map_id _) (G.map_id _)
      HEq.rfl ?_ rfl rfl rfl rfl
    exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_id _)).trans (Cell.cast_heq _ _ _)
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.comp_sndCell]
    let P : LooseArrow.ComposablePair D := ⟨T.obj₁, T.obj₂, T.obj₃, T.sndLoose, T.thdLoose⟩
    have hm := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans P
    dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
      hcompFunctor_obj] at hm
    refine vcomp_heq_of_comp_eq hm.symm (adj.unit_left _) (adj.unit_right _)
      (Cell.cast_heq _ _ _).symm (congrArg G.map (symm_mapCompNatTrans_left G adj P))
      (congrArg G.map (symm_mapCompNatTrans_right G adj P))
      ((Cell.cast_heq _ _ _).symm.trans
        (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm))
      rfl rfl HEq.rfl rfl rfl HEq.rfl _ _ _ _

private theorem pairLeft_comp_factor {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) (T : LooseArrow.ComposableTriple D) :
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    adj.adjPair.unit.app ((pairLeft D).obj T) ≫ G.mapComposablePair.map φL =
      (pairLeft D).map (adj.adjTriple.unit.app T) ≫
        (⟨𝟙 _, 𝟙 _, 𝟙 _, G.mapComp (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose),
          cellId (G.mapLoose (F.mapLoose T.thdLoose))⟩ :
          (pairLeft D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairLeft E).obj (F.mapComposableTriple.obj T))) := by
  intro φL
  refine LooseArrow.ComposablePair.Hom.ext'
    (by simp only [LooseArrow.ComposablePair.comp_left, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairLeft_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    (by simp only [LooseArrow.ComposablePair.comp_mid, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairLeft_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    (by simp only [LooseArrow.ComposablePair.comp_right, PrelaxDoubleFunctor.mapComposablePair_map,
          PrelaxAdjunction.adjPair_unit_app, pairLeft_map, PrelaxAdjunction.adjTriple_unit_app]
        exact ((congrArg (_ ≫ ·) (G.map_id _)).trans (Category.comp_id _)).trans
          (Category.comp_id _).symm)
    ?_ ?_
  · rw [LooseArrow.ComposablePair.comp_fstCell, LooseArrow.ComposablePair.comp_fstCell]
    let P : LooseArrow.ComposablePair D := ⟨T.obj₀, T.obj₁, T.obj₂, T.fstLoose, T.sndLoose⟩
    have hm := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans P
    dsimp only [Functor.id_obj, Functor.comp_obj, PrelaxDoubleFunctor.mapLooseArrow_obj,
      hcompFunctor_obj] at hm
    refine vcomp_heq_of_comp_eq hm.symm (adj.unit_left _) (adj.unit_right _)
      (Cell.cast_heq _ _ _).symm (congrArg G.map (symm_mapCompNatTrans_left G adj P))
      (congrArg G.map (symm_mapCompNatTrans_right G adj P))
      ((Cell.cast_heq _ _ _).symm.trans
        (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_cast _ _ _).symm))
      rfl rfl HEq.rfl rfl rfl HEq.rfl _ _ _ _
  · rw [LooseArrow.ComposablePair.comp_sndCell, LooseArrow.ComposablePair.comp_sndCell]
    refine PseudoDoubleCategory.vcomp_heq_of_heq rfl rfl rfl rfl rfl (G.map_id _) (G.map_id _)
      HEq.rfl ?_ rfl rfl rfl rfl
    exact (heq_of_eq (G.toPrelaxDoubleFunctor.mapCell_id _)).trans (Cell.cast_heq _ _ _)

private theorem ofLaxRightAdjoint_mapComp_assoc_hom_L {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    adj.adj₁.unit.app ((hcompFunctor D).obj ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map (F.mapLooseArrow.map ((associatorNatIso D).hom.app T)) ≫
        G.mapLooseArrow.map (μ.app ((pairRight D).obj T)) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φR) =
      (hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫
        (associatorNatIso D).hom.app (G.mapComposableTriple.obj (F.mapComposableTriple.obj T)) ≫
        (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (G.mapLoose (F.mapLoose T.fstLoose)),
          G.mapComp (F.mapLoose T.sndLoose) (F.mapLoose T.thdLoose)⟩ :
          (pairRight D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairRight E).obj (F.mapComposableTriple.obj T))) ≫
        G.mapCompNatTrans.app ((pairRight E).obj (F.mapComposableTriple.obj T)) := by
  intro μ φR
  have hnatA := adj.adj₁.unit.naturality ((associatorNatIso D).hom.app T)
  have hmuR := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans ((pairRight D).obj T)
  have hnatR := G.mapCompNatTrans.naturality φR
  have hnatAssoc := (associatorNatIso D).hom.naturality (adj.adjTriple.unit.app T)
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
    at hnatA hmuR hnatR hnatAssoc
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← hnatA,
    Category.assoc ((associatorNatIso D).hom.app T), ← hmuR, Category.assoc, Category.assoc,
    ← hnatR, ← Category.assoc _ ((hcompFunctor D).map (G.mapComposablePair.map φR)),
    ← Functor.map_comp, pairRight_comp_factor G adj T, Functor.map_comp, Category.assoc,
    ← Category.assoc _ ((hcompFunctor D).map ((pairRight D).map _)), ← hnatAssoc, Category.assoc]

private theorem ofLaxRightAdjoint_mapComp_assoc_hom_R {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    adj.adj₁.unit.app ((hcompFunctor D).obj ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map (μ.app ((pairLeft D).obj T)) ≫
        G.mapLooseArrow.map ((hcompFunctor E).map φL) ≫
        G.mapLooseArrow.map ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T)) =
      (hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫
        (hcompFunctor D).map (⟨𝟙 _, 𝟙 _, 𝟙 _,
          G.mapComp (F.mapLoose T.fstLoose) (F.mapLoose T.sndLoose),
          cellId (G.mapLoose (F.mapLoose T.thdLoose))⟩ :
          (pairLeft D).obj ((F.mapComposableTriple ⋙ G.mapComposableTriple).obj T) ⟶
            G.mapComposablePair.obj ((pairLeft E).obj (F.mapComposableTriple.obj T))) ≫
        G.mapCompNatTrans.app ((pairLeft E).obj (F.mapComposableTriple.obj T)) ≫
        G.mapLooseArrow.map ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T)) := by
  intro μ φL
  have hmuL := unit_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans ((pairLeft D).obj T)
  have hnatL := G.mapCompNatTrans.naturality φL
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hmuL hnatL
  rw [← Category.assoc, ← Category.assoc, ← hmuL, Category.assoc, Category.assoc,
    ← Category.assoc (G.mapCompNatTrans.app _), ← hnatL, ← Category.assoc,
    ← Category.assoc _ ((hcompFunctor D).map (G.mapComposablePair.map φL)),
    ← Functor.map_comp, pairLeft_comp_factor G adj T, Functor.map_comp, Category.assoc,
    Category.assoc]

private theorem ofLaxRightAdjoint_mapComp_assoc_hom {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    (T : LooseArrow.ComposableTriple D) :
    let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
    let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
        (pairRight E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose T.fstLoose), symmMapComp G adj T.sndLoose T.thdLoose⟩
    let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
        (pairLeft E).obj (F.mapComposableTriple.obj T) :=
      ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj T.fstLoose T.sndLoose, cellId (F.mapLoose T.thdLoose)⟩
    F.mapLooseArrow.map ((associatorNatIso D).hom.app T) ≫
        μ.app ((pairRight D).obj T) ≫ (hcompFunctor E).map φR =
      μ.app ((pairLeft D).obj T) ≫ (hcompFunctor E).map φL ≫
        (associatorNatIso E).hom.app (F.mapComposableTriple.obj T) := by
  intro μ φR φL
  apply (adj.adj₁.homEquiv ((pairLeft D ⋙ hcompFunctor D).obj T)
    ((F.mapComposableTriple ⋙ pairRight E ⋙ hcompFunctor E).obj T)).injective
  simp only [Adjunction.homEquiv_unit, Functor.comp_obj, G.mapLooseArrow.map_comp]
  exact (ofLaxRightAdjoint_mapComp_assoc_hom_L G adj T).trans
    ((congrArg ((hcompFunctor D).map ((pairLeft D).map (adj.adjTriple.unit.app T)) ≫ ·)
      (lax_mapComp_assoc_hom G (F.mapComposableTriple.obj T))).trans
      (ofLaxRightAdjoint_mapComp_assoc_hom_R G adj T).symm)

private theorem ofLaxRightAdjoint_mapComp_assoc {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    {a b c d : D} (m : Loose a b) (n : Loose b c) (p : Loose c d) :
    Globular.comp (F.mapGlobular (associator m n p))
        (Globular.comp (symmMapComp G adj m (n ⊙ p))
          (Globular.whiskerLeft (F.mapLoose m) (symmMapComp G adj n p))) =
      Globular.comp (symmMapComp G adj (m ⊙ n) p)
        (Globular.comp (Globular.whiskerRight (symmMapComp G adj m n) (F.mapLoose p))
          (associator (F.mapLoose m) (F.mapLoose n) (F.mapLoose p))) := by
  let T : LooseArrow.ComposableTriple D := ⟨a, b, c, d, m, n, p⟩
  let μ := (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans
  let φR : (F.mapComposablePair.obj ((pairRight D).obj T)) ⟶
      (pairRight E).obj (F.mapComposableTriple.obj T) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, cellId (F.mapLoose m), symmMapComp G adj n p⟩
  let φL : (F.mapComposablePair.obj ((pairLeft D).obj T)) ⟶
      (pairLeft E).obj (F.mapComposableTriple.obj T) :=
    ⟨𝟙 _, 𝟙 _, 𝟙 _, symmMapComp G adj m n, cellId (F.mapLoose p)⟩
  have hL := looseArrow_three_cell_heq
    (F.mapGlobular (associator m n p)) (symmMapComp G adj m (n ⊙ p))
    (Globular.whiskerLeft (F.mapLoose m) (symmMapComp G adj n p))
    (F.mapLooseArrow.map ((associatorNatIso D).hom.app T))
    (μ.app ((pairRight D).obj T)) ((hcompFunctor E).map φR)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]
        exact (heq_of_eq (F.mapCell_globular _)).trans (Cell.cast_heq _ _ _))
    (Cell.cast_heq _ _ _).symm (by rw [Globular.whiskerLeft_def]; rfl)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id a)
    (by rw [PrelaxDoubleFunctor.mapLooseArrow_map, associatorNatIso_hom_app]; exact F.map_id d)
    (symm_mapCompNatTrans_left G adj _) (symm_mapCompNatTrans_right G adj _) rfl rfl
  have hR := looseArrow_three_cell_heq
    (symmMapComp G adj (m ⊙ n) p)
    (Globular.whiskerRight (symmMapComp G adj m n) (F.mapLoose p))
    (associator (F.mapLoose m) (F.mapLoose n) (F.mapLoose p))
    (μ.app ((pairLeft D).obj T)) ((hcompFunctor E).map φL)
    ((associatorNatIso E).hom.app (F.mapComposableTriple.obj T))
    (Cell.cast_heq _ _ _).symm (by rw [Globular.whiskerRight_def]; rfl)
    (by rw [associatorNatIso_hom_app]; rfl)
    (symm_mapCompNatTrans_left G adj _) (symm_mapCompNatTrans_right G adj _)
    rfl rfl (by rw [associatorNatIso_hom_app]; rfl) (by rw [associatorNatIso_hom_app]; rfl)
  exact eq_of_heq (hL.symm.trans ((congr_arg_heq LooseArrow.Hom.cell
    (ofLaxRightAdjoint_mapComp_assoc_hom G adj T)).trans hR))

end Helpers

/-! ### Doctrinal construction and uniqueness -/

/-- By doctrinal adjunction, a prelax left adjoint to a lax double functor `G` inherits a
canonical oplax double functor structure whose comparison cells are the inverse mates of `G`'s
lax comparisons. -/
@[expose] def OplaxDoubleFunctor.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    OplaxDoubleFunctor D E where
  __ := F
  mapUnit a := (((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans).app a).cell.cast
    (by exact symm_mapUnitNatTrans_left G adj a)
    (by exact symm_mapUnitNatTrans_right G adj a)
  mapComp m n := (((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans).app
    ⟨_, _, _, m, n⟩).cell.cast
      (by exact symm_mapCompNatTrans_left G adj ⟨_, _, _, m, n⟩)
      (by exact symm_mapCompNatTrans_right G adj ⟨_, _, _, m, n⟩)
  mapUnit_naturality f := by exact ofLaxRightAdjoint_mapUnit_naturality G adj f
  mapComp_naturality α β := by exact ofLaxRightAdjoint_mapComp_naturality G adj α β
  mapComp_assoc m n p := by exact ofLaxRightAdjoint_mapComp_assoc G adj m n p
  mapUnit_left m := by exact ofLaxRightAdjoint_mapUnit_left G adj m
  mapUnit_right m := by exact ofLaxRightAdjoint_mapUnit_right G adj m

@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).toPrelaxDoubleFunctor = F := (rfl)

@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapUnitNatTrans =
      (mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans := by
  apply NatTrans.ext
  funext a
  exact LooseArrow.Hom.ext'
    (symm_mapUnitNatTrans_left G adj a).symm
    (symm_mapUnitNatTrans_right G adj a).symm
    (Cell.cast_heq _ _ _)

@[simp]
theorem OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapCompNatTrans =
      (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans := by
  apply NatTrans.ext
  funext X
  exact LooseArrow.Hom.ext'
    (symm_mapCompNatTrans_left G adj X).symm
    (symm_mapCompNatTrans_right G adj X).symm
    (Cell.cast_heq _ _ _)

/-- The canonical oplax–lax adjunction witnessing `OplaxDoubleFunctor.ofLaxRightAdjoint G adj` as
left adjoint to `G`. -/
@[expose] def OplaxLaxAdjunction.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    OplaxLaxAdjunction (OplaxDoubleFunctor.ofLaxRightAdjoint G adj) G where
  toPrelaxAdjunction := adj
  mate_mapUnit := by
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans]
    exact (mateEquiv adj.adj₀ adj.adj₁).apply_symm_apply G.mapUnitNatTrans
  mate_mapComp := by
    rw [OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans]
    exact (mateEquiv adj.adjPair adj.adj₁).apply_symm_apply G.mapCompNatTrans

@[simp]
theorem OplaxLaxAdjunction.ofLaxRightAdjoint_toPrelaxAdjunction {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxLaxAdjunction.ofLaxRightAdjoint G adj).toPrelaxAdjunction = adj := (rfl)

/-- The oplax structure on the left adjoint of an oplax–lax adjunction is uniquely determined by
the lax structure on the right adjoint and the underlying prelax adjunction. -/
theorem OplaxDoubleFunctor.eq_ofLaxRightAdjoint {F : OplaxDoubleFunctor D E}
    {G : LaxDoubleFunctor E D} (adj : OplaxLaxAdjunction F G) :
    F = OplaxDoubleFunctor.ofLaxRightAdjoint G adj.toPrelaxAdjunction := by
  refine OplaxDoubleFunctor.hext rfl ?_ ?_
  · intro a
    have hcell := congr_arg_heq
      (fun τ : (unit D ⋙ F.mapLooseArrow ⟶ F.toFunctor ⋙ unit E) => (τ.app a).cell)
      adj.mate_mapUnit_symm.symm
    exact hcell.trans (Cell.cast_heq _ _ _).symm
  · intro a b c m n
    have hcell := congr_arg_heq
      (fun τ : (hcompFunctor D ⋙ F.mapLooseArrow ⟶ F.mapComposablePair ⋙ hcompFunctor E) =>
        (τ.app ⟨a, b, c, m, n⟩).cell)
      adj.mate_mapComp_symm.symm
    exact hcell.trans (Cell.cast_heq _ _ _).symm

/-! ### Invertibility criteria and pseudo left adjoints -/

theorem OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (OplaxDoubleFunctor.ofLaxRightAdjoint G adj).IsNormal ↔
      IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) := by
  rw [← OplaxDoubleFunctor.isIso_mapUnitNatTrans_iff,
    OplaxDoubleFunctor.ofLaxRightAdjoint_mapUnitNatTrans]
  exact Iff.rfl

theorem OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor) :
    (∀ {a b c : D} (m : Loose a b) (n : Loose b c),
        IsIsoCell ((OplaxDoubleFunctor.ofLaxRightAdjoint G adj).mapComp m n)) ↔
      IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans) := by
  rw [← OplaxDoubleFunctor.isIso_mapCompNatTrans_iff,
    OplaxDoubleFunctor.ofLaxRightAdjoint_mapCompNatTrans]
  exact Iff.rfl

/-- When the inverse mates of `G.mapUnitNatTrans` and `G.mapCompNatTrans` are isomorphisms, a
prelax left adjoint `F` upgrades to a pseudo double functor `PseudoDoubleFunctor.ofLaxRightAdjoint`.
-/
@[expose] noncomputable def PseudoDoubleFunctor.ofLaxRightAdjoint {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    PseudoDoubleFunctor D E :=
  @PseudoDoubleFunctor.ofOplax _ _ _ _ _ _ (OplaxDoubleFunctor.ofLaxRightAdjoint G adj)
    ((OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff G adj).mpr hUnit)
    ((OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff G adj).mpr hComp)

@[simp]
theorem PseudoDoubleFunctor.ofLaxRightAdjoint_toPrelaxDoubleFunctor {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    (PseudoDoubleFunctor.ofLaxRightAdjoint G adj).toPrelaxDoubleFunctor = F := (rfl)

@[simp]
theorem PseudoDoubleFunctor.ofLaxRightAdjoint_toOplax {F : PrelaxDoubleFunctor D E}
    (G : LaxDoubleFunctor E D) (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [hUnit : IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans)]
    [hComp : IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans)] :
    (PseudoDoubleFunctor.ofLaxRightAdjoint G adj).toOplax =
      OplaxDoubleFunctor.ofLaxRightAdjoint G adj :=
  @PseudoDoubleFunctor.toOplax_ofOplax _ _ _ _ _ _ (OplaxDoubleFunctor.ofLaxRightAdjoint G adj)
    ((OplaxDoubleFunctor.isNormal_ofLaxRightAdjoint_iff G adj).mpr hUnit)
    ((OplaxDoubleFunctor.isIsoCell_ofLaxRightAdjoint_mapComp_iff G adj).mpr hComp)

/-! ### Automatic invertibility for invertible comparisons of `G` and equivalences -/

section IsIso

private theorem isIso_mateEquiv_symm {A B C K : Type*}
    [Category A] [Category B] [Category C] [Category K]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ K} {R₂ : K ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {G : A ⥤ C} {H : B ⥤ K} (α : R₁ ⋙ G ⟶ H ⋙ R₂)
    [IsIso adj₁.unit] [IsIso adj₂.counit] [IsIso α] :
    IsIso ((mateEquiv adj₁ adj₂).symm α) := by
  rw [mateEquiv_symm_apply]
  infer_instance

/-- When `adj₀.unit` and `adj₁.counit` are isomorphisms and `G` is normal, the inverse mate
giving the unit comparison of `OplaxDoubleFunctor.ofLaxRightAdjoint` is an isomorphism. -/
theorem isIso_mateEquiv_symm_mapUnit {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso adj.adj₀.unit] [IsIso adj.adj₁.counit] [G.IsNormal] :
    IsIso ((mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans) :=
  haveI : IsIso G.mapUnitNatTrans := G.isIso_mapUnitNatTrans_iff.mpr inferInstance
  isIso_mateEquiv_symm adj.adj₀ adj.adj₁ G.mapUnitNatTrans

/-- When `adj₁.unit` and `adj₁.counit` are isomorphisms and `G.mapComp` cells are invertible, the
inverse mate giving the composition comparison of `OplaxDoubleFunctor.ofLaxRightAdjoint` is an
isomorphism. -/
theorem isIso_mateEquiv_symm_mapComp {F : PrelaxDoubleFunctor D E} (G : LaxDoubleFunctor E D)
    (adj : PrelaxAdjunction F G.toPrelaxDoubleFunctor)
    [IsIso adj.adj₁.unit] [IsIso adj.adj₁.counit]
    [hG : ∀ {a b c : E} (m : Loose a b) (n : Loose b c), IsIsoCell (G.mapComp m n)] :
    IsIso ((mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans) :=
  haveI : IsIso adj.adjPair.unit := adj.isIso_adjPair_unit
  haveI : IsIso G.mapCompNatTrans := G.isIso_mapCompNatTrans_iff.mpr hG
  isIso_mateEquiv_symm adj.adjPair adj.adj₁ G.mapCompNatTrans

end IsIso

end

end TauCeti
