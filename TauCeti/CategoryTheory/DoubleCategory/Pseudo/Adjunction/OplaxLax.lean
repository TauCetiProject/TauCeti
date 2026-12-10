/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Adjunction.Prelax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Lax
public import TauCeti.CategoryTheory.DoubleCategory.Pseudo.Functor.Oplax
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Oplax–lax adjunctions for double categories

An oplax–lax adjunction `OplaxLaxAdjunction F G` between an oplax double functor
`F : OplaxDoubleFunctor D E` and a lax double functor `G : LaxDoubleFunctor E D` consists of a
prelax adjunction between their underlying prelax double functors such that the oplax comparison
cells of `F` and the lax comparison cells of `G` correspond under the mates bijection
(`mate_mapUnit`, `mate_mapComp`).

## Main declarations

* `TauCeti.OplaxLaxAdjunction`: oplax–lax adjunctions extending `PrelaxAdjunction`, with `ext`,
  `mate_mapUnit_symm`, and `mate_mapComp_symm`.

## References

* M. Grandis and R. Paré, *Adjoints for double categories*, Cahiers de Topologie et Géométrie
  Différentielle Catégoriques **45** (2004), no. 3, 193–240, §§3–4.
* M. Shulman, *Framed bicategories and monoidal fibrations*, Theory and Applications of Categories
  **20** (2008), no. 18, 650–738 ([arXiv:0706.1286](https://arxiv.org/abs/0706.1286)), §7.
-/

public section

universe u₁ v₁ w₁ x₁ u₂ v₂ w₂ x₂

namespace TauCeti

open CategoryTheory PseudoDoubleCategoryStruct PseudoDoubleCategory

section

variable {D : Type u₁} [Category.{v₁} D] [PseudoDoubleCategory.{u₁, v₁, w₁, x₁} D]
  {E : Type u₂} [Category.{v₂} E] [PseudoDoubleCategory.{u₂, v₂, w₂, x₂} E]

/-- An oplax–lax adjunction between an oplax double functor `F` and a lax double functor `G`: a
prelax adjunction whose comparison cells for `mapUnit` and `mapComp` correspond under mates. -/
structure OplaxLaxAdjunction (F : OplaxDoubleFunctor D E) (G : LaxDoubleFunctor E D)
    extends PrelaxAdjunction F.toPrelaxDoubleFunctor G.toPrelaxDoubleFunctor where
  /-- The mate of `F.mapUnitNatTrans` is `G.mapUnitNatTrans`. -/
  mate_mapUnit : mateEquiv adj₀ adj₁ F.mapUnitNatTrans = G.mapUnitNatTrans
  /-- The mate of `F.mapCompNatTrans` is `G.mapCompNatTrans`. -/
  mate_mapComp :
    mateEquiv (PrelaxAdjunction.mk adj₀ adj₁ unit_left unit_right counit_left counit_right).adjPair
      adj₁ F.mapCompNatTrans = G.mapCompNatTrans

namespace OplaxLaxAdjunction

/-- Two oplax–lax adjunctions with equal underlying prelax adjunctions are equal. -/
@[ext]
theorem ext {F : OplaxDoubleFunctor D E} {G : LaxDoubleFunctor E D}
    {adj adj' : OplaxLaxAdjunction F G}
    (h : adj.toPrelaxAdjunction = adj'.toPrelaxAdjunction) : adj = adj' := by
  cases adj
  cases adj'
  dsimp only at h
  subst h
  rfl

/-- Inverse mate form of `mate_mapUnit`. -/
theorem mate_mapUnit_symm {F : OplaxDoubleFunctor D E} {G : LaxDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F G) :
    (mateEquiv adj.adj₀ adj.adj₁).symm G.mapUnitNatTrans = F.mapUnitNatTrans :=
  (mateEquiv adj.adj₀ adj.adj₁).symm_apply_eq.mpr adj.mate_mapUnit.symm

/-- Inverse mate form of `mate_mapComp`. -/
theorem mate_mapComp_symm {F : OplaxDoubleFunctor D E} {G : LaxDoubleFunctor E D}
    (adj : OplaxLaxAdjunction F G) :
    (mateEquiv adj.adjPair adj.adj₁).symm G.mapCompNatTrans = F.mapCompNatTrans :=
  (mateEquiv adj.adjPair adj.adj₁).symm_apply_eq.mpr adj.mate_mapComp.symm

end OplaxLaxAdjunction

end

end TauCeti
