/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Elements
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.CommutingGrid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Groupoid
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.WeaklyContractible
public import TauCeti.CategoryTheory.Cartesianization.GridRestriction

/-!
# Cartesianizations over the nerve of commuting grids

The spaces of cartesianizations assemble to a presheaf over all marked grids.
It takes values in Kan complexes, weakly contractible when the target admits
pullbacks. Over the cartesian nerve the projection gives a canonical section.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Definition 5.21, Remark 5.22 and Lemma 5.24.
-/

@[expose] public section

open CategoryTheory Limits Cartesianization Simplicial

universe u v

namespace TauCeti.commutingGridNerve

noncomputable section

variable {C : Type u} [Category.{v} C] (E₁ E₂ : MorphismProperty C)

/-- The groupoid of cartesianizations, contravariant for simplex operators. -/
def kartCategories : (commutingGridNerve C E₁ E₂).Elements ⥤ Cat.{v, max u v} where
  obj x := Cat.of (GridKart x.val.val)
  map {x y} f := (GridKart.restrict (F := x.val.val) (D := y.val.val)
    f.hom.unop.toOrderHom f.hom.unop.toOrderHom (congrArg Subtype.val f.map_val)).toCatHom
  map_id x := Cat.Hom.ext (GridKart.restrict_id x.val.val)
  map_comp {x y z} f g := Cat.Hom.ext (GridKart.restrict_comp
    (F := x.val.val) (D := y.val.val) (E := z.val.val)
    f.hom.unop.toOrderHom f.hom.unop.toOrderHom g.hom.unop.toOrderHom g.hom.unop.toOrderHom
    (congrArg Subtype.val f.map_val) (congrArg Subtype.val g.map_val)
    (congrArg Subtype.val (f ≫ g).map_val))

/-- The presheaf of spaces of cartesianizations on the category of simplices. -/
def kart : (commutingGridNerve C E₁ E₂).Elements ⥤ SSet.{max u v} :=
  kartCategories E₁ E₂ ⋙ nerveFunctor

lemma kart_obj (x : (commutingGridNerve C E₁ E₂).Elements) :
    (kart E₁ E₂).obj x = nerve (GridKart x.val.val) := rfl

instance (x : (commutingGridNerve C E₁ E₂).Elements) :
    SSet.KanComplex ((kart E₁ E₂).obj x) := by
  rw [kart_obj]
  infer_instance

theorem isWeaklyContractible_kart_obj [HasPullbacks C]
    (x : (commutingGridNerve C E₁ E₂).Elements) :
    SSet.IsWeaklyContractible ((kart E₁ E₂).obj x) := by
  obtain ⟨A⟩ := (inferInstance : Nonempty (GridKart x.val.val))
  exact A.isTerminal.isWeaklyContractible_nerve

/-- A cartesian grid has a distinguished cartesianization, obtained by projection. -/
def projected (x : (cartesianNerve C E₁ E₂).Elements) : GridKart x.val.val :=
  GridKart.canonical ((isExact_gridProjection_iff _).mpr fun _ _ _ _ hi hj ↦
    x.val.property.isPullback hi hj)

private lemma vertex_comm {A B : Type u} [Category.{v} A] [Category.{v} B] (F : A ⥤ B)
    {a : A} {b : B} (h : F.obj a = b) :
    𝟙 Δ[0] ≫ SSet.yonedaEquiv.symm (nerveEquiv.symm b) =
      SSet.yonedaEquiv.symm (nerveEquiv.symm a) ≫ nerveMap F := by
  erw [Category.id_comp, SSet.yonedaEquiv_symm_comp, nerveMap_app_nerveEquiv_symm, h]

/-- The distinguished choices over cartesian grids commute with every simplex operator. -/
def kartSection : (Functor.const (cartesianNerve C E₁ E₂).Elements).obj Δ[0] ⟶
    (cartesianNerveToCommutingGridNerve C E₁ E₂).mapElements ⋙ kart E₁ E₂ where
  app x := SSet.yonedaEquiv.symm (nerveEquiv.symm (projected E₁ E₂ x))
  naturality x y f := by
    let e : f.hom.unop.toOrderHom.monotone.functor.prod f.hom.unop.toOrderHom.monotone.functor
        ⋙ x.val.val = y.val.val := congrArg Subtype.val f.map_val
    refine vertex_comm (GridKart.restrict _ _ e)
      (a := projected E₁ E₂ x) (b := projected E₁ E₂ y) ?_
    exact GridKart.restrict_canonical _ _ e
      ((isExact_gridProjection_iff _).mpr fun _ _ _ _ hi hj ↦ x.val.property.isPullback hi hj)
      ((isExact_gridProjection_iff _).mpr fun _ _ _ _ hi hj ↦ y.val.property.isPullback hi hj)

end

end TauCeti.commutingGridNerve
