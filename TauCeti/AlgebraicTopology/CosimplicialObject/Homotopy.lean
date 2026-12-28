/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import TauCeti.AlgebraicTopology.AlternatingCofaceMapComplex

/-!
# Cochain homotopies from simplicial homotopies of opposite cosimplicial objects

A cosimplicial object `X` of a preadditive category `C` is a simplicial object `X.op` of `Cᵒᵖ`,
and a morphism `f : X ⟶ Y` of cosimplicial objects is a morphism `NatTrans.op f : Y.op ⟶ X.op`.
A simplicial homotopy from `NatTrans.op f` to `NatTrans.op g` therefore consists of maps
`Y.obj ⦋n + 1⦌ ⟶ X.obj ⦋n⦌` satisfying the simplicial homotopy identities read backwards.

This file shows that such a homotopy induces a cochain homotopy between the maps that `f` and `g`
induce on the alternating coface map complexes
(`CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy`), so that `f` and `g` agree on
cohomology. It is obtained from Mathlib's chain homotopy of alternating face map complexes
`CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` (F. Odermatt) in `Cᵒᵖ`, through the
opposite homotopy `Homotopy.unop`, and the identification of the alternating coface map complex
of `X` with the opposite of the alternating face map complex of `X.op`
(`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`). In particular the homology of the latter
is the opposite of the cohomology of the former
(`AlgebraicTopology.alternatingFaceMapComplexOpHomologyIso`), naturally in `X`
(`AlgebraicTopology.alternatingFaceMapComplexOpHomologyIso_hom_naturality`).

This is how the singular cochains of a space with values in a local system, a cosimplicial
module, inherit homotopy invariance from the combinatorial homotopy of singular simplices.
-/

public section

noncomputable section

open CategoryTheory Opposite

open scoped Simplicial

universe v u

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The alternating coface map complex of a cosimplicial object `X` is the opposite of the
alternating face map complex of the simplicial object `X.op` of `Cᵒᵖ`. The components are
identities. -/
def alternatingCofaceMapComplexIsoUnop (X : CosimplicialObject C) :
    (alternatingCofaceMapComplex C).obj X ≅
      ((alternatingFaceMapComplex Cᵒᵖ).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j (hij : i + 1 = j) ↦ by
    subst hij
    -- The two complexes have the same terms only up to unfolding `HomologicalComplex.unop`, so
    -- the identities are removed by unification rather than by rewriting.
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    exact (congrArg Quiver.Hom.unop (alternatingFaceMapComplex_obj_d X.op i)).trans
      ((AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
        (alternatingCofaceMapComplex_obj_d X i).symm)

/-- The components of `AlgebraicTopology.alternatingCofaceMapComplexIsoUnop` are identities. -/
@[simp]
lemma alternatingCofaceMapComplexIsoUnop_hom_f (X : CosimplicialObject C) (n : ℕ) :
    (alternatingCofaceMapComplexIsoUnop X).hom.f n = 𝟙 _ := (rfl)

/-- The components of the inverse of `AlgebraicTopology.alternatingCofaceMapComplexIsoUnop` are
identities. -/
@[simp]
lemma alternatingCofaceMapComplexIsoUnop_inv_f (X : CosimplicialObject C) (n : ℕ) :
    (alternatingCofaceMapComplexIsoUnop X).inv.f n = 𝟙 _ := (rfl)

/-- Under `AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`, the map of alternating coface
map complexes induced by `f : X ⟶ Y` is the opposite of the map of alternating face map complexes
induced by `NatTrans.op f : Y.op ⟶ X.op`. -/
lemma alternatingCofaceMapComplex_map_eq_unop {X Y : CosimplicialObject C} (f : X ⟶ Y) :
    (alternatingCofaceMapComplex C).map f =
      (alternatingCofaceMapComplexIsoUnop X).hom ≫
        (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
          ((alternatingFaceMapComplex Cᵒᵖ).map (NatTrans.op f)).op ≫
        (alternatingCofaceMapComplexIsoUnop Y).inv := by
  ext n
  -- Both components are `f.app ⦋n⦌`, between the identities of terms that agree only up to
  -- unfolding `HomologicalComplex.unop`, so the identities are removed by unification.
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The homology of the alternating face map complex of the simplicial object `X.op` of `Cᵒᵖ` is the
opposite of the cohomology of the alternating coface map complex of the cosimplicial object `X`. -/
def alternatingFaceMapComplexOpHomologyIso [CategoryWithHomology C]
    (X : CosimplicialObject C) (n : ℕ) :
    ((alternatingFaceMapComplex Cᵒᵖ).obj X.op).homology n ≅
      op (((alternatingCofaceMapComplex C).obj X).homology n) :=
  (((alternatingFaceMapComplex Cᵒᵖ).obj X.op).homologyUnop n).op ≪≫
    (HomologicalComplex.homologyMapIso (alternatingCofaceMapComplexIsoUnop X) n).op

/-- The identification of the homology of the alternating face map complex of `X.op` is
`HomologicalComplex.homologyUnop`, followed by the map induced by
`AlgebraicTopology.alternatingCofaceMapComplexIsoUnop`. -/
lemma alternatingFaceMapComplexOpHomologyIso_hom [CategoryWithHomology C]
    (X : CosimplicialObject C) (n : ℕ) :
    (alternatingFaceMapComplexOpHomologyIso X n).hom =
      (((alternatingFaceMapComplex Cᵒᵖ).obj X.op).homologyUnop n).hom.op ≫
        (HomologicalComplex.homologyMap (alternatingCofaceMapComplexIsoUnop X).hom n).op :=
  (rfl)

/-- The identification of the homology of the alternating face map complex of `X.op` with the
opposite of the cohomology of `X` is natural in the cosimplicial object `X`. -/
@[reassoc]
lemma alternatingFaceMapComplexOpHomologyIso_hom_naturality [CategoryWithHomology C]
    {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    HomologicalComplex.homologyMap ((alternatingFaceMapComplex Cᵒᵖ).map (NatTrans.op f)) n ≫
        (alternatingFaceMapComplexOpHomologyIso X n).hom =
      (alternatingFaceMapComplexOpHomologyIso Y n).hom ≫
        (HomologicalComplex.homologyMap ((alternatingCofaceMapComplex C).map f) n).op := by
  let φ := (alternatingFaceMapComplex Cᵒᵖ).map (NatTrans.op f)
  let ψ := (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map φ.op
  -- `homologyUnop` is defined from `homologyOp`, and a complex in `Cᵒᵖ` is the opposite of its
  -- `unop` by definition
  have h₁ : HomologicalComplex.homologyMap φ n ≫
        (((alternatingFaceMapComplex Cᵒᵖ).obj X.op).homologyUnop n).hom.op =
      (((alternatingFaceMapComplex Cᵒᵖ).obj Y.op).homologyUnop n).hom.op ≫
        (HomologicalComplex.homologyMap ψ n).op :=
    HomologicalComplex.homologyOp_hom_naturality ψ n
  have h₂ : (alternatingCofaceMapComplex C).map f ≫ (alternatingCofaceMapComplexIsoUnop Y).hom =
      (alternatingCofaceMapComplexIsoUnop X).hom ≫ ψ := by
    rw [alternatingCofaceMapComplex_map_eq_unop, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h₃ := congrArg (fun χ ↦ (HomologicalComplex.homologyMap χ n).op) h₂
  simp only [HomologicalComplex.homologyMap_comp, op_comp] at h₃
  rw [alternatingFaceMapComplexOpHomologyIso_hom, alternatingFaceMapComplexOpHomologyIso_hom,
    reassoc_of% h₁, Category.assoc, h₃]

end AlgebraicTopology

namespace CategoryTheory.SimplicialObject.Homotopy

open AlgebraicTopology

variable {C : Type u} [Category.{v} C] [Preadditive C] {X Y : CosimplicialObject C} {f g : X ⟶ Y}

/-- A simplicial homotopy from `NatTrans.op f` to `NatTrans.op g`, for morphisms `f g : X ⟶ Y` of
cosimplicial objects, induces a cochain homotopy from the map of alternating coface map complexes
induced by `f` to the map induced by `g`. -/
def toCochainHomotopy (H : Homotopy (NatTrans.op f) (NatTrans.op g)) :
    _root_.Homotopy ((alternatingCofaceMapComplex C).map f)
      ((alternatingCofaceMapComplex C).map g) :=
  (_root_.Homotopy.ofEq (alternatingCofaceMapComplex_map_eq_unop f)).trans
    ((((H.toChainHomotopy.unop).compRight (alternatingCofaceMapComplexIsoUnop Y).inv).compLeft
      (alternatingCofaceMapComplexIsoUnop X).hom).trans
        (_root_.Homotopy.ofEq (alternatingCofaceMapComplex_map_eq_unop g).symm))

/-- The components of `CategoryTheory.SimplicialObject.Homotopy.toCochainHomotopy` are the
opposites of the components of the chain homotopy
`CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy` in `Cᵒᵖ`. -/
lemma toCochainHomotopy_hom (H : Homotopy (NatTrans.op f) (NatTrans.op g)) (i j : ℕ) :
    H.toCochainHomotopy.hom i j = (H.toChainHomotopy.hom j i).unop := by
  simp only [toCochainHomotopy, _root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom,
    _root_.Homotopy.compLeft_hom, _root_.Homotopy.compRight_hom, _root_.Homotopy.unop_hom,
    alternatingCofaceMapComplexIsoUnop_hom_f, alternatingCofaceMapComplexIsoUnop_inv_f,
    Pi.zero_apply, zero_add, add_zero]
  -- The identities are between terms that agree only up to unfolding `HomologicalComplex.unop`.
  exact (Category.id_comp _).trans (Category.comp_id _)

end CategoryTheory.SimplicialObject.Homotopy
