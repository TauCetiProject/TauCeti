/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import TauCeti.AlgebraicTopology.SimplicialSet.CosimplicialExtension
import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.Precomposition
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.Extension
import TauCeti.AlgebraicTopology.SimplicialSet.RestrictedDiagonal.InnerAnodyne
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration.InternalHom

/-!
# The restricted-diagonal theorem

For any bisimplicial set `X`, restriction from the diagonal to the restricted diagonal
is a categorical equivalence. We prove this by extending diagrams with values in an
arbitrary quasicategory `Q`. Over each simplex of the restricted diagonal, the extension
problem reduces to extending a diagram on the ordinary diagonal of a compactification
bisimplex to the nerve of the interval poset. The relative inner anodyne inclusions allow
these extensions to be chosen compatibly with all simplicial operators.

## References

* Y. Liu, W. Zheng, *Gluing restricted nerves of ∞-categories*, arXiv:1211.5294,
  Theorem 4.27.
-/

open CategoryTheory Opposite Simplicial SSet

universe u

namespace TauCeti

namespace compactificationBisimplex

/-- The ordinary diagonals of the compactification bisimplices. -/
@[expose]
public def diagonal : SimplexCategory ⥤ SSet.{u} where
  obj n := bisimplex.op ⋙ yoneda.obj (compactificationBisimplex.obj n)
  map f := Functor.whiskerLeft bisimplex.op (yoneda.map (compactificationBisimplex.map f))
  map_id n := by simp
  map_comp _ _ := by simp

/-- Restrict diagrams on the interval posets to the ordinary diagonals. -/
public def diagramRestriction (Q : SSet.{u}) :
    (compactificationBisimplex ⋙ restrictedDiagonalFunctor).op ⋙ yoneda.obj Q ⟶
      diagonal.op ⋙ yoneda.obj Q :=
  Functor.whiskerRight (NatTrans.op
    (F := diagonal) (G := compactificationBisimplex ⋙ restrictedDiagonalFunctor)
    { app n := restrictedDiagonalMap (compactificationBisimplex.obj n)
      naturality _ _ _ := (restrictedDiagonalMap_naturality _ _).symm }) (yoneda.obj Q)

public lemma diagramRestriction_app_apply (Q : SSet.{u}) {n : SimplexCategoryᵒᵖ}
    (φ : restrictedDiagonal (compactificationBisimplex.obj n.unop) ⟶ Q) :
    (diagramRestriction Q).app n φ =
      restrictedDiagonalMap (compactificationBisimplex.obj n.unop) ≫ φ :=
  (rfl)

/-- Restricting diagrams on the interval posets to the ordinary diagonals gives a trivial
fibration for every quasicategory of values. -/
public theorem rlp_monomorphisms_diagramRestriction (Q : SSet.{u}) [Q.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramRestriction Q) := by
  unfold diagramRestriction
  refine rlp_monomorphisms_whiskerRight_op_of_innerAnodyne _ ?_ ?_ ?_ ?_ Q
  · exact strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_restrictedDiagonalMap 0)
  · exact fun n ↦ (strongInnerAnodyneExtensions_restrictedDiagonalMap (n + 1)).mono
  · exact fun n ↦ strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
      (strongInnerAnodyneExtensions_relative_restrictedDiagonalMap n)
  · exact fun _ _ x ↦ exists_common_retraction x

private abbrev diagrams (Q : SSet.{u}) : SSet.{u} :=
  (compactificationBisimplex ⋙ restrictedDiagonalFunctor).op ⋙ yoneda.obj Q

/-- Read off the diagonal chain of a diagram on the interval poset. -/
private def evaluate (Q : SSet.{u}) : diagrams Q ⟶ Q where
  app m := TypeCat.ofHom fun φ ↦ φ.app m (𝟙 _)
  naturality m n θ := by
    ext φ
    change (restrictedDiagonal (compactificationBisimplex.obj m.unop) ⟶ Q) at φ
    change φ.app n (𝟙 _ ≫ compactificationBisimplex.map θ.unop) =
      Q.map θ (φ.app m (𝟙 _))
    erw [← φ.naturality_apply θ, restrictedDiagonal_map_apply]
    rfl

variable {X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u} {Q T : SSet.{u}}

private def onDiagonal (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) :
    restrictedDiagonal X ⟶ diagonal.op ⋙ yoneda.obj Q where
  app _ := TypeCat.ofHom fun τ ↦ Functor.whiskerLeft bisimplex.op (yoneda.map τ) ≫ v
  naturality m n θ := by
    ext τ : 3
    rfl

private def onRestricted (g : restrictedDiagonal X ⟶ Q) :
    restrictedDiagonal X ⟶ diagrams Q where
  app _ := TypeCat.ofHom fun τ ↦ restrictedDiagonalFunctor.map τ ≫ g
  naturality m n θ := by
    ext τ : 3
    rfl

private def onAmbient (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) :
    bisimplex.op ⋙ yoneda.obj X ⟶ diagrams Q where
  app _ := TypeCat.ofHom fun σ ↦ diagonalExtension σ ≫ v
  naturality m n θ := by
    ext σ : 3
    exact (diagonalExtension_naturality_assoc θ.unop σ v).symm

private lemma onRestricted_evaluate (g : restrictedDiagonal X ⟶ Q) :
    onRestricted g ≫ evaluate Q = g := by
  ext m τ
  change g.app m (𝟙 _ ≫ τ) = g.app m τ
  rfl

private lemma onAmbient_evaluate (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) :
    onAmbient v ≫ evaluate Q = v := by
  ext m σ
  change v.app m ((diagonalExtension σ).app m (𝟙 _)) = v.app m σ
  rw [diagonalExtension_app_id]

private lemma onAmbient_restrict (v : bisimplex.op ⋙ yoneda.obj X ⟶ Q) :
    onAmbient v ≫ diagramRestriction Q = restrictedDiagonalMap X ≫ onDiagonal v := by
  ext n σ : 4
  change restrictedDiagonalMap _ ≫ diagonalExtension σ ≫ v =
    Functor.whiskerLeft bisimplex.op (yoneda.map ((restrictedDiagonalMap X).app n σ)) ≫ v
  rw [restrictedDiagonalMap_app_apply, restrictedDiagonalMap_diagonalExtension_assoc]

private lemma onRestricted_restrict (g : restrictedDiagonal X ⟶ Q) :
    onRestricted g ≫ diagramRestriction Q = onDiagonal (restrictedDiagonalMap X ≫ g) := by
  ext n τ : 4
  exact restrictedDiagonalMap_naturality_assoc _ τ g

private def postcompose (t : Q ⟶ T) : diagrams Q ⟶ diagrams T :=
  Functor.whiskerLeft _ (yoneda.map t)

private lemma postcompose_evaluate (t : Q ⟶ T) :
    postcompose t ≫ evaluate T = evaluate Q ≫ t :=
  rfl

private lemma postcompose_restrict (t : Q ⟶ T) :
    postcompose t ≫ diagramRestriction T =
      diagramRestriction Q ≫ Functor.whiskerLeft diagonal.op (yoneda.map t) :=
  rfl

/-- Any two coherent extensions of the same family yield isomorphic diagrams on evaluation. -/
private lemma compare_evaluations [Q.Quasicategory] {A : SSet.{u}} (a b : A ⟶ diagrams Q)
    (h : a ≫ diagramRestriction Q = b ≫ diagramRestriction Q) :
    Nonempty (HomotopyCategory.mk ((ihomObj₀Equiv A Q).symm (a ≫ evaluate Q)) ≅
      HomotopyCategory.mk ((ihomObj₀Equiv A Q).symm (b ≫ evaluate Q))) := by
  have e := HomotopyCategory.nonempty_iso_mk_ihom_of_rlp_monomorphisms
    (rlp_monomorphisms_diagramRestriction Q) h
  have e' := e.map (mapHomotopyCategory ((ihom A).map (evaluate Q))).mapIso
  have ev (c : A ⟶ diagrams Q) :
      ((ihom A).map (evaluate Q)).app _ ((ihomObj₀Equiv A _).symm c) =
      (ihomObj₀Equiv A Q).symm (c ≫ evaluate Q) := by
    apply (ihomObj₀Equiv A Q).injective
    simp
  rwa [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, ev, ev] at e'

end compactificationBisimplex

open compactificationBisimplex

/-- **Liu–Zheng, Theorem 4.27.** For every bisimplicial set `X` and every quasicategory `Q`,
restriction along the map from the ordinary to the restricted diagonal induces an equivalence
of homotopy categories of diagrams with values in `Q`. -/
public theorem restrictedDiagonalMap_isEquivalence_hoFunctor
    (X : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) (Q : SSet.{u}) [Q.Quasicategory] :
    (SSet.hoFunctor.map
      ((MonoidalClosed.pre (restrictedDiagonalMap X)).app Q)).toFunctor.IsEquivalence := by
  refine isEquivalence_hoFunctor_map_pre_of_exists_extension _ ?_ Q
  intro T _ v
  have := isSplitEpi_of_rlp_monomorphisms (rlp_monomorphisms_diagramRestriction T)
  let l := onDiagonal v ≫ section_ (diagramRestriction T)
  have hl : l ≫ diagramRestriction T = onDiagonal v := by simp [l]
  refine ⟨l ≫ evaluate T, ?_, ?_⟩
  · have e := compare_evaluations (restrictedDiagonalMap X ≫ l) (onAmbient v)
      (by rw [Category.assoc, hl, onAmbient_restrict])
    rwa [Category.assoc, onAmbient_evaluate] at e
  · intro U _ t g hg
    have e := compare_evaluations (l ≫ postcompose t) (onRestricted g) (by
      rw [Category.assoc, postcompose_restrict, ← Category.assoc, hl,
        onRestricted_restrict, ← hg]
      rfl)
    rw [Category.assoc, postcompose_evaluate, onRestricted_evaluate] at e
    rwa [Category.assoc]

end TauCeti
