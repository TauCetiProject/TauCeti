/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Classifying.Torsor

/-!
# Equivariant maps at the point of a classifying stack

Let `G` be a sheaf of groups and `X` a sheaf of sets with a left `G`-action on a site.
For any object `U`, `MulActionSheaf.trivialTorsorHomEquiv` identifies equivariant maps from
the trivial torsor over `U` to `X.over U` with sections of `X` over `U`.

If the site has pullbacks and the sheaves lie in the universe of the torsor comparison,
`TauCeti.Stack.classifying.trivialSectionEquiv` identifies equivariant maps from the torsor of
the point of `BG` over `U` to `X.over U` with sections of `X` over `U`. The identification is
natural in `X`. Precomposition by the automorphism of the point corresponding to `g` acts by
`g⁻¹` on sections (`trivialSectionEquiv_map_comp`).

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, Theorem V.1.1
  (the calculation at the point, here for equivariant maps of sheaves of sets).
* Stacks Project, [Section 95.15](https://stacks.math.columbia.edu/tag/04UV).
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite
open CategoryTheory.Sheaf CategoryTheory.Sheaf.MulActionSheaf
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Sheaf.MulActionSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} (X : MulActionSheaf G) (U : C)

local notation "A" => Torsor.toMulActionSheaf (G.over U)

/-- Evaluation at the unit identifies equivariant maps from the trivial torsor over
`U` to `X.over U` with sections of `X` over `U`. The inverse takes the orbit map. -/
def trivialTorsorHomEquiv :
    ((A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) ≃
      X.sheaf.obj.obj (op U) where
  toFun f := f.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))
  invFun x := (TorsorWithMap.trivial X x).hom
  left_inv f := by
    let B : TorsorWithMap X U := CostructuredArrow.mk (Y := Torsor.trivial (G.over U)) f
    let x : X.sheaf.obj.obj (op U) :=
      B.hom.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U))
    let i : TorsorWithMap.trivial X x ⟶ B :=
      (TorsorWithMap.trivialHomEquiv x B).symm ⟨(1 : G.obj.obj (op U)), rfl⟩
    have hi : i.left = 𝟙 (Torsor.trivial (G.over U)) := by
      apply ((Torsor.trivial (G.over U)).trivialHomEquivOfIsTerminal Over.mkIdTerminal).injective
      refine (Torsor.trivialHomEquivOfIsTerminal_apply (Torsor.trivial (G.over U))
        Over.mkIdTerminal i.left).trans (Eq.trans ?_
          (Torsor.trivialHomEquivOfIsTerminal_apply (Torsor.trivial (G.over U))
            Over.mkIdTerminal (𝟙 _)).symm)
      refine (TorsorWithMap.trivialHomEquiv_apply_coe x B i).symm.trans ?_
      exact congrArg Subtype.val ((TorsorWithMap.trivialHomEquiv x B).apply_symm_apply
        ⟨(1 : G.obj.obj (op U)), rfl⟩)
    have h := CostructuredArrow.w i
    -- The endpoints of i.left reduce to the trivial torsor through CostructuredArrow.mk.
    erw [hi, CategoryTheory.Functor.map_id, Category.id_comp] at h
    exact h.symm
  right_inv x := by
    exact (TorsorWithMap.trivial_hom_hom_hom_app x (op (Over.mk (𝟙 U))) 1).trans
      ((one_smul (G.obj.obj (op U)) (X.sheaf.obj.map (𝟙 (op U)) x)).trans
        (Functor.map_id_apply X.sheaf.obj _ x))

/-- Evaluation uses the unit of the trivial torsor over the identity of `U`. -/
-- Keep the equivalence intact for naturality and cancellation.
lemma trivialTorsorHomEquiv_apply
    (f : (A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) :
    trivialTorsorHomEquiv X U f =
      f.hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)) :=
  (rfl)

/-- A section gives its orbit map on the trivial torsor. -/
-- Keep the inverse intact so simp can cancel the equivalence.
lemma trivialTorsorHomEquiv_symm_apply (x : X.sheaf.obj.obj (op U)) :
    (trivialTorsorHomEquiv X U).symm x = (TorsorWithMap.trivial X x).hom :=
  (rfl)

variable {X U}

/-- Evaluation on the trivial torsor commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma trivialTorsorHomEquiv_naturality {Y : MulActionSheaf G} (k : X ⟶ Y)
    (f : (A).obj (Torsor.trivial (G.over U)) ⟶ X.over U) :
    trivialTorsorHomEquiv Y U (f ≫ (overFunctor U).map k) =
      k.hom.hom.app (op U) (trivialTorsorHomEquiv X U f) := by
  rw [trivialTorsorHomEquiv_apply, trivialTorsorHomEquiv_apply]
  -- Restriction along the forgetful functor evaluates k at the domain of the identity.
  exact (rfl)

end CategoryTheory.Sheaf.MulActionSheaf

namespace TauCeti.Stack.classifying

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} [HasPullbacks C]
  {G : Sheaf J GrpCat.{max u v w}} (X : MulActionSheaf G) (U : C)

local notation "A" => Torsor.toMulActionSheaf (G.over U)
local notation "e" => toTorsorObjTrivialIso J G U

/-- Equivariant maps from the torsor of the point of `BG` to `X` over `U` are sections of `X`
over `U`. The inverse sends a section to its orbit map through the torsor comparison. -/
def trivialSectionEquiv :
    ((A).obj (((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U)) ⟶ X.over U) ≃
      X.sheaf.obj.obj (op U) :=
  ((A).mapIso e).homFromEquiv.trans (X.trivialTorsorHomEquiv U)

/-- Evaluation uses the unit of the trivial torsor over the identity of `U`. -/
-- Keep the equivalence intact for the naturality and action rules.
lemma trivialSectionEquiv_apply
    (f : (A).obj (((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U)) ⟶ X.over U) :
    trivialSectionEquiv X U f =
      ((A).map (e).inv ≫ f).hom.hom.app (op (Over.mk (𝟙 U))) (1 : G.obj.obj (op U)) :=
  (rfl)

/-- A section gives its orbit map after the comparison with the trivial torsor. -/
-- Keep the inverse intact so simp can cancel the equivalence.
lemma trivialSectionEquiv_symm_apply (x : X.sheaf.obj.obj (op U)) :
    (trivialSectionEquiv X U).symm x = (A).map (e).hom ≫ (TorsorWithMap.trivial X x).hom :=
  (rfl)

variable {X U}

/-- Evaluation at the point commutes with postcomposition by an equivariant morphism. -/
@[simp]
lemma trivialSectionEquiv_naturality {Y : MulActionSheaf G} (k : X ⟶ Y)
    (f : (A).obj (((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U)) ⟶ X.over U) :
    trivialSectionEquiv Y U (f ≫ (overFunctor U).map k) =
      k.hom.hom.app (op U) (trivialSectionEquiv X U f) := by
  simp only [trivialSectionEquiv, Equiv.trans_apply, Iso.homFromEquiv_apply]
  exact (congrArg (Y.trivialTorsorHomEquiv U)
    (Category.assoc ((A).mapIso e).inv f ((overFunctor U).map k)).symm).trans
      (trivialTorsorHomEquiv_naturality k (((A).mapIso e).inv ≫ f))

/-- Pullback along an endomorphism of the point acts by the inverse of its group section. -/
@[simp]
lemma trivialSectionEquiv_map_comp (φ : End (trivial J G U))
    (f : (A).obj (((toTorsor J G).app (.mk (op U))).toFunctor.obj (trivial J G U)) ⟶ X.over U) :
    trivialSectionEquiv X U
      ((A).map (((toTorsor J G).app (.mk (op U))).toFunctor.map
        φ.asHom) ≫ f) =
      (endTrivialEquiv J G U φ)⁻¹ • trivialSectionEquiv X U f := by
  obtain ⟨g, rfl⟩ := (endTrivialEquiv J G U).symm.surjective φ
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := (trivialSectionEquiv X U).symm.surjective f
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  rw [trivialSectionEquiv_symm_apply, trivialSectionEquiv_symm_apply]
  have h := toTorsor_map_endTrivialEquiv_symm_comp_toTorsorObjTrivialIso_hom J G U g
  have k := CostructuredArrow.w (TorsorWithMap.trivialHom (X := X) g (smul_inv_smul g x))
  -- The orbit maps have source the underlying object of the trivial torsor.
  erw [TorsorWithMap.trivialHom_left] at k
  -- The fibres of the torsor pseudofunctor reduce to the categories of torsors.
  erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, h,
    CategoryTheory.Functor.map_comp, Category.assoc]
  exact congrArg ((A).map (e).hom ≫ ·) k

end TauCeti.Stack.classifying
