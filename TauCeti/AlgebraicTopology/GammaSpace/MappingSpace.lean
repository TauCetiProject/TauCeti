/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Truncated

/-!
# Simplicial mapping spaces into discrete Γ-spaces

For a diagram of simplicial sets, a family of maps into a discrete diagram
indexed by a connected simplicial set is constant in the parameter.
In particular the entire mapping simplicial set is discrete. Precomposition
by the Postnikov projection gives an isomorphism of these mapping spaces.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet

/-- A connected parameter does not change the components of a simplicial set. -/
theorem bijective_mapπ₀_fst (X K : SSet.{u}) [K.IsConnected] :
    Function.Bijective (mapπ₀ (fst X K)) := by
  let e : (X.π₀ × K.π₀) ≃ X.π₀ :=
    ⟨Prod.fst, fun x ↦ (x, Classical.arbitrary _),
      fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _), fun _ ↦ rfl⟩
  have he : mapπ₀ (fst X K) = (π₀ProdEquiv X K).trans e := by
    funext c
    obtain ⟨z, rfl⟩ := π₀.mk_surjective c
    rw [Equiv.trans_apply, π₀ProdEquiv_mk, mapπ₀_mk]
    rfl
  rw [he]
  exact Equiv.bijective _

end SSet

open SSet

namespace TauCeti.GammaSpace

/-- Forget the parameter of a family. -/
def projection (X : Diagram.{u}) (K : SSet.{u}) : X ⋙ tensorRight K ⟶ X where
  app b := fst (X.obj b) K
  naturality _ _ _ := whiskerRight_fst _ _

instance isIso_components_projection (X : Diagram.{u}) (K : SSet.{u}) [K.IsConnected] :
    IsIso (components.map (projection X K)) := by
  have (b : FinPointed.{0}) : IsIso ((components.map (projection X K)).app b) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_mapπ₀_fst (X.obj b) K)
  exact NatIso.isIso_of_isIso_app _

/-- Maps into a discrete diagram invert all component isomorphisms. -/
theorem bijective_precomp_discrete {X Y : Diagram.{u}} (f : X ⟶ Y)
    [IsIso (components.map f)] (A : FinPointed.{0} ⥤ Type u) :
    Function.Bijective (fun g : Y ⟶ discrete.obj A ↦ f ≫ g) := by
  let d := (componentsAdjunction.homEquiv Y A).symm.trans
    (((asIso (components.map f)).symm.homCongr (Iso.refl A)).trans
      (componentsAdjunction.homEquiv X A))
  suffices d.toFun = (fun g : Y ⟶ discrete.obj A ↦ f ≫ g) by
    rw [← this]
    exact d.bijective
  funext g
  change componentsAdjunction.homEquiv X A
    (components.map f ≫ (componentsAdjunction.homEquiv Y A).symm g ≫ 𝟙 _) = _
  rw [Category.comp_id, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]

/-- The parameterized mapping simplicial set, using the product with the standard
simplex in each arity. Reduction makes the maps preserve basepoints automatically. -/
def mapping (X Y : Diagram.{u}) : SSet.{u} :=
  (stdSimplex ⋙ (curriedTensor SSet.{u}).flip ⋙
    (Functor.whiskeringLeft _ _ _).obj X).op ⋙ yoneda.obj Y

/-- Constant families of maps of diagrams. -/
def constantFamily (X Y : Diagram.{u}) :
    (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y) ⟶ mapping X Y where
  app n := ↾fun f ↦ projection X (stdSimplex.obj n.unop) ≫ f
  naturality n m g := by
    ext f
    apply NatTrans.ext
    funext b
    change (projection X (stdSimplex.obj m.unop) ≫ f).app b =
      ((CategoryTheory.Functor.whiskerLeft X ((curriedTensor SSet).flip.map
        (SSet.stdSimplex.map g.unop))) ≫ projection X _ ≫ f).app b
    simp only [NatTrans.comp_app, projection, Functor.whiskerLeft_app, ← Category.assoc]
    exact congrArg (· ≫ f.app b) (whiskerLeft_fst (X.obj b) (SSet.stdSimplex.map g.unop)).symm

/-- The mapping space into a discrete diagram is discrete, as a simplicial set. -/
instance isIso_constantFamily_discrete (X : Diagram.{u}) (A : FinPointed.{0} ⥤ Type u) :
    IsIso (constantFamily X (discrete.obj A)) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((constantFamily X (discrete.obj A)).app n) := by
    have : (stdSimplex.{u}.obj n.unop).IsConnected := stdSimplex.isConnected _
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_precomp_discrete (projection X (stdSimplex.obj n.unop)) A)
  exact NatIso.isIso_of_isIso_app _


/-- Precomposition acts on the source diagram, leaving the parameter fixed. -/
def mappingPre {X Y : Diagram.{u}} (f : X ⟶ Y) (Z : Diagram.{u}) :
    mapping Y Z ⟶ mapping X Z where
  app n := ↾fun g ↦ Functor.whiskerRight f (tensorRight (stdSimplex.obj n.unop)) ≫ g
  naturality n m u := by
    ext g
    apply NatTrans.ext
    funext b
    change (f.app b ▷ SSet.stdSimplex.obj m.unop) ≫
        (Y.obj b ◁ SSet.stdSimplex.map u.unop) ≫ g.app b =
      (X.obj b ◁ SSet.stdSimplex.map u.unop) ≫
        (f.app b ▷ SSet.stdSimplex.obj n.unop) ≫ g.app b
    rw [← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Every component isomorphism induces an isomorphism of mapping spaces
into a discrete diagram. This applies in particular to level equivalences. -/
theorem isIso_mappingPre_discrete {X Y : Diagram.{u}} (f : X ⟶ Y)
    [IsIso (components.map f)] (A : FinPointed.{0} ⥤ Type u) :
    IsIso (mappingPre f (discrete.obj A)) := by
  let k : (Y ⟶ discrete.obj A) ⟶ (X ⟶ discrete.obj A) := ↾fun g ↦ f ≫ g
  have : IsIso k :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_precomp_discrete f A)
  have he : constantFamily Y (discrete.obj A) ≫ mappingPre f (discrete.obj A) =
      (Functor.const SimplexCategoryᵒᵖ).map k ≫ constantFamily X (discrete.obj A) := by
    ext n g
    apply NatTrans.ext
    funext b
    change f.app b ▷ SSet.stdSimplex.obj n.unop ≫ fst _ _ ≫ g.app b =
      fst _ _ ≫ f.app b ≫ g.app b
    rw [← Category.assoc, whiskerRight_fst, Category.assoc]
  rw [← isIso_comp_left_iff (constantFamily Y (discrete.obj A)), he]
  infer_instance

/-- The universal property on simplicial mapping spaces for the specified
representative of the zeroth Postnikov projection. -/
theorem isIso_mappingPre_unit (X : VerySpecial.{u}) (A : AddCommGrpCat.{u}) :
    IsIso (mappingPre (piZeroAdjunction.unit.app X).hom (emDiagram.obj A)) :=
  isIso_mappingPre_discrete _ (GammaSet.ofGroup.obj A)

/-- A zigzag of level equivalences in the source acts by simplicial
isomorphisms on mapping into a discrete Γ-space. -/
theorem isIso_mappingPre_of_levelEquivalences {X Y : VerySpecial.{u}} (f : X ⟶ Y)
    (hf : levelEquivalences f) (A : AddCommGrpCat.{u}) :
    IsIso (mappingPre f.hom (emDiagram.obj A)) :=
  have := isIso_components_map f.hom hf
  isIso_mappingPre_discrete _ (GammaSet.ofGroup.obj A)

/-- The mapping space into an Eilenberg–Mac Lane Γ-space is the discrete
simplicial set of homomorphisms out of the component group. -/
def mappingEMIso (X : VerySpecial.{u}) (A : AddCommGrpCat.{u}) :
    mapping X.space (emDiagram.obj A) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (piZero.obj X ⟶ A) :=
  (asIso (constantFamily X.space (discrete.obj (GammaSet.ofGroup.obj A)))).symm ≪≫
    (Functor.const _).mapIso
      (((InducedCategory.homEquiv (X := X) (Y := em.obj A)).symm.trans
        (toEMEquiv X A).symm).toIso)

end TauCeti.GammaSpace
end
end
