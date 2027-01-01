/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GammaSpace.Recognition
public import TauCeti.AlgebraicTopology.GammaSpace.Components
public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero

/-!
# Components and Eilenberg–Mac Lane Γ-spaces

Discrete diagrams on finite pointed sets associated to abelian groups.
On simplicial diagrams, taking connected components is invariant under
objectwise weak equivalences.

## References

* S. Schwede, *Stable homotopical algebra and Γ-spaces*, §1.
-/

@[expose] public section
noncomputable section

open CategoryTheory HomotopicalAlgebra SSet SSet.modelCategoryQuillen

universe u

namespace TauCeti.GammaSet

/-- Abelian groups as discrete Γ-sets. -/
def ofGroup : AddCommGrpCat.{u} ⥤ FinPointed.{0} ⥤ Type u where
  obj A := diagram A
  map f := diagramMap f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A natural transformation of the Γ-sets of two groups is given by
a unique group homomorphism. -/
def fullyFaithfulOfGroup : ofGroup.{u}.FullyFaithful where
  preimage {A B} f := AddCommGrpCat.ofHom (homEquiv A B f)
  map_preimage {A B} f := (homEquiv A B).symm_apply_apply f
  preimage_map _ := rfl

instance : ofGroup.{u}.Full := fullyFaithfulOfGroup.full
instance : ofGroup.{u}.Faithful := fullyFaithfulOfGroup.faithful

end TauCeti.GammaSet

namespace TauCeti.GammaSpace

/-- Simplicial diagrams indexed by the skeleton of finite pointed sets. -/
abbrev Diagram := FinPointed.{0} ⥤ SSet.{u}

/-- Apply the connected components functor objectwise. -/
abbrev components : Diagram.{u} ⥤ FinPointed.{0} ⥤ Type u :=
  (Functor.whiskeringRight _ _ _).obj π₀Functor

/-- Regard a diagram of sets as a diagram of discrete simplicial sets. -/
abbrev discrete : (FinPointed.{0} ⥤ Type u) ⥤ Diagram.{u} :=
  (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- The components adjunction on diagrams. -/
def componentsAdjunction : components.{u} ⊣ discrete :=
  π₀Adjunction.whiskerRight _

/-- A level equivalence gives an isomorphism of component diagrams. -/
theorem isIso_components_map {X Y : Diagram.{u}} (f : X ⟶ Y)
    (hf : ∀ b, WeakEquivalence (f.app b)) : IsIso (components.map f) := by
  have (b : FinPointed.{0}) : IsIso ((components.map f).app b) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_mapπ₀_of_weakEquivalence (f.app b))
  exact NatIso.isIso_of_isIso_app _

/-- The diagram underlying the Eilenberg–Mac Lane Γ-space on an abelian group. -/
abbrev emDiagram : AddCommGrpCat.{u} ⥤ Diagram.{u} :=
  GammaSet.ofGroup ⋙ discrete

/-- The components of the Eilenberg–Mac Lane diagram recover the group diagram. -/
def emComponentsIso (A : AddCommGrpCat.{u}) :
    components.obj (emDiagram.obj A) ≅ GammaSet.ofGroup.obj A :=
  Functor.isoWhiskerLeft (GammaSet.ofGroup.obj A) constπ₀Iso

end TauCeti.GammaSpace
end
end
