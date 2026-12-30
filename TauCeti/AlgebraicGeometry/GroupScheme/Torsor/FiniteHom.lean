/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.ContractedProduct
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.RelativeSpec.FiniteSections

/-!
# Finite sets of isomorphisms of torsors

An isomorphism of torsors under an affine group scheme is a section of their
contracted product. When the group scheme is of finite type and the base scheme
is proper over a finite ring, the contracted product has finitely many sections.
This gives finiteness for the stabilizers of rational objects of bundle stacks.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {X : Scheme.{u}} {G : Grp (Over X)} [IsAffineHom G.X.hom]

/-- The contracted product representing isomorphisms between two torsors under an
affine group scheme of finite type is itself of finite type. -/
theorem locallyOfFiniteType_contractedProductScheme [LocallyOfFiniteType G.X.hom]
    (P Q : ((Scheme.fppfTopology.over X).torsorProperty G).FullSubcategory)
    [(Scheme.fppfTopology.over X).WEqualsLocallyBijective (Type (u + 1))] :
    LocallyOfFiniteType (P.property.toTorsor.{u + 1}.contractedProductScheme Q.obj.X).hom := by
  have : IsZariskiLocalAtTarget @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _ (Q := @RingHom.FiniteType)
  have := MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
    @LocallyOfFiniteType.{u}
  have := IsFpqcCover.descendsAlong @LocallyOfFiniteType.{u}
  have hQ : LocallyOfFiniteType Q.obj.X.hom :=
    MorphismProperty.of_isTorsor_of_le_fpqcTopology @LocallyOfFiniteType
      Scheme.fppfTopology_le_fpqcTopology inferInstance Q.property
  exact contractedProductScheme_of_isTorsor P.property Q.obj.X @LocallyOfFiniteType hQ

/-- Torsors under an affine group scheme of finite type over a scheme proper over a
finite ring have finitely many equivariant isomorphisms. -/
theorem finite_hom_of_isProper (R : Type u) [CommRing R] [Finite R]
    [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] [LocallyOfFiniteType G.X.hom]
    (P Q : ((Scheme.fppfTopology.over X).torsorProperty G).FullSubcategory) : Finite (P ⟶ Q) := by
  let J := Scheme.fppfTopology.over X
  have : J.WEqualsLocallyBijective (Type (u + 1)) :=
    GrothendieckTopology.wEqualsLocallyBijective_type_max.{0, u, u + 1} _
  let F := P.property.toTorsor.{u + 1}
  let Y := J.uliftYonedaMulActionSheaf.{u + 1} G Q.obj.X
  let Z := F.contractedProductScheme Q.obj.X
  have : LocallyOfFiniteType Z.hom := locallyOfFiniteType_contractedProductScheme P Q
  have : Finite {s : X ⟶ Z.left // s ≫ Z.hom = 𝟙 X} := Z.hom.finite_sections_of_isProper R
  let e := (F.contractedProductSchemeRepresentableBy Q.obj.X).homEquiv (X := 𝟙_ (Over X))
  let hι : IsInitial (op (𝟙_ (Over X))) := initialOpOfTerminal isTerminalTensorUnit
  let sectionEquiv :=
    Types.isLimitEquivSections (limitOfDiagramInitial hι (F.contractedProduct Y).obj)
  let E := e.trans (sectionEquiv.trans
    ((F.contractedProductSectionsEquiv Y).trans P.property.toTorsorMulActionSheafHomEquiv))
  let toSection (a : P ⟶ Q) : {s : X ⟶ Z.left // s ≫ Z.hom = 𝟙 X} :=
    let s := E.symm ⟨a.hom.hom, inferInstance⟩
    ⟨s.left, Over.w s⟩
  refine Finite.of_injective toSection fun a b hab ↦ ?_
  have h := E.symm.injective (Over.OverMorphism.ext (congrArg Subtype.val hab))
  exact ObjectProperty.hom_ext _ (Mod.Hom.ext (congrArg Subtype.val h))

end TauCeti.GroupScheme
