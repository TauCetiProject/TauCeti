/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Left.Bicategory
public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Representation
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Strict
public import TauCeti.CategoryTheory.Bicategory.Adj.Strict

/-!
# Strictness of represented adjoint squares

When the ambient bicategory is strict, both the horizontal and vertical generator
bicategories of left-adjoint and right-adjoint squares are strict as well. This includes
their derived unitors and associators, not only associativity and units of the chosen
composition of generators. Together these instances supply the strictness
hypotheses required to extract ordinary double categories from represented adjoint squares.

The left-adjoint result uses the strictly inverse evaluation and inclusion
2-functors. The represented double isomorphism of mates transfers it to the
right-adjoint result, so no separate coherence calculation is needed there.
Vertically the chosen composites are full specified adjunctions, whose units and
counits satisfy the strict category laws. The left-adjoint projection is faithful
on globular cells, so it also detects equality of the derived coherence maps.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category
  Seminar, Lecture Notes in Mathematics **420** (1974), Proposition 2.2.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Example 3.10.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory StrictDoubleCategory Quiver
open scoped Bicategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

namespace leftAdjointDoubleCategory

/-- The horizontal generator bicategory of left-adjoint squares is strict whenever
the ambient bicategory is strict, including the derived coherence isomorphisms. -/
instance horizontalRepresentation_strict :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory :=
  (generatorEvaluation B).strict_of_comp_eq_id (generatorInclusion B)
    (generatorEvaluation_comp_generatorInclusion B)

/-- The horizontal part of the bundled left-adjoint representation is strict. -/
instance representation_horizontal_strict :
    Bicategory.Strict (representation B).horizontal.GeneratorBicategory := by
  rw [representation_horizontal]
  infer_instance

private abbrev verticalGeneratorLeftEvaluation :
    (verticalRepresentation B).GeneratorBicategory ⥤ᵖ Co B :=
  ((verticalRepresentation B).singletonPseudofunctor.comp
    (verticalLeftPathEvaluation B).toPseudofunctor).comp (Paths.evaluation B).co

omit [Bicategory.Strict B] in
private theorem verticalGeneratorLeftEvaluation_mapId
    (a : (verticalRepresentation B).GeneratorBicategory) :
    (verticalGeneratorLeftEvaluation B).mapId a = Iso.refl _ := by
  dsimp only [verticalGeneratorLeftEvaluation]
  rw [Pseudofunctor.comp_mapId, Pseudofunctor.comp_mapId,
    StrictlyUnitaryPseudofunctor.mapId_eq_eqToIso]
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  -- Expose the local functor maps before simplifying: composite pseudofunctors
  -- carry endpoint instances that ordinary rewriting does not unfold.
  dsimp +instances only [Iso.trans, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
    Functor.mapIso, eqToIso, Pseudofunctor.comp, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp, Prefunctor.comp_obj, Prefunctor.comp_map]
  simp only [BicategoryInductionData.inclusion_mapId,
    HorizontalRepresentation.inductionData_mapUnit,
    Iso.symm_hom, Pseudofunctor.co_map₂, Paths.evaluation_map₂]
  -- Singleton inclusion and evaluation wrap the endpoints; unfold them to expose
  -- the reflexive transports on the identity left adjoint.
  change 𝟙 (𝟙 a.obj) ≫ 𝟙 (𝟙 a.obj) ≫ ((verticalLeftPathEvaluation B).map₂
    (a := ⟨a.obj⟩) (b := ⟨a.obj⟩)
    ((verticalRepresentation B).unitIso a.obj).inv).unop = 𝟙 (𝟙 a.obj)
  erw [Category.id_comp, Category.id_comp]
  have h := congrArg (fun α ↦ α.unop.τl) (verticalRepresentation_unitIso_inv B a.obj)
  -- The globular endpoints are evaluation wrappers; use default-transparency rewriting.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply,
    verticalCellEquiv_projection] at h
  -- All four adjoint endpoints are identities, so the two transports are reflexive.
  change 𝟙 (𝟙 a.obj) ≫ _ ≫ 𝟙 (𝟙 a.obj) = 𝟙 (𝟙 a.obj) at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h

omit [Bicategory.Strict B] in
private theorem verticalGeneratorLeftEvaluation_mapComp
    {a b c : (verticalRepresentation B).GeneratorBicategory} (f : a ⟶ b) (g : b ⟶ c) :
    (verticalGeneratorLeftEvaluation B).mapComp f g = Iso.refl _ := by
  dsimp only [verticalGeneratorLeftEvaluation]
  rw [Pseudofunctor.comp_mapComp, Pseudofunctor.comp_mapComp,
    StrictPseudofunctor.mapComp_eq_eqToIso]
  apply Iso.ext
  apply Quiver.Hom.unop_inj
  -- Expose the local functor maps before simplifying: composite pseudofunctors
  -- carry endpoint instances that ordinary rewriting does not unfold.
  dsimp +instances only [Iso.trans, PrelaxFunctor.map₂Iso, PrelaxFunctor.mapFunctor,
    Functor.mapIso, eqToIso, Pseudofunctor.comp, PrelaxFunctor.comp,
    PrelaxFunctorStruct.comp, Prefunctor.comp_obj, Prefunctor.comp_map]
  simp only [BicategoryInductionData.inclusion_mapComp,
    HorizontalRepresentation.inductionData_mapMul,
    Iso.symm_hom, Pseudofunctor.co_map₂, Paths.evaluation_map₂]
  -- Singleton inclusion and evaluation wrap the endpoints; unfold them to expose
  -- the binary left-adjoint composite and its reflexive transport.
  change (Path.evalComp f.l.toPath g.l.toPath).inv ≫ 𝟙 (f.l ≫ g.l) ≫
    ((verticalLeftPathEvaluation B).map₂ (a := ⟨a.obj⟩) (b := ⟨c.obj⟩)
      ((verticalRepresentation B).mulIso f g).inv).unop = 𝟙 _
  have h := congrArg (fun α ↦ α.unop.τl) (verticalRepresentation_mulIso_inv B f g)
  simp only [Path.evalComp_toPath]
  -- Both evaluations of a binary left-adjoint path reduce to f.l ≫ g.l.
  -- The globular endpoints are evaluation wrappers; use default-transparency rewriting.
  erw [verticalEvaluation_map_τl, VerticalGlobular.homEquiv_apply,
    verticalCellEquiv_projection] at h
  -- The binary evaluations have the same composite as both transport endpoints.
  change 𝟙 (f.l ≫ g.l) ≫ _ ≫ 𝟙 (f.l ≫ g.l) = 𝟙 (f.l ≫ g.l) at h
  erw [Path.evalCons_cons, Iso.refl_inv, Category.id_comp, Category.id_comp]
  erw [Category.id_comp, Category.comp_id] at h
  exact h

private def verticalGeneratorLeftProjection : StrictPseudofunctor
    (verticalRepresentation B).GeneratorBicategory (Co B) where
  __ := verticalGeneratorLeftEvaluation B
  map_id _ := rfl
  map_comp _ _ := rfl
  mapId_eq_eqToIso a := by exact verticalGeneratorLeftEvaluation_mapId B a
  mapComp_eq_eqToIso f g := by exact verticalGeneratorLeftEvaluation_mapComp B f g

private instance verticalGeneratorLeftProjection_faithful
    (a b : (verticalRepresentation B).GeneratorBicategory) :
    ((verticalGeneratorLeftProjection B).mapFunctor a b).Faithful where
  map_injective {f g} α β h := by
    apply InducedCategory.hom_ext
    apply HorizontalGlobular.hom_ext
    apply (verticalCellEquiv _ _).injective
    -- On singletons the equality transports in left-component evaluation are reflexive.
    have h' := congrArg Quiver.Hom.unop h
    dsimp only [verticalGeneratorLeftProjection, verticalGeneratorLeftEvaluation,
      PrelaxFunctor.mapFunctor, Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
      Pseudofunctor.co_map₂,
      Paths.evaluation_map₂, Quiver.Hom.unop_op] at h'
    -- The transpose and singleton wrappers require default-transparency rewriting.
    erw [verticalCellEquiv_projection, verticalCellEquiv_projection]
    exact congrArg (fun σ ↦ eqToHom _ ≫ σ ≫ eqToHom _) h'

/-- The vertical generator bicategory of left-adjoint squares is strict when the
ambient bicategory is strict: composition of full specified adjunctions is strictly
unital and associative, and the derived unitors and associators are equality isomorphisms. -/
instance verticalRepresentation_strict :
    Bicategory.Strict (verticalRepresentation B).GeneratorBicategory :=
  (verticalGeneratorLeftProjection B).strict_of_faithful
    (fun {a b} f ↦ CategoryTheory.Bicategory.Adj.id_comp (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) f)
    (fun {a b} f ↦ CategoryTheory.Bicategory.Adj.comp_id (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) f)
    (fun {a b c d} f g h ↦ CategoryTheory.Bicategory.Adj.assoc
      (a := ⟨a.obj⟩) (b := ⟨b.obj⟩) (c := ⟨c.obj⟩) (d := ⟨d.obj⟩) f g h)

/-- The vertical part of the bundled left-adjoint representation is strict. -/
instance representation_vertical_strict :
    Bicategory.Strict (representation B).vertical.GeneratorBicategory := by
  rw [representation_vertical]
  infer_instance

end leftAdjointDoubleCategory

namespace rightAdjointDoubleCategory

/-- The vertical part of the bundled right-adjoint representation is strict, including
composition of full specified adjunctions and the derived coherence isomorphisms. -/
instance representation_vertical_strict :
    Bicategory.Strict (representation B).vertical.GeneratorBicategory :=
  (representedMatesDoubleIso B).vertical_strict_iff.mp inferInstance

/-- The standalone vertical representation of right-adjoint squares is strict. -/
instance verticalRepresentation_strict :
    Bicategory.Strict (verticalRepresentation B).GeneratorBicategory := by
  rw [← representation_vertical]
  infer_instance

/-- The represented mates isomorphism transfers horizontal strictness to the
bundled right-adjoint representation, including all its derived coherence. -/
instance representation_horizontal_strict :
    Bicategory.Strict (representation B).horizontal.GeneratorBicategory :=
  (representedMatesDoubleIso B).horizontal_strict_iff.mp inferInstance

/-- The horizontal generator bicategory of right-adjoint squares is strict whenever
the ambient bicategory is strict. -/
instance horizontalRepresentation_strict :
    Bicategory.Strict (horizontalRepresentation B).GeneratorBicategory := by
  rw [← representation_horizontal]
  infer_instance

end rightAdjointDoubleCategory

end TauCeti.Bicategory
