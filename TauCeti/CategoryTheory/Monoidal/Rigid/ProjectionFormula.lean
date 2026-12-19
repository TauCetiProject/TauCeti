/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Projection formula for a monoidal left adjoint

For a strong monoidal functor `F` with right adjoint `G` and an exact pairing of
`X` with `Y`, the projection formula identifies `X ⊗ G(T)` with `G(F(X) ⊗ T)`,
naturally in `T`. Its forward component is the adjoint transpose of the inverse
tensor comparison followed by the counit. The tensor-unit specialization gives
`X ⊗ G(𝟙) ≅ G(F(X))`.

The shared construction transports the exact pairing with `F.mapExactPairing`.
It applies to the centre forgetful functor and to pullback of finite locally free
sheaves, without imposing rigidity on the whole source or target category.

The counit argument is adapted from the existing finite locally free projection
formula in `TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula`, which cites
[QPainleve](https://github.com/q-painleve-lean/QPainleve) at commit
`fbf24d0498f093cb364f38006b99a5182db89c71`, AlgebraicGeometry/VectorBundle/ProjectionFormula.lean
under Apache-2.0.
-/

public section
noncomputable section
open CategoryTheory MonoidalCategory
open Functor.Monoidal Functor.OplaxMonoidal
universe v₁ v₂ u₁ u₂
namespace CategoryTheory.Adjunction
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Monoidal] (adj : F ⊣ G)
  (X Y : C) [ExactPairing X Y]

/-- Transport the tensor adjunction along the monoidal left adjoint. -/
private def projectionAdjunction :
    tensorLeft Y ⋙ F ⊣ tensorLeft (F.obj X) ⋙ G :=
  letI := F.mapExactPairing X Y
  (adj.comp (tensorLeftAdjunction (F.obj X) (F.obj Y))).ofNatIsoLeft
    (commTensorLeft F Y)

/-- The counit transpose identifies the two projection adjunctions. -/
private theorem projectionAdjunction_homEquiv_symm (T : D) :
    ((projectionAdjunction adj X Y).homEquiv _ _).symm
      (adj.homEquiv _ _ (δ F X (G.obj T) ≫ F.obj X ◁ adj.counit.app T)) =
        ((tensorLeftAdjunction X Y).comp adj).counit.app T := by
  let := F.mapExactPairing X Y
  let t := tensorLeftAdjunction (F.obj X) (F.obj Y)
  rw [projectionAdjunction, Adjunction.homEquiv_ofNatIsoLeft_symm_apply,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Adjunction.comp_counit_app]
  -- The component of commTensorLeft is the inverse tensor comparison.
  change δ F Y (X ⊗ G.obj T) ≫
      (t.homEquiv (F.obj (X ⊗ G.obj T)) T).symm
        ((adj.homEquiv (X ⊗ G.obj T) (F.obj X ⊗ T)).symm
          (adj.homEquiv _ _ (δ F X (G.obj T) ≫ F.obj X ◁ adj.counit.app T))) =
    F.map ((tensorLeftAdjunction X Y).counit.app (G.obj T)) ≫ adj.counit.app T
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  -- The tensor adjunction's composite functor maps by the two whiskerings.
  change δ F Y (X ⊗ G.obj T) ≫
      (F.obj Y ◁ (δ F X (G.obj T) ≫ F.obj X ◁ adj.counit.app T)) ≫ t.counit.app T =
    F.map ((tensorLeftAdjunction X Y).counit.app (G.obj T)) ≫ adj.counit.app T
  have h := t.counit.naturality (adj.counit.app T)
  change F.obj Y ◁ (F.obj X ◁ adj.counit.app T) ≫ t.counit.app T =
    t.counit.app (F.obj (G.obj T)) ≫ adj.counit.app T at h
  rw [whiskerLeft_comp, Category.assoc, h]
  exact ((reassoc_of% F.map_tensorLeftAdjunction_counit_app X Y (G.obj T)) _).symm

/-- The projection isomorphism `X ⊗ G(T) ≅ G(F(X) ⊗ T)`, natural in `T`. -/
def projectionIso : G ⋙ tensorLeft X ≅ tensorLeft (F.obj X) ⋙ G :=
  ((tensorLeftAdjunction X Y).comp adj).rightAdjointUniq (projectionAdjunction adj X Y)

/-- The forward component is the adjoint transpose of the tensor comparison and counit. -/
theorem projectionIso_hom_app_eq_homEquiv (T : D) :
    (projectionIso adj X Y).hom.app T =
      adj.homEquiv _ _ (δ F X (G.obj T) ≫ F.obj X ◁ adj.counit.app T) := by
  let a := (tensorLeftAdjunction X Y).comp adj
  let b := projectionAdjunction adj X Y
  apply (b.homEquiv _ _).symm.injective
  -- The defining projection is exactly uniqueness of the two displayed right adjoints.
  change (b.homEquiv _ _).symm ((a.rightAdjointUniq b).hom.app T) = _
  exact (a.homEquiv_symm_rightAdjointUniq_hom_app b T).trans
    (projectionAdjunction_homEquiv_symm adj X Y T).symm

/-- The projection component is the adjunction unit followed by the right adjoint's lax product. -/
theorem projectionIso_hom_app (T : D) :
    let := adj.rightAdjointLaxMonoidal
    (projectionIso adj X Y).hom.app T = adj.unit.app X ▷ G.obj T ≫
      Functor.LaxMonoidal.μ G (F.obj X) T := by
  let := adj.rightAdjointLaxMonoidal
  dsimp only
  rw [projectionIso_hom_app_eq_homEquiv, Adjunction.rightAdjointLaxMonoidal_μ]
  simp only [Functor.id_obj]
  -- Give the unit its explicit composite-functor carrier before naturality.
  let η : X ⟶ G.obj (F.obj X) := adj.unit.app X
  change adj.homEquiv _ _ _ = η ▷ G.obj T ≫ adj.homEquiv _ _ _
  rw [← adj.homEquiv_naturality_left (η ▷ G.obj T)]
  congr 1
  simp only [map_whiskerRight, Category.assoc, μ_δ_assoc, tensorHom_def, η]
  rw [← comp_whiskerRight_assoc, adj.left_triangle_components X]
  simp only [id_whiskerRight, Category.id_comp]

/-- Projection is natural in the dualizable source object, independently of its chosen pairing. -/
@[reassoc]
theorem projectionIso_naturality_left {X' Y' : C} [ExactPairing X' Y']
    (f : X ⟶ X') (T : D) :
    f ▷ G.obj T ≫ (projectionIso adj X' Y').hom.app T =
      (projectionIso adj X Y).hom.app T ≫ G.map (F.map f ▷ T) := by
  let := adj.rightAdjointLaxMonoidal
  rw [projectionIso_hom_app, projectionIso_hom_app]
  have h : f ≫ adj.unit.app X' = adj.unit.app X ≫ G.map (F.map f) := by
    simpa only [Functor.id_map, Functor.comp_map] using adj.unit.naturality f
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc,
    Functor.LaxMonoidal.μ_natural_left]
  exact (Category.assoc _ _ _).symm

/-- The tensor-unit specialization is `X ⊗ G(𝟙) ≅ G(F(X))`. -/
def projectionTensorUnitIso : X ⊗ G.obj (𝟙_ D) ≅ G.obj (F.obj X) :=
  (projectionIso adj X Y).app (𝟙_ D) ≪≫ G.mapIso (ρ_ (F.obj X))

/-- The tensor-unit component is the counit transpose followed by the mapped unitor. -/
theorem projectionTensorUnitIso_hom :
    (projectionTensorUnitIso adj X Y).hom =
      adj.homEquiv _ _ (δ F X (G.obj (𝟙_ D)) ≫ F.obj X ◁ adj.counit.app (𝟙_ D)) ≫
        G.map (ρ_ (F.obj X)).hom := by
  simp only [projectionTensorUnitIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, projectionIso_hom_app_eq_homEquiv]

end CategoryTheory.Adjunction
