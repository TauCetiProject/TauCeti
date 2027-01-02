/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder

/-!
# Mapping cylinders of families

The mapping cylinder applied objectwise to a map of diagrams gives a new diagram.
A section of the source gives a path of sections of the cylinder. Its endpoints
come from the two inclusions. This also works after any restriction of the indexing
category, which allows choices to be made only on a given subdiagram.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

universe u

namespace SSet.mappingCylinder

noncomputable section

variable {D J : Type*} [Category* D] [Category* J] {X Y : D ⥤ SSet.{u}} (p : X ⟶ Y)

/-- Apply the mapping cylinder to each component of a natural transformation. -/
@[expose]
public def diagram : D ⥤ SSet.{u} where
  obj a := mappingCylinder (p.app a)
  map {a b} f := map (p.app a) (X.map f) (Y.map f) (p.naturality f).symm
  map_id a := by simp
  map_comp _ _ := by rw [map_comp]; simp

/-- The natural inclusion at the initial end of the cylinder. -/
@[expose]
public def diagramSource : X ⟶ diagram p where
  app a := source (p.app a)
  naturality _ _ f := (source_map _ _ _ (p.naturality f).symm).symm

/-- The natural inclusion at the target end of the cylinder. -/
@[expose]
public def diagramTarget : Y ⟶ diagram p where
  app a := target (p.app a)
  naturality _ _ f := (target_map _ _ _ (p.naturality f).symm).symm

public instance : Mono (diagramSource p) := by
  have (a : D) : Mono ((diagramSource p).app a) := inferInstanceAs (Mono (source (p.app a)))
  exact NatTrans.mono_of_mono_app _

public instance (a : D) [IsWeakHomotopyEquivalence (p.app a)] :
    IsWeakHomotopyEquivalence ((diagramSource p).app a) :=
  inferInstanceAs (IsWeakHomotopyEquivalence (source (p.app a)))

/-- The projection to the target is natural in the indexing category. -/
@[expose]
public def diagramRetraction : diagram p ⟶ Y where
  app a := retraction (p.app a)
  naturality _ _ f := map_retraction _ _ _ (p.naturality f).symm

@[reassoc (attr := simp)]
public lemma diagramSource_retraction : diagramSource p ≫ diagramRetraction p = p :=
  NatTrans.ext (funext fun a ↦ source_retraction (p.app a))

@[reassoc (attr := simp)]
public lemma diagramTarget_retraction : diagramTarget p ≫ diagramRetraction p = 𝟙 Y :=
  NatTrans.ext (funext fun a ↦ target_retraction (p.app a))

/-- The canonical path of maps from the source into the cylinder. -/
@[expose]
public def diagramPath : X ⋙ tensorRight Δ[1] ⟶ diagram p where
  app _ := pushout.inl _ _
  naturality _ _ f := (inl_map _ _ _ (p.naturality f).symm).symm

@[reassoc (attr := simp)]
public lemma ι₀_diagramPath (a : D) : ι₀ ≫ (diagramPath p).app a = (diagramSource p).app a :=
  (source_eq _).symm

@[reassoc (attr := simp)]
public lemma ι₁_diagramPath (a : D) :
    ι₁ ≫ (diagramPath p).app a = p.app a ≫ (diagramTarget p).app a :=
  pushout.condition

@[reassoc (attr := simp)]
public lemma diagramPath_retraction (a : D) :
    (diagramPath p).app a ≫ (diagramRetraction p).app a = fst _ Δ[1] ≫ p.app a :=
  inl_retraction _

end

end SSet.mappingCylinder

namespace SSet

variable {D J : Type*} [Category* D] {X : D ⥤ SSet.{u}} [Category* J] (F : J ⥤ D)
    (s : (Functor.const J).obj Δ[0] ⟶ F ⋙ X)

/-- Parameterize a section by the interval after restriction to a subdiagram. -/
@[expose]
public def sectionTensor : (Functor.const J).obj Δ[1] ⟶ F ⋙ X ⋙ tensorRight Δ[1] where
  app a := lift (stdSimplex.isTerminalObj₀.from _ ≫ s.app a) (𝟙 _)
  naturality a b f := by
    have e : s.app a ≫ X.map (F.map f) = s.app b :=
      (s.naturality f).symm.trans (Category.id_comp _)
    dsimp
    rw [Category.id_comp]
    ext : 1 <;> simp [e]

@[reassoc (attr := simp)]
public lemma δ_one_sectionTensor (a : J) :
    stdSimplex.δ 1 ≫ (sectionTensor F s).app a = s.app a ≫ ι₀ := by
  dsimp [sectionTensor]
  ext : 1
  · rw [Category.assoc, lift_fst, Category.assoc, ι₀_fst, Category.comp_id,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _), Category.id_comp]
  · simp [ι₀, stdSimplex.δ_one_eq_const]

@[reassoc (attr := simp)]
public lemma δ_zero_sectionTensor (a : J) :
    stdSimplex.δ 0 ≫ (sectionTensor F s).app a = s.app a ≫ ι₁ := by
  dsimp [sectionTensor]
  ext : 1
  · rw [Category.assoc, lift_fst, Category.assoc, ι₁_fst, Category.comp_id,
      ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _), Category.id_comp]
  · simp [ι₁, stdSimplex.δ_zero_eq_const]

end SSet
