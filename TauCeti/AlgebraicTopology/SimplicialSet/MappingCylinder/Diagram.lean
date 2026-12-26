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

variable (F : J ⥤ D) (s : (Functor.const J).obj Δ[0] ⟶ F ⋙ X)

/-- Follow a section from the source end of the cylinder to the target end. -/
@[expose]
public def sectionPath : (Functor.const J).obj Δ[1] ⟶ F ⋙ diagram p where
  app a := lift (stdSimplex.isTerminalObj₀.from _ ≫ s.app a) (𝟙 _) ≫ pushout.inl _ _
  naturality a b f := by
    have e : s.app a ≫ X.map (F.map f) = s.app b :=
      (s.naturality f).symm.trans (Category.id_comp _)
    dsimp [diagram]
    rw [Category.id_comp, Category.assoc, inl_map, ← Category.assoc]
    congr 1
    ext : 1 <;> simp [e]

@[reassoc (attr := simp)]
public lemma δ_one_sectionPath (a : J) :
    stdSimplex.δ 1 ≫ (sectionPath p F s).app a = s.app a ≫ source (p.app (F.obj a)) := by
  have e : stdSimplex.δ 1 ≫ lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ s.app a) (𝟙 Δ[1]) =
      s.app a ≫ ι₀ := by
    ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, ι₀_fst, Category.comp_id,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _), Category.id_comp]
    · simp [ι₀, stdSimplex.δ_one_eq_const]
  rw [source_eq, ← Category.assoc, ← e, Category.assoc]
  rfl

@[reassoc (attr := simp)]
public lemma δ_zero_sectionPath (a : J) :
    stdSimplex.δ 0 ≫ (sectionPath p F s).app a =
      s.app a ≫ p.app (F.obj a) ≫ target (p.app (F.obj a)) := by
  have e : stdSimplex.δ 0 ≫ lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ s.app a) (𝟙 Δ[1]) =
      s.app a ≫ ι₁ := by
    ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, ι₁_fst, Category.comp_id,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
          (stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _), Category.id_comp]
    · simp [ι₁, stdSimplex.δ_zero_eq_const]
  rw [← pushout.condition, ← Category.assoc, ← e, Category.assoc]
  rfl

end

end SSet.mappingCylinder
