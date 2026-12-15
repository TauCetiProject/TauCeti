/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Covering families of the fppf precoverage

Isomorphisms form singleton coverings in `AlgebraicGeometry.Scheme.fppfPrecoverage`
(`AlgebraicGeometry.Scheme.hasIsos_fppfPrecoverage`), and the fppf precoverage of `Scheme.{u}` is
`u`-small (`AlgebraicGeometry.Scheme.small_fppfPrecoverage`). A finite map between field spectra is
a singleton fppf cover.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

/-- Singletons of isomorphisms are fppf coverings. -/
instance hasIsos_fppfPrecoverage : fppfPrecoverage.{u}.HasIsos :=
  ⟨fun f _ ↦ f.singleton_mem_fppfPrecoverage⟩

/-- The fppf precoverage is `u`-small: its covering families can be indexed by the points of the
target. Instance search does not see `fppfPrecoverage` as `precoverage _`. -/
instance small_fppfPrecoverage : Precoverage.Small.{u} fppfPrecoverage.{u} :=
  inferInstanceAs (Precoverage.Small.{u} (precoverage _))

section Singleton

variable {S : Scheme.{u}}

/-- A single flat, surjective, locally finitely presented map is a cover in the big fppf site. -/
theorem generate_singleton_mem_fppfTopology_over {U V : Over S} (d : U ⟶ V)
    [Flat d.left] [Surjective d.left] [LocallyOfFinitePresentation d.left] :
    Sieve.generate (Presieve.singleton d) ∈ (fppfTopology.over S) V := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_generate,
    ← Sieve.arrows_generate_map_eq_functorPushforward, Sieve.generate_sieve,
    Presieve.map_singleton]
  exact Precoverage.generate_mem_toGrothendieck d.left.singleton_mem_fppfPrecoverage

/-- A finite morphism between spectra of fields gives a single fppf cover over the base. -/
theorem generate_singleton_mem_fppfTopology_over_of_isFinite {L K : Type u} [Field L] [Field K]
    {a : Spec (.of K) ⟶ S} {b : Spec (.of L) ⟶ S}
    (j : Over.mk a ⟶ Over.mk b) [IsFinite j.left] :
    Sieve.generate (Presieve.singleton j) ∈ (fppfTopology.over S) (Over.mk b) := by
  have he : Spec.map (Spec.preimage j.left) = j.left := Spec.map_preimage j.left
  have hSpecFinite : IsFinite (Spec.map (Spec.preimage j.left)) := by
    rw [he]
    infer_instance
  have hfinite := (IsFinite.SpecMap_iff _).mp hSpecFinite
  have : LocallyOfFinitePresentation j.left := by
    rw [← he, LocallyOfFinitePresentation.SpecMap_iff]
    exact RingHom.FinitePresentation.of_finiteType.mp (RingHom.FiniteType.of_finite hfinite)
  have : Flat j.left := by
    rw [← he, Flat.SpecMap_iff]
    let _ : Algebra L K := (Spec.preimage j.left).hom.toAlgebra
    exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat L K)
  have : Surjective j.left := by
    -- The objects underlying `Over.mk a` and `Over.mk b` are the field spectra
    -- on which instance search finds surjectivity.
    let e : Spec (.of K) ⟶ Spec (.of L) := j.left
    exact inferInstanceAs (Surjective e)
  exact generate_singleton_mem_fppfTopology_over j

/-- A finite map of field spectra and its compatibility with the maps to the base determine a
singleton cover in the big fppf site. -/
theorem generate_singleton_mem_fppfTopology_over_homMk_of_isFinite
    {L K : Type u} [Field L] [Field K] {a : Spec (.of K) ⟶ S} {b : Spec (.of L) ⟶ S}
    (e : Spec (.of K) ⟶ Spec (.of L)) [IsFinite e] (w : e ≫ b = a) :
    Sieve.generate (Presieve.singleton (Over.homMk e w : Over.mk a ⟶ Over.mk b)) ∈
      (fppfTopology.over S) (Over.mk b) := by
  have : IsFinite (Over.homMk e w : Over.mk a ⟶ Over.mk b).left := by
    simpa only [Over.homMk_left] using (inferInstance : IsFinite e)
  exact generate_singleton_mem_fppfTopology_over_of_isFinite (Over.homMk e w)

end Singleton

end AlgebraicGeometry.Scheme
