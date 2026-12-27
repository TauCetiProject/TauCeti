/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Cohomology

import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import TauCeti.AlgebraicGeometry.Sites.Big.DisjointCover
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Detection

/-!
# Local effacement on the big fppf site

Every positive-degree fppf cohomology class of an `S`-scheme `T` with quasi-compact underlying
scheme vanishes after restriction along a single flat, surjective, locally finitely presented
morphism `W ⟶ T` with `W` affine
(`AlgebraicGeometry.Scheme.fppfCohomology.exists_isAffine_restrict_eq_zero`). A covering sieve
kills the class by local vanishing; it contains an fppf cover of `T`, whose members are open maps,
so finitely many affine opens of its members already cover `T`. The disjoint union `W` of these
spectra is affine, and restriction to the members of a disjoint union detects zero cohomology
classes, since every fppf sheaf takes a disjoint union to the product of its sections on the
members (`AlgebraicGeometry.Scheme.isLimitSectionsSigmaOver`). The finite affine refinement is
`AlgebraicGeometry.Scheme.exists_affineCover_flat_of_mem_fppfTopology`. This follows the small
étale case, `CategoryTheory.Sheaf.exists_affine_surjective_etale_restriction_eq_zero`.

This is the local step in the computation of the fppf cohomology of quasi-coherent modules on
affine schemes, which then reduces to the Čech complex of a single faithfully flat cover.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomology.exists_isAffine_restrict_eq_zero`: a positive-degree
  class is killed by one flat, surjective, locally finitely presented map with affine source.

## References

* The Stacks Project, Proposition 35.9.3 (tag 03DW), whose proof uses this reduction to standard
  fppf coverings of affine schemes, and Section 21.10 (tag 03AV), *Čech cohomology and
  cohomology*.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u

variable {S : Scheme.{u}}

/-- **Fppf-local effacement on a single affine cover.** Every positive-degree fppf cohomology
class of an `S`-scheme `T` with quasi-compact underlying scheme vanishes after restriction along a
single flat, surjective, locally finitely presented morphism `W ⟶ T` with `W` affine. -/
theorem fppfCohomology.exists_isAffine_restrict_eq_zero
    (G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) {T : Over S} [CompactSpace T.left]
    {n : ℕ} (x : fppfCohomology G T (n + 1)) :
    ∃ (W : Over S) (f : W ⟶ T), IsAffine W.left ∧ Flat f.left ∧ Surjective f.left ∧
      LocallyOfFinitePresentation f.left ∧ fppfCohomology.restrict G f (n + 1) x = 0 := by
  -- A covering sieve kills `x`; take a finite affine fppf cover of `T.left` inside it, and let
  -- `W` be the disjoint union of its members.
  obtain ⟨R, hR, hx⟩ := exists_mem_ext_uliftFreeYonedaSheaf_restrict_eq_zero x
  obtain ⟨𝒱, h𝒱, h𝒱R⟩ := exists_affineCover_flat_of_mem_fppfTopology
    ((GrothendieckTopology.mem_over_iff _ R).mp hR)
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.Flat)
  have : IsZariskiLocalAtSource (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := @RingHom.FinitePresentation)
  let V (j : 𝒱.I₀) : Over S := Over.mk (𝒱.f j ≫ T.hom)
  let f : sigmaOver V ⟶ T := Over.homMk (Sigma.desc 𝒱.f)
    (Sigma.hom_ext _ _ fun j ↦ by simp [V])
  have hf (j : 𝒱.I₀) : sigmaOverι V j ≫ f = Over.homMk (𝒱.f j) :=
    Over.OverMorphism.ext (by simp [f])
  refine ⟨sigmaOver V, f, ?_, IsZariskiLocalAtSource.sigmaDesc 𝒱.map_prop,
    Surjective.sigmaDesc_of_union_range_eq_univ
      (Set.eq_univ_of_forall fun t ↦ Set.mem_iUnion.2 ⟨𝒱.idx t, 𝒱.covers t⟩),
    IsZariskiLocalAtSource.sigmaDesc fun j ↦ (h𝒱R j).1, ?_⟩
  · have : Finite 𝒱.I₀ := h𝒱
    exact inferInstanceAs (IsAffine (∐ fun j ↦ Spec (𝒱.X j)))
  · refine ext_uliftFreeYonedaSheaf_eq_zero_of_isLimit_restrictions (sigmaOverι V)
      (isLimitSectionsSigmaOver V zariskiTopology_le_fppfTopology) _ fun j ↦ ?_
    rw [fppfCohomology.restrict_apply, Abelian.Ext.mk₀_comp_mk₀_assoc, ← Functor.map_comp, hf j]
    exact hx _ ((Sieve.overEquiv_iff R (𝒱.f j)).mp (h𝒱R j).2)

end AlgebraicGeometry.Scheme
