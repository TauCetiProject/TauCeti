/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.Fibers.Integral
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.NoetherianSpace.ClosedPoints

/-!
# Finiteness from a surjective precomposition

A separated morphism locally of finite type is finite if its composite with a
surjective morphism is integral (`IsFinite.of_surjective_of_isIntegralHom_comp`).

In a commutative square `p ≫ g = f ≫ i` with `p` surjective and `g` locally of finite type,
if `p` and `i` are finite, then `g` is finite if and only if `f` is finite
(`AlgebraicGeometry.IsFinite.iff_of_commSq`).

For an integral composite `T ⟶ Z ⟶ S` as above, the fibres of `T ⟶ S` can be infinite,
but all their points are closed in those fibres.
The induced maps on fibres are closed surjections. Thus each fibre of `Z ⟶ S` is a
Noetherian scheme in which every point is closed, so it has finitely many points.

## References

* [Stacks Project, Tag 03GN](https://stacks.math.columbia.edu/tag/03GN) for the properness
  step (`IsProper.of_comp_surjective`).
* [Stacks Project, Tag 02LS](https://stacks.math.columbia.edu/tag/02LS) for the fact that
  a proper locally quasi-finite morphism is finite
  (`IsFinite.of_isProper_of_locallyQuasiFinite`).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- A separated morphism locally of finite type is finite if its composite with a
surjective morphism is integral. -/
theorem IsFinite.of_surjective_of_isIntegralHom_comp {T Z S : Scheme.{u}} (e : T ⟶ Z) (g : Z ⟶ S)
    [Surjective e] [IsIntegralHom (e ≫ g)] [IsSeparated g] [LocallyOfFiniteType g] :
    IsFinite g := by
  have : IsProper g := IsProper.of_comp_surjective e g
  have : IsIntegralHom e := IsIntegralHom.of_comp e g
  have : LocallyQuasiFinite g := LocallyQuasiFinite.of_finite_preimage_singleton g fun s ↦ by
    have : IsNoetherian (g.fiber s) :=
      TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (g.fiberToSpecResidueField s)
    -- The map on fibres is closed and surjective, so every point downstairs is closed.
    let p := e.fiberCompMap g s
    rw [← g.range_fiberι s, ← Set.image_univ]
    refine Set.Finite.image _ (isClosed_univ.finite_of_subset_closedPoints ?_)
    intro z _
    obtain ⟨t, rfl⟩ := p.surjective z
    simpa only [mem_closedPoints_iff, Set.image_singleton] using
      p.isClosedMap {t} isClosed_singleton
  exact IsFinite.of_isProper_of_locallyQuasiFinite g

/-- If `p` is surjective, `p` and `i` are finite and `g` is locally of finite type, then
`g` is finite if and only if `f` is finite in a commutative square. -/
theorem IsFinite.iff_of_commSq {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ X'} {i : Y ⟶ Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [Surjective p] [IsFinite p] [IsFinite i] [LocallyOfFiniteType g]
    (h : p ≫ g = f ≫ i) : IsFinite g ↔ IsFinite f := by
  constructor
  · intro
    have : IsFinite (f ≫ i) := by rw [← h]; infer_instance
    exact IsFinite.of_comp f i
  · intro
    have : IsFinite (p ≫ g) := by rw [h]; infer_instance
    have := IsSeparated.of_comp_surjective p g
    exact IsFinite.of_surjective_of_isIntegralHom_comp p g

end AlgebraicGeometry
