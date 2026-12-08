/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

/-!
# Cohomological dimension of a local field in its characteristic

For a nonarchimedean local field of characteristic `p > 0`, the `p`-cohomological dimension is
exactly one. The upper bound holds for every field of characteristic `p` by Artin–Schreier.
For the lower bound, the unramified quotient `G_K → ℤ̂` pulls a nonzero character modulo `p`
back to a nonzero class of `H¹(G_K, 𝔽_p)`.
-/

public section

namespace TauCeti.ClassFieldTheory

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The `p`-cohomological dimension of a nonarchimedean local field of characteristic
`p > 0` is one. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_eq_one_of_charP
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    cohomologicalDimensionAt.{u} p (Field.absoluteGaloisGroup K) = 1 := by
  refine (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP p).antisymm ?_
  have := zHat.nontrivial_cohomFp_one p
  let e := cohomFpLinearEquivContinuousZModDual p (Field.absoluteGaloisGroup K)
  let e' := cohomFpLinearEquivContinuousZModDual p zHat
  exact le_cohomologicalDimensionAt_of_nontrivial_cohomFp
    (e.symm.injective.comp <|
      ((unramifiedZHatHom K).continuousZModDualMap_injective_of_surjective (n := p)
        (unramifiedZHatHom_surjective K)).comp e'.injective).nontrivial

end TauCeti.ClassFieldTheory
