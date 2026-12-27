/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic

/-!
# Higher direct images of twists on the projective line

The higher direct images of twisting sheaves along the structure morphism of the projective
line are direct sums of `twistingSheafCohomologyRankFormula m q` copies of the structure sheaf.
See the higher direct image calculation for `𝒪(m)` on `ℙ¹` in
[Stacks Project, Lemma 30.8.3](https://stacks.math.columbia.edu/tag/01XW).
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The `q`th higher direct image of `𝒪(m)` on the projective line is a direct sum of
`twistingSheafCohomologyRankFormula m q` copies of the structure sheaf. -/
theorem nonempty_iso_higherDirectImage_twistingSheaf_free (m : ℤ) (q : ℕ) :
    Nonempty (((projectiveLine R ↘ Spec (.of R)).higherDirectImage q).obj
      (Proj.twistingSheaf 𝒜 m) ≅ (FiniteLocallyFreeSheaf.free (Spec (.of R))
        (ULift.{u} (Fin (twistingSheafCohomologyRankFormula m q)))).obj) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_cohomology_twistingSheaf R m q
  exact ⟨((Proj.twistingSheaf 𝒜 m).tildeCohomologyIsoHigherDirectImage R q).symm ≪≫
    (tilde.functor (.of R)).mapIso e.toModuleIso ≪≫ FiniteLocallyFreeSheaf.tildePiIsoFree (.of R) _⟩

end TauCeti.AlgebraicGeometry.projectiveLine

end
