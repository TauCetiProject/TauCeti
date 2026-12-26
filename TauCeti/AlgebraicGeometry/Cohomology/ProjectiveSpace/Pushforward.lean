/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Spec
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Direct images of the twisting sheaves of projective space over an affine base

Let `M` be a free module of finite rank at least two over a commutative ring `R`, and let
`p : Proj (Sym M) ⟶ Spec R` be the structure morphism. The higher direct images `R^q p_* 𝒪(m)` are
finite locally free for all `m : ℤ` and `q : ℕ`
(`Module.Basis.isFiniteLocallyFree_higherDirectImage_twistingSheaf`), because the cohomology groups
`H^q(Proj (Sym M), 𝒪(m))` are finite free `R`-modules. In particular `p_* 𝒪(m)` is finite locally
free (`Module.Basis.isFiniteLocallyFree_pushforward_twistingSheaf`).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra

universe u

namespace Module.Basis

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Finite κ]
  [Nontrivial κ] (b : Module.Basis κ R M) (m : ℤ)

include b

/-- For `M` free of finite rank at least two and `p : Proj (Sym M) ⟶ Spec R`, the higher direct
image `R^q p_* 𝒪(m)` is finite locally free for all `m : ℤ` and `q : ℕ`. -/
theorem isFiniteLocallyFree_higherDirectImage_twistingSheaf (q : ℕ) :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
      (((Proj (homogeneousSubmodule R M) ↘ Spec (.of R)).higherDirectImage q).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) m)) := by
  have := Module.Finite.of_basis b
  have := b.finite_cohomology_twistingSheaf m q
  have := b.free_cohomology_twistingSheaf m q
  exact (Scheme.Modules.isFiniteLocallyFree_higherDirectImage_Spec_iff _ R q).mpr
    ⟨inferInstance, inferInstance⟩

/-- For `M` free of finite rank at least two and `p : Proj (Sym M) ⟶ Spec R`, the direct image
`p_* 𝒪(m)` is finite locally free for every integer `m`. It is zero for `m < 0`. -/
theorem isFiniteLocallyFree_pushforward_twistingSheaf :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
      ((Scheme.Modules.pushforward (Proj (homogeneousSubmodule R M) ↘ Spec (.of R))).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) m)) :=
  (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
    ((Proj (homogeneousSubmodule R M) ↘ Spec (.of R)).higherDirectImageZeroIso.app _)
    (b.isFiniteLocallyFree_higherDirectImage_twistingSheaf m 0)

end Module.Basis
