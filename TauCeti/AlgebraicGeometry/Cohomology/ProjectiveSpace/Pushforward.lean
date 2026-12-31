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

Let `M` be a free module of finite rank over a commutative ring `R`, and let
`p : Proj (Sym M) ⟶ Spec R` be the structure morphism. The higher direct images `R^q p_* 𝒪(m)` are
finite locally free for all `m : ℤ` and `q : ℕ`
(`Module.Basis.isFiniteLocallyFree_higherDirectImage_twistingSheaf`), because the cohomology groups
`H^q(Proj (Sym M), 𝒪(m))` are finite free `R`-modules. In particular `p_* 𝒪(m)` is finite locally
free (`Module.Basis.isFiniteLocallyFree_pushforward_twistingSheaf`). In positive degree `q`, the
higher direct image of any twist vanishes unless the basis has `q + 1` elements
(`Module.Basis.isZero_higherDirectImage_twistingSheaf_of_card_ne`).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra

universe u

namespace Module.Basis

/-- Let `M` have a finite basis over a commutative ring `R`. For the projection
`p : Proj (Sym M) ⟶ Spec R`, the sheaf `R^q p_* 𝒪(m)` vanishes for every integer `m` and every
positive degree `q` such that the basis has size different from `q + 1`. -/
theorem isZero_higherDirectImage_twistingSheaf_of_card_ne {R M : Type u} [CommRing R]
    [AddCommMonoid M] [Module R M] {κ : Type*} [Fintype κ] (b : Module.Basis κ R M)
    (m : ℤ) {q : ℕ} (hq : 0 < q) (h : Fintype.card κ ≠ q + 1) :
    Limits.IsZero (((Proj (homogeneousSubmodule R M) ↘ Spec (.of R)).higherDirectImage q).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) m)) := by
  have := Module.Finite.of_basis b
  have := b.subsingleton_cohomology_twistingSheaf_of_card_ne m hq h
  exact Scheme.Hom.isZero_higherDirectImage_of_subsingleton_cohomology _ _ q

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M] {κ : Type*} [Finite κ]
  (b : Module.Basis κ R M) (m : ℤ)

include b

/-- For `M` free of finite rank and `p : Proj (Sym M) ⟶ Spec R`, the higher direct image
`R^q p_* 𝒪(m)` is finite locally free for all `m : ℤ` and `q : ℕ`. -/
theorem isFiniteLocallyFree_higherDirectImage_twistingSheaf (q : ℕ) :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
      (((Proj (homogeneousSubmodule R M) ↘ Spec (.of R)).higherDirectImage q).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) m)) := by
  have := Module.Finite.of_basis b
  have := b.finite_cohomology_twistingSheaf m q
  have := b.free_cohomology_twistingSheaf m q
  exact (Scheme.Modules.isFiniteLocallyFree_higherDirectImage_Spec_iff _ R q).mpr
    ⟨inferInstance, inferInstance⟩

/-- For `M` free of finite rank and `p : Proj (Sym M) ⟶ Spec R`, the direct image `p_* 𝒪(m)` is
finite locally free for every integer `m`. -/
theorem isFiniteLocallyFree_pushforward_twistingSheaf :
    Scheme.Modules.isFiniteLocallyFree (Spec (.of R))
      ((Scheme.Modules.pushforward (Proj (homogeneousSubmodule R M) ↘ Spec (.of R))).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) m)) :=
  (Scheme.Modules.isFiniteLocallyFree _).prop_of_iso
    ((Proj (homogeneousSubmodule R M) ↘ Spec (.of R)).higherDirectImageZeroIso.app _)
    (b.isFiniteLocallyFree_higherDirectImage_twistingSheaf m 0)

end Module.Basis
