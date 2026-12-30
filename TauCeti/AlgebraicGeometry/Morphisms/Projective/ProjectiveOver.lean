/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Projective.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.RelativelyAmple
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Projective morphisms to the spectrum of a ring

Over an affine base `Spec R` the two notions of projectivity in Tau Ceti agree: a scheme `X` over
`Spec R` is projective over `R` (`AlgebraicGeometry.Scheme.IsProjectiveOver`, a closed subscheme of
`Proj (Sym_R M)` for a finite `R`-module `M`) exactly when its structure morphism is projective
(`TauCeti.AlgebraicGeometry.IsProjective`, a closed subscheme of the projective bundle of a
finite-type quasi-coherent module on the base).

Both are the proper schemes over `Spec R` with an ample line bundle: over the affine scheme
`Spec R`, a line bundle is relatively ample exactly when it is ample.

## Main results

* `AlgebraicGeometry.Scheme.isProjective_iff_isProjectiveOver`: `X ↘ Spec R` is projective
  exactly when `X` is projective over `R`.
* `AlgebraicGeometry.Proj.isProjective_toSpecCoeff`: projective space `Proj R[σ]` on finitely many
  coordinates is projective over `Spec R`.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- **Projectivity over a ring is projectivity of the structure morphism.** A scheme `X` over
`Spec R` is projective over `R` exactly when its structure morphism `X ⟶ Spec R` is a projective
morphism. -/
theorem isProjective_iff_isProjectiveOver :
    IsProjective (X ↘ Spec (.of R)) ↔ X.IsProjectiveOver R := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := IsProjective.exists_isRelativelyAmple (X ↘ Spec (.of R))
    exact IsProjectiveOver.of_isAmple R ha.isAmple
  · obtain ⟨L, hL⟩ := IsProjectiveOver.exists_isAmple R X
    exact IsProjective.of_isRelativelyAmple _ (hL.isRelativelyAmple (X ↘ Spec (.of R)))

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- Projective space `Proj R[σ]` on finitely many coordinates is projective over `Spec R`. -/
instance isProjective_toSpecCoeff (R σ : Type u) [CommRing R] [Finite σ] :
    IsProjective (toSpecCoeff (MvPolynomial.homogeneousSubmodule σ R)) :=
  (Scheme.isProjective_iff_isProjectiveOver R _).mpr inferInstance

end AlgebraicGeometry.Proj
