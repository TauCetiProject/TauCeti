/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.RationalPoint.Affine
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Finiteness of the rational points of a finite scheme over a field

Let `f : X ⟶ Spec K` be a finite morphism to the spectrum of a field. Then `X` is affine and its
coordinate ring is a finite-dimensional `K`-algebra. The rational points of `X` are the characters
of this algebra (`AlgebraicGeometry.Scheme.Hom.pointsEquivAlgHom`), and distinct characters are
linearly independent, so there are finitely many of them.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_points_of_isFinite`: a scheme finite over a field has
  finitely many rational points.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **A finite scheme over a field has finitely many rational points.** For a finite morphism
`f : X ⟶ Spec K` to the spectrum of a field, there are finitely many `K`-points of `X` over
`Spec K`. -/
theorem Scheme.Hom.finite_points_of_isFinite {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    [IsFinite f] : Finite (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom.toAlgebra
  have hf : algebraMap K Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom :=
    RingHom.algebraMap_toAlgebra _
  have : Module.Finite K Γ(X, ⊤) := f.moduleFinite_appTop hf
  exact .of_equiv _ (f.pointsEquivAlgHom hf).symm

end AlgebraicGeometry
