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
linearly independent, so there are finitely many of them. By base change, a scheme finite over an
arbitrary base has finitely many points above a given field-valued point of the base.

## Main results

* `AlgebraicGeometry.Scheme.Hom.finite_points_of_isFinite`: a scheme finite over a field has
  finitely many rational points.
* `AlgebraicGeometry.finite_over_hom_of_isFinite`: a scheme finite over an arbitrary base has
  finitely many points above each point of the base with values in a field.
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

/-- **A finite scheme has finitely many points above a field-valued point of the base.** For `Y`
finite over `B` and a point `s` of `B` with values in a field `L`, there are finitely many
`L`-points of `Y` over `s`. -/
theorem finite_over_hom_of_isFinite {B : Scheme.{u}} {L : Type u} [Field L] (s : Spec (.of L) ⟶ B)
    (Y : Over B) [IsFinite Y.hom] : Finite (Over.mk s ⟶ Y) := by
  -- By the pullback adjunction these points are the rational points of the fibre over `s`.
  let e : (Over.map s).obj (𝟙_ (Over (Spec (.of L)))) ≅ Over.mk s :=
    Over.isoMk (Iso.refl _) (Category.id_comp _)
  have : Finite (𝟙_ (Over (Spec (.of L))) ⟶ (Over.pullback s).obj Y) :=
    (Limits.pullback.snd Y.hom s).finite_points_of_isFinite
  exact .of_equiv _ (((Over.mapPullbackAdj s).homEquiv _ Y).symm.trans e.homFromEquiv)

end AlgebraicGeometry
