/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Finiteness.Comp

/-!
# Descent of finiteness along a scheme-theoretically dominant morphism

Over each Noetherian affine open of the target, functions on the intermediate scheme
form a submodule of a finite module.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

/-- An affine morphism to a locally Noetherian scheme is finite if its composite with a
scheme-theoretically dominant morphism is finite. -/
theorem IsFinite.of_comp_of_isSchemeTheoreticallyDominant {X Y Z : Scheme.{u}}
    (π : X ⟶ Y) (f : Y ⟶ Z) [IsLocallyNoetherian Z] [IsAffineHom f]
    [IsSchemeTheoreticallyDominant π] [IsFinite (π ≫ f)] : IsFinite f where
  finite_app U hU := by
    have : QuasiCompact π := QuasiCompact.of_comp π f
    have : IsNoetherianRing Γ(Z, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    exact RingHom.Finite.of_comp_finite_of_injective (g := (π.app (f ⁻¹ᵁ U)).hom)
      (π.app_injective _) ((π ≫ f).finite_app U hU)

end AlgebraicGeometry
