/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated

/-!
# The Euler characteristic on the Grothendieck group of coherent sheaves

Let `X` be a locally noetherian, quasi-compact and quasi-separated scheme over a commutative ring
`R`, such that the cohomology of every coherent sheaf on `X` has finite length over `R`. This holds
for instance if `X` is proper over an Artinian ring `R`. Since the length Euler characteristic
`χ_R(X, F) = ∑ᵢ (-1)ⁱ ℓ_R Hⁱ(X, F)` (`AlgebraicGeometry.Scheme.Modules.lengthEulerChar`) is additive
in short exact sequences, it is a homomorphism from the Grothendieck group of coherent sheaves on
`X` to the integers.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.lengthEulerCharHom`: the length Euler
  characteristic as a homomorphism on the Grothendieck group.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
  TauCeti.AlgebraicGeometry.Scheme.Modules

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  [IsLocallyNoetherian X] [CompactSpace X] [QuasiSeparatedSpace X]
  [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- **The Euler characteristic on the Grothendieck group of coherent sheaves**: the homomorphism
`[F] ↦ χ_R(X, F) = ∑ᵢ (-1)ⁱ ℓ_R Hⁱ(X, F)`, for a noetherian scheme `X` over `R` on which the
cohomology of every coherent sheaf has finite length over `R`. -/
noncomputable def lengthEulerCharHom
    (h : ∀ (F : X.Modules) [F.IsFinitePresentation] (i : ℕ), IsFiniteLength R (Cohomology F i)) :
    AbelianK0.{w} (FinitelyPresentedSheaf X) →+ ℤ :=
  AbelianK0.lift
    { obj F := lengthEulerChar R ((toModules X).obj F)
      map_shortExact S hS := by
        obtain ⟨N, hN⟩ := exists_subsingleton_cohomology X
        exact lengthEulerChar_eq_add R (hS.map_of_exact (toModules X))
          (h ((toModules X).obj S.X₁)) (h ((toModules X).obj S.X₂))
          (hN ((toModules X).obj S.X₁)) (hN ((toModules X).obj S.X₂)) }

/-- The value of `lengthEulerCharHom` on the class of a coherent sheaf is its length Euler
characteristic. -/
@[simp]
theorem lengthEulerCharHom_of
    (h : ∀ (F : X.Modules) [F.IsFinitePresentation] (i : ℕ), IsFiniteLength R (Cohomology F i))
    (F : FinitelyPresentedSheaf X) :
    lengthEulerCharHom R h (.of F) = lengthEulerChar R ((toModules X).obj F) :=
  AbelianK0.lift_of _ F

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
