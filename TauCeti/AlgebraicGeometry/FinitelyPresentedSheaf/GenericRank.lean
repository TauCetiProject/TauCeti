/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GenericRank
public import TauCeti.CategoryTheory.GrothendieckGroup.Abelian
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# The rank on the Grothendieck group of coherent sheaves

On a locally Noetherian integral scheme `X`, the generic rank
(`AlgebraicGeometry.Scheme.Modules.genericRank`) is additive in short exact sequences of coherent
sheaves. So it is a homomorphism from the Grothendieck group of coherent sheaves on `X` to the
integers.

## Main definitions

* `TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.rankHom`: the generic rank as a homomorphism on
  the Grothendieck group.
-/

public section

open CategoryTheory AlgebraicGeometry

universe w u

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

variable (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
  [EssentiallySmall.{w} (FinitelyPresentedSheaf X)]

/-- The generic rank, as a homomorphism on the Grothendieck group of coherent sheaves on a locally
Noetherian integral scheme. -/
noncomputable def rankHom : AbelianK0.{w} (FinitelyPresentedSheaf X) →+ ℤ :=
  AbelianK0.lift
    { obj F := ((toModules X).obj F).genericRank
      map_shortExact S hS := by
        have : Module.Finite X.functionField
            ((S.map (toModules X)).X₂.presheaf.stalk (genericPoint X)) :=
          ((toModules X).obj S.X₂).finite_stalk (genericPoint X)
        exact_mod_cast Scheme.Modules.genericRank_eq_add_of_shortExact
          (hS.map_of_exact (toModules X)) }

variable {X}

/-- The value of `rankHom` on the class of a coherent sheaf is its generic rank. -/
@[simp]
lemma rankHom_of (F : FinitelyPresentedSheaf X) :
    rankHom X (AbelianK0.of F) = ((toModules X).obj F).genericRank :=
  AbelianK0.lift_of _ F

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
