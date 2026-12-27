/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Finiteness of locally quasi-finite morphisms between proper schemes

A locally quasi-finite morphism `f : X ⟶ Y` over `S` is finite when `X` is proper and `Y` is
separated over `S`. For instance, an étale morphism between proper schemes over a field is finite.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If `f ≫ g` is proper, `g` is separated and `f` is locally quasi-finite, then `f` is finite. -/
theorem IsFinite.of_comp_of_locallyQuasiFinite {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    [IsProper (f ≫ g)] [IsSeparated g] [LocallyQuasiFinite f] : IsFinite f :=
  have := IsProper.of_comp f g
  .of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry
