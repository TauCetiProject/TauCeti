/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension

/-!
# Finitely generated projective modules over a hereditary Noetherian ring

Over a left Noetherian ring `R` whose modules all have projective dimension at most one (a left
hereditary ring), a submodule of a finitely generated projective module is again finitely
generated and projective: it is finitely generated since `R` is Noetherian, and projective since
its quotient has projective dimension at most one
(`CategoryTheory.projective_of_mono_of_hasProjectiveDimensionLE_one`). Hence the full subcategory
`TauCeti.finiteProjectiveModules R` is closed under subobjects, so under kernels, and it has
kernels. This covers principal ideal rings without zero divisors
(`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`), such as `ℤ`, for which this is
the category `proj ℤ` of finitely generated free abelian groups.

## Main declarations

* `TauCeti.isClosedUnderSubobjects_finiteProjectiveModules`: the instance
  `(finiteProjectiveModules R).IsClosedUnderSubobjects` for a left hereditary Noetherian ring `R`.
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable (R : Type u) [Ring R] [IsNoetherianRing R]
  [∀ M : ModuleCat.{u} R, HasProjectiveDimensionLE M 1]

/-- **Over a left hereditary Noetherian ring, finitely generated projective modules are closed
under subobjects**: a submodule of a finitely generated projective module is finitely generated,
and projective since its quotient has projective dimension at most one. -/
instance isClosedUnderSubobjects_finiteProjectiveModules :
    (finiteProjectiveModules R).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hN
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
    have : Module.Finite R M := Module.Finite.of_injective f.hom hf
    have : Projective M := projective_of_mono_of_hasProjectiveDimensionLE_one f
    exact finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩

end TauCeti
