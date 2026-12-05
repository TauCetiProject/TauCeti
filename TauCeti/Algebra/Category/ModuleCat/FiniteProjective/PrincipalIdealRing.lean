/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Finitely generated projective modules over a principal ideal ring

Over a principal ideal ring `R` without zero divisors, such as a principal ideal domain or a
division ring, a submodule of a finitely generated projective module is again finitely generated
and projective: it is finitely generated since `R` is Noetherian, and free by
`Module.Free.of_injective_of_projective_of_isPrincipalIdealRing`. Hence the full
subcategory `TauCeti.finiteProjectiveModules R` is closed under subobjects, so under kernels, and
it has kernels. For `R = ℤ` this is the category `proj ℤ` of finitely generated free abelian
groups.

## Main declarations

* `TauCeti.isClosedUnderSubobjects_finiteProjectiveModules`: the instance
  `(finiteProjectiveModules R).IsClosedUnderSubobjects` for a principal ideal ring `R` without
  zero divisors.
-/

public section

namespace TauCeti

open CategoryTheory

universe u

variable (R : Type u) [Ring R] [NoZeroDivisors R] [IsPrincipalIdealRing R]

/-- **Over a principal ideal ring without zero divisors, finitely generated projective modules
are closed under subobjects**: a submodule of a finitely generated projective module is finitely
generated, and free since it embeds in a projective module. -/
instance isClosedUnderSubobjects_finiteProjectiveModules :
    (finiteProjectiveModules R).IsClosedUnderSubobjects where
  prop_of_mono {M N} f _ hN := by
    obtain ⟨_, _⟩ := finiteProjectiveModules_iff.mp hN
    have hf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).1 inferInstance
    have : Module.Finite R M := Module.Finite.of_injective f.hom hf
    have : Module.Free R M :=
      Module.Free.of_injective_of_projective_of_isPrincipalIdealRing f.hom hf
    exact finiteProjectiveModules_iff.mpr ⟨inferInstance, Module.Projective.of_free⟩

end TauCeti
