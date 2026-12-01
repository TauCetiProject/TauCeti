/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Kernels

import TauCeti.CategoryTheory.Sites.LocallyConstant.Module

/-!
# Finite lisse étale sheaves form a weak Serre class

Let `S` be a scheme and `Λ` a ring. This file proves that finite lisse étale sheaves of
`Λ`-modules on `S` (`CategoryTheory.Sheaf.IsFiniteLisse`) are closed under extensions when `Λ` is
left Noetherian, as a specialization of the general-site theorem
`CategoryTheory.Sheaf.IsLocallyConstantIn.of_shortExact`. Together with
`CategoryTheory.Sheaf.containsZero_isFiniteLisse`, closure under isomorphisms, and closure under
cokernels and kernels (`CategoryTheory.Sheaf.isClosedUnderCokernels_isFiniteLisse`,
`CategoryTheory.Sheaf.isClosedUnderKernels_isFiniteLisse` in
`TauCeti.AlgebraicGeometry.Sites.Etale.FiniteLisse.Kernels`), finite lisse sheaves form a weak Serre
class in `Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ)`.

## Main results

* `CategoryTheory.Sheaf.isClosedUnderExtensions_isFiniteLisse`: finite lisse sheaves are closed
  under extensions over any left Noetherian ring `Λ`.
* `CategoryTheory.Sheaf.IsFiniteLisse.of_shortExact`: dot-notation form for extensions.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2.7.
* The Stacks Project, Section 59.64 and Section 59.71, Tag 03RZ.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Scheme

namespace CategoryTheory.Sheaf

section Closure

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- Over a left Noetherian ring `Λ`, finite lisse étale sheaves of `Λ`-modules are closed under
extensions. -/
instance isClosedUnderExtensions_isFiniteLisse [IsNoetherianRing Λ] :
    ObjectProperty.IsClosedUnderExtensions
      (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))) where
  prop_X₂_of_shortExact hT h₁ h₃ := IsLocallyConstantIn.of_shortExact hT h₁ h₃

end Closure

section DotNotation

variable {S : Scheme.{u}} {Λ : Type u} [Ring Λ]

/-- The middle term of a short exact sequence of étale sheaves of `Λ`-modules over a left
Noetherian ring `Λ` is finite lisse when both outer terms are finite lisse. -/
theorem IsFiniteLisse.of_shortExact [IsNoetherianRing Λ]
    {T : ShortComplex (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))} (hT : T.ShortExact)
    (h₁ : T.X₁.IsFiniteLisse) (h₃ : T.X₃.IsFiniteLisse) : T.X₂.IsFiniteLisse :=
  ObjectProperty.prop_X₂_of_shortExact
    (P := (IsFiniteLisse : ObjectProperty (Sheaf (smallEtaleTopology S) (ModuleCat.{u} Λ))))
    hT h₁ h₃

end DotNotation

end CategoryTheory.Sheaf
