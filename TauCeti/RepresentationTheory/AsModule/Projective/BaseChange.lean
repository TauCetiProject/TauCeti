/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.BaseChange.BalancedExtension

/-!
# Extension of scalars preserves projective representations

Let `ρ` be a representation of a monoid `G` over a commutative ring `A`, and let `L` be a
commutative `A`-algebra. If the `A[G]`-module of `ρ` is projective, then so is the `L[G]`-module of
`L ⊗[A] ρ`. Indeed the latter is the extension of scalars of the former along `A[G] → L[G]`
(`TauCeti.balancedExtensionMonoidAlgebraEquiv`).

## Main results

* `Representation.moduleProjective_asModule_baseChange`: the `L[G]`-module of `L ⊗[A] ρ` is
  projective if the `A[G]`-module of `ρ` is.
-/

public section

open scoped MonoidAlgebra TensorProduct

namespace Representation

variable {A G : Type*} [CommRing A] [Monoid G] (L : Type*) [CommRing L] [Algebra A L]

variable {V : Type*} [AddCommGroup V] [Module A V] (ρ : Representation A G V)

/-- **Extension of scalars preserves projectivity.** If the `A[G]`-module of `ρ` is projective, then
so is the `L[G]`-module of `L ⊗[A] ρ`. -/
instance moduleProjective_asModule_baseChange [Module.Projective A[G] ρ.asModule] :
    Module.Projective L[G] (baseChange L ρ).asModule :=
  .of_equiv <| (TauCeti.balancedExtensionMonoidAlgebraEquiv L (M := ρ.asModule)).trans <|
    TauCeti.Representation.asModuleLinearEquivOfEquiv <|
      (TauCeti.Representation.equivOfAsModuleLinearEquiv
        (TauCeti.Representation.ofModule'AsModuleEquiv ρ.asModule)).baseChange L

end Representation
