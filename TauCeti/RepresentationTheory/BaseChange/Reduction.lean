/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.BaseChange.BalancedExtension

/-!
# Flatness of reduced representations

The comparison `Representation.baseChangeReduceModIdealEquiv` identifies the action on
`V / IV` with scalar extension to `R / I`. By `Representation.flat_asModule_baseChange`,
flatness over the monoid algebra of a commutative monoid passes to the quotient over
`(R / I)[G]` even when the coefficient map is not flat.
-/

public section

open scoped MonoidAlgebra

namespace Representation

variable {R G V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable [CommMonoid G] (ρ : Representation R G V) [Module.Flat R[G] ρ.asModule]

/-- If `V` is flat over `R[G]`, then `V / IV` is flat over `(R / I)[G]`. -/
theorem flat_asModule_reduceModIdeal (I : Ideal R) :
    Module.Flat (MonoidAlgebra (R ⧸ I) G) (ρ.reduceModIdeal I).asModule :=
  (Module.Flat.equiv_iff (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (ρ.baseChangeReduceModIdealEquiv I))).mp (ρ.flat_asModule_baseChange _)

end Representation
