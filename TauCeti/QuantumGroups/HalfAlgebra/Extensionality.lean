/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Basic

/-!
# Extensionality for Lusztig's form

Lusztig's form on the half algebra is nondegenerate, so an element of the half algebra is determined
by its pairings with all elements.

## Main results

* `TauCeti.half_ext_halfPairing`: two elements with the same pairing with every element are equal.
-/

public section

namespace TauCeti

variable {R I : Type*} [CommRing R] [DecidableEq I]
variable (χ : I → I → R) (hχ : ∀ i j, χ i j = χ j i)

/-- Two elements of the half algebra are equal if they have the same pairing with every element. -/
theorem half_ext_halfPairing {x y : Half χ hχ}
    (h : ∀ z, halfPairing χ hχ z x = halfPairing χ hχ z y) : x = y :=
  (halfPairing_nondegenerate χ hχ).2.flip_injective (LinearMap.ext h)

end TauCeti
