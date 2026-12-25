/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Laurent polynomial rings over Noetherian rings

The Laurent polynomial ring `R[T;T⁻¹]` over a commutative Noetherian ring `R` is Noetherian, as a
localization of `R[X]`.
-/

public section

open Polynomial

namespace LaurentPolynomial

instance {R : Type*} [CommRing R] [IsNoetherianRing R] : IsNoetherianRing R[T;T⁻¹] :=
  IsLocalization.isNoetherianRing (Submonoid.powers (X : R[X])) _ inferInstance

end LaurentPolynomial
