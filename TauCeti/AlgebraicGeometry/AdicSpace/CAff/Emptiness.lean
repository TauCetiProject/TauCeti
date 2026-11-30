/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.CAff.Basic

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness

/-!
# Emptiness of the adic spectrum in `CAff`

This file records the spectral emptiness criterion for complete Hausdorff Huber pairs `X : CAff`:
`Spa(X)` is empty if and only if `X.ring` is trivial (`CAff.isEmpty_spa_iff`).

## Main results

* `TauCeti.CAff.isEmpty_spa_iff`: `IsEmpty (spa.obj (op X)) ↔ Subsingleton X.ring`
  (Wedhorn Proposition 7.52 in `CAff`).

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Proposition 7.52.
-/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CAff

/-- **Wedhorn Proposition 7.52 in `CAff`**: the adic spectrum of a complete Hausdorff Huber pair
`X : CAff` is empty if and only if `X.ring` is trivial. -/
theorem isEmpty_spa_iff (X : CAff.{u}) :
    IsEmpty (spa.obj (op X)) ↔ Subsingleton X.ring := by
  rw [spa_obj, Set.isEmpty_coe_sort,
    ValuationSpectrum.spa_eq_empty_iff_subsingleton X.pair.plus X.pair.isRingOfIntegralElements]

end TauCeti.CAff

end
