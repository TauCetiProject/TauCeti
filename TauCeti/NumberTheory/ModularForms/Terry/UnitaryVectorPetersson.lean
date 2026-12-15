/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Pairing

/-!
# Petersson pairings for unitary vector-valued cusp forms

This file implements the all-cusp Petersson pairing for an actual vector-valued automorphic
function.  Its roadmap source is
`TauCetiRoadmap/VectorValuedModularFunctions/README.md`, accepted in roadmap PR 4974; the
accepted-files packet has SHA-256
`74215b68e69d4dc5ccc2172c43e18b66d65cb5f6020813b88fc2dcd95ec048db`.

The representation is not assumed to have finite image.  Instead, the input is the invariant
positive-definite Hermitian form that is needed by the analytic argument.  The cusp condition is
stated for the weight-only slash: the representation is deliberately not applied a second time
at a cusp.  This makes the central-compatibility argument depend only on the actual value span.

The scalar-valued comparison later in the file uses the existing unnormalised pairing
`CuspForm.peterssonInnerCosets`; no volume normalisation is inserted here.
-/
