/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.UnitaryVectorPetersson.Pairing

/-!
# Petersson pairings for unitary vector-valued cusp forms

This umbrella imports the all-cusp Petersson pairing constructed in the component modules for
actual vector-valued automorphic functions. Its roadmap context is
`TauCetiRoadmap/VectorValuedModularFunctions/README.md` (roadmap PR 4974).

The representation is not assumed to have finite image.  Instead, the input is the invariant
positive-definite Hermitian form that is needed by the analytic argument.  The cusp condition is
stated for the weight-only slash: the representation is deliberately not applied a second time
at a cusp.  This makes the central-compatibility argument depend only on the actual value span.

The scalar-valued comparison in `Pairing` uses the existing unnormalised pairing
`CuspForm.peterssonInnerCosets`; no volume normalisation is inserted here.
-/
