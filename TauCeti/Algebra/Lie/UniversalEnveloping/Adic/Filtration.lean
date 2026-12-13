/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.UniversalEnveloping
public import TauCeti.RingTheory.FilteredAlgebra.Basic
public import TauCeti.RingTheory.Ideal.Extended

/-!
# Scalar-adic filtration of an enveloping algebra

For an ideal `I` of the scalar ring, `I.envelopingAdicFiltration L` filters the universal
enveloping algebra by powers of the extended scalar ideal. The PBW coordinate descriptions
of its finite quotients are in `TauCeti.Algebra.Lie.UniversalEnveloping.Adic.PBW`.
-/

public section

namespace Ideal

universe u v

variable {R : Type u} [CommRing R] (I : Ideal R) (L : Type v)
  [LieRing L] [LieAlgebra R L]

/-- The scalar-adic filtration of the enveloping algebra, by powers of the central
extended scalar ideal. -/
abbrev envelopingAdicFiltration : TauCeti.AlgFiltration (UniversalEnvelopingAlgebra R L) :=
  (I.map (algebraMap R (UniversalEnvelopingAlgebra R L))).algFiltration

end Ideal
