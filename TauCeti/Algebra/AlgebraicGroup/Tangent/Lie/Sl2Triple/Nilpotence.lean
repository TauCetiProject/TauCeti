/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.InvariantDerivation
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.RepresentationTheory.Lie.AdNilpotent

/-!
# Nilpotence of the nilpositive element of an `sl₂` triple

Let `G = Spec H` be an affine monoid over a field of characteristic zero, and let `(h, e, f)` be an
`sl₂` triple in `Lie(G)`. As `⁅h, e⁆ = 2 • e`, the element `e` acts nilpotently on every
finite-dimensional representation of `G`. Hence its left-invariant derivation of `H` is locally
nilpotent, and `e` has an exponential in `G(k)`. By symmetry both statements also hold for `f`. The
Lie algebra need not be finite-dimensional.

## Main results

* `IsSl2Triple.isNilpotent_differential_e`: `e` acts nilpotently on every finite-dimensional
  representation.
* `IsSl2Triple.exists_iterate_leftInvariantDerivation_e_eq_zero`: the left-invariant derivation of
  `e` is locally nilpotent.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 14.
-/

public section

open TauCeti

namespace IsSl2Triple

variable {k H : Type*} [Field k] [CharZero k] [CommRing H] [Bialgebra k H]
  {h e f : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- The nilpositive element of an `sl₂` triple in the Lie algebra of an affine monoid acts
nilpotently on every finite-dimensional representation. -/
theorem isNilpotent_differential_e {M : Type*} [AddCommGroup M] [Module k M] [Module.Finite k M]
    [Comodule k H M] (t : IsSl2Triple h e f) :
    IsNilpotent (Comodule.differential (R := k) (H := H) (M := M) e) :=
  isNilpotent_apply_of_lie_eq_smul (two_ne_zero (α := k)) (t.lie_h_e_smul k)

/-- The nilpositive element of an `sl₂` triple in the Lie algebra of an affine monoid has a locally
nilpotent left-invariant derivation. -/
theorem exists_iterate_leftInvariantDerivation_e_eq_zero (t : IsSl2Triple h e f) (x : H) :
    ∃ n, (Bialgebra.leftInvariantDerivation e)^[n] x = 0 := by
  refine Bialgebra.exists_iterate_leftInvariantDerivation_eq_zero_of_forall_isNilpotent
    (fun N hN ↦ ?_) x
  have : Module.Finite k N := hN
  exact t.isNilpotent_differential_e

end IsSl2Triple
