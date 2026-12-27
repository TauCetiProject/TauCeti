/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Faithful scalars and nonzero numerals in an algebraic closure

If a ring `R` acts faithfully on a field `K`, it also acts faithfully on the algebraic closure
`AlgebraicClosure K`, since `K` embeds in it. In particular an integral domain `R` embeds in an
algebraic closure of its field of fractions, which is the usual way to pass from `R` to an
algebraically closed field. Likewise a natural number invertible in `K` stays invertible in
`AlgebraicClosure K`, so that constructions over `AlgebraicClosure K` requiring `NeZero (n : _)`,
such as the `n`-th roots of unity or the `n`-torsion of an elliptic curve, apply.

## Main results

* `AlgebraicClosure.instFaithfulSMul`: `R` acts faithfully on `AlgebraicClosure K` when it acts
  faithfully on `K`.
* `AlgebraicClosure.instNeZeroNatCast`: `(n : AlgebraicClosure K) ≠ 0` when `(n : K) ≠ 0`.
-/

public section

namespace AlgebraicClosure

/-- A faithful action on a field `K` stays faithful on its algebraic closure. -/
instance instFaithfulSMul {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K] :
    FaithfulSMul R (AlgebraicClosure K) :=
  FaithfulSMul.trans R K _

/-- A natural number nonzero in a field `K` is nonzero in its algebraic closure. -/
instance instNeZeroNatCast {K : Type*} [Field K] (n : ℕ) [NeZero (n : K)] :
    NeZero (n : AlgebraicClosure K) :=
  NeZero.nat_of_injective (algebraMap K (AlgebraicClosure K)).injective

end AlgebraicClosure
