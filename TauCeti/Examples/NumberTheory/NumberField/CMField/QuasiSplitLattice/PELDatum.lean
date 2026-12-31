/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PELDatum.Rational
public import TauCeti.NumberTheory.NumberField.CMField.QuasiSplitLattice.PELDatum

/-!
# The PEL datum of a unitary similitude datum: examples

For a CM field `F` and `n ≥ 1`, the field `F` acts faithfully on `F^(2n)`, so the integral PEL datum
of a unitary similitude datum determines a rational PEL datum, whose pairing is the alternating form
`(x, y) = tr_{F/ℚ} ⟨x, y⟩`.
-/

public section

open TauCeti

example {F : Type*} [Field F] [NumberField F] [NumberField.IsCMField F] {n : ℕ} [NeZero n]
    (D : UnitarySimilitudeDatum F n) :
    (D.pelDatum.toRational inferInstance).pairing = quasiSplitPairing F n := by
  simp
