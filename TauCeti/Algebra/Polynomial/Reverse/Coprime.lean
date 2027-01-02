/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Prime.Lemmas
import TauCeti.Algebra.Polynomial.Reverse.Involution

/-!
# Relative primality of reversed polynomials

Reversing can discard powers of `X`, but cannot introduce a common nonunit factor.
This lets a coprime factorization over a field be used in reciprocal coordinates.
-/

public section

open Polynomial

/-- Relatively prime polynomials have relatively prime reverses, even if one has zero
constant term. The multiplicative involution `Polynomial.mirrorMulEquiv` retains the powers of `X`
discarded by reversal. This mirror argument generalises the field case in
@jizhi-de-jichi's [PR #46711](https://github.com/TauCetiProject/TauCeti/pull/46711). -/
theorem IsRelPrime.reverse {R : Type*} [Semiring R] [NoZeroDivisors R] {p q : R[X]}
    (h : IsRelPrime p q) : IsRelPrime p.reverse q.reverse := by
  have hm : IsRelPrime p.mirror q.mirror := by
    apply IsRelPrime.of_map (mirrorMulEquiv R)
    simpa only [mirrorMulEquiv_apply, mirror_mirror] using h
  rw [mirror, mirror] at hm
  exact fun _ hp hq ↦ hm (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)
