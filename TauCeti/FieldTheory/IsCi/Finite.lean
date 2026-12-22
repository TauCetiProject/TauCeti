/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IsCi.Basic
import Mathlib.FieldTheory.ChevalleyWarning
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Finite fields are `C₁`

By the Chevalley–Warning theorem, the number of zeros of a polynomial of total degree less than
the number of variables over a finite field is divisible by the characteristic. A homogeneous
polynomial of positive degree vanishes at the origin, so when its degree is less than the number
of variables it has a nonzero zero: every finite field is `C₁`. This is the base case of the
Tsen–Lang theorem in positive characteristic.

## Main results

* `TauCeti.isCi_one_of_finite`: every finite field is `C₁`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  §97.
-/

public section

open MvPolynomial

namespace TauCeti

variable (K : Type*) [Field K] [Finite K]

/-- **Finite fields are `C₁`** (Chevalley–Warning): a homogeneous polynomial of positive degree
`d` in `N > d` variables over a finite field has a nonzero zero. -/
theorem isCi_one_of_finite : IsCi 1 K := by
  classical
  refine isCi_iff.mpr fun N d f hd hf hN ↦ ?_
  have := Fintype.ofFinite K
  have hp := (CharP.char_is_prime K (ringChar K)).two_le
  have hdvd := char_dvd_card_solutions (K := K) (ringChar K)
    (f := f) (hf.totalDegree_le.trans_lt (by simpa using hN))
  -- The origin is a zero, so the zero set has at least `ringChar K ≥ 2` elements.
  let z : {x : Fin N → K // eval x f = 0} := ⟨0, by
    rw [eval_zero]
    exact hf.constantCoeff_eq_zero hd.ne'⟩
  have hcard : 1 < Fintype.card {x : Fin N → K // eval x f = 0} :=
    hp.trans (Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨z⟩) hdvd)
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hcard z
  exact ⟨x, fun h ↦ hx (Subtype.ext h), x.property⟩

end TauCeti
