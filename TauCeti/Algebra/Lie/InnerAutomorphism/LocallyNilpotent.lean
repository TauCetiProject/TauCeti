/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InnerAutomorphism
public import TauCeti.LinearAlgebra.End.Exp

/-!
# Inner automorphisms as exponentials of locally nilpotent operators

For an element `x` of a Lie algebra over `ℚ` with `ad x` locally nilpotent, the inner automorphism
`exp (ad x)` (`TauCeti.expAd`) is the exponential `Module.End.locallyNilpotentExp` of the operator
`ad x`.

## Main results

* `TauCeti.expAd_apply_eq_locallyNilpotentExp`: the two exponentials agree.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module.End

/-- If `ad x` is locally nilpotent, the inner automorphism `exp (ad x)` is the exponential of the
locally nilpotent operator `ad x`. -/
theorem expAd_apply_eq_locallyNilpotentExp {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra ℚ L] (x : L) (hx : ∀ y, ∃ k, (ad K L x ^ k) y = 0) (y : L) :
    expAd x hx y = locallyNilpotentExp (toEnd K L L x) hx y := by
  obtain ⟨k, hk⟩ := hx y
  exact (expAd_apply_eq_sum hx hk).trans
    (locallyNilpotentExp_apply_eq_sum (toEnd K L L x) hx hk).symm

end TauCeti
