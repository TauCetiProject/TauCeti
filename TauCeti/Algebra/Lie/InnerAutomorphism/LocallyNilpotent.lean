/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InnerAutomorphism

/-!
# Inner automorphisms as exponentials of locally nilpotent operators

For an element `x` of a Lie algebra over `ℚ` with `ad x` locally nilpotent, the inner automorphism
`exp (ad x)` (`TauCeti.expAd`) is the exponential `Module.End.locallyNilpotentExp` of the operator
`ad x`.

## Main results

* `TauCeti.expAd_apply_eq_locallyNilpotentExp`: the two exponentials agree.
* `TauCeti.locallyNilpotentExp_toEnd_apply_lie`: the exponential on a module intertwines
  its action with the action twisted by the adjoint exponential.
-/

public section

namespace TauCeti

open LieAlgebra Module.End

/-- If `ad x` is locally nilpotent, the inner automorphism `exp (ad x)` is the exponential of the
locally nilpotent operator `ad x`. -/
theorem expAd_apply_eq_locallyNilpotentExp {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra ℚ L] (x : L) (hx : ∀ y, ∃ k, (ad K L x ^ k) y = 0) (y : L) :
    expAd x hx y = locallyNilpotentExp (ad K L x) hx y := by
  obtain ⟨k, hk⟩ := hx y
  exact (expAd_apply_eq_sum hx hk).trans
    (locallyNilpotentExp_apply_eq_sum (ad K L x) hx hk).symm

/-- If `x` acts locally nilpotently on a Lie algebra and a module, exponentiating its action on
the module intertwines the original action and the action twisted by `exp (ad x)`. -/
theorem locallyNilpotentExp_toEnd_apply_lie {K L M : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra ℚ L] [AddCommGroup M] [Module K M] [Module ℚ M]
    [LieRingModule L M] [LieModule K L M] {x : L}
    (hx : ∀ y, ∃ n, (ad K L x ^ n) y = 0)
    (hM : ∀ m, ∃ n, (LieModule.toEnd K L M x ^ n) m = 0) (y : L) (m : M) :
    locallyNilpotentExp (LieModule.toEnd K L M x) hM ⁅y, m⁆ =
      ⁅expAd x hx y, locallyNilpotentExp (LieModule.toEnd K L M x) hM m⁆ := by
  rw [expAd_apply_eq_locallyNilpotentExp]
  have h := (LieRingModule.toEnd L M).locallyNilpotentExp_biadditive_of_leibniz
    (by
      intro z v
      simp only [LieRingModule.toEnd_apply_apply, LieModule.toEnd_apply_apply, LieAlgebra.ad_apply]
      exact (leibniz_lie x z v).trans (add_comm _ _)) hx hM hM y m
  simpa only [LieRingModule.toEnd_apply_apply] using h

end TauCeti
