/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoefficientReflection
import TauCeti.LinearAlgebra.RootSystem.Chamber

/-!
# Values of roots at a coweight

Let `P` be a root pairing with a base. The value of a root `β` at a coweight `x` is the combination
of the values of the simple roots, with the coefficients of `β`. At a fundamental coweight the
value of `β` is therefore one coefficient. Applied to `P.flip` and `b.flip` this gives the values of
a coroot at the weights.

## Main results

* `RootPairing.Base.sum_rootCoefficients_smul_root'_apply`: `⟨x, β⟩ = ∑ₖ cₖ ⟨x, αₖ⟩` for the
  coefficients `cₖ` of `β`.
* `RootPairing.Base.exists_root'_eq_rootCoefficients`: over a field, for each simple root `αᵢ` there
  is a coweight at which every root takes its coefficient of `αᵢ` as value.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.10.
-/

public section

namespace RootPairing.Base

/-- **The value of a root at a coweight is the combination of the values of the simple roots**, with
the coefficients of the root. -/
theorem sum_rootCoefficients_smul_root'_apply {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    (b : P.Base) (j : ι) (x : N) :
    ∑ k, b.rootCoefficients j k • P.root' k x = P.root' j x := by
  simp only [root', ← b.sum_rootCoefficients_smul_root j, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply]

/-- **A fundamental coweight reads off a root coefficient**: over a field of characteristic zero
there is, for each simple root `αᵢ`, a coweight at which the value of every root is its coefficient
of `αᵢ`. -/
theorem exists_root'_eq_rootCoefficients {ι K M N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
    (b : P.Base) (i : b.support) :
    ∃ x : N, ∀ j, P.root' j x = b.rootCoefficients j i := by
  classical
  obtain ⟨x, hx⟩ := b.exists_forall_root'_eq fun k ↦ if k = i then (1 : K) else 0
  refine ⟨x, fun j ↦ ?_⟩
  rw [← b.sum_rootCoefficients_smul_root'_apply j x, Finset.sum_eq_single i (fun k _ hk ↦ ?_)
    (by simp)]
  · rw [hx i i.property, ite_eq_left rfl, zsmul_one]
  · rw [hx k k.property, ite_eq_right (Subtype.coe_ne_coe.mpr hk), smul_zero]

end RootPairing.Base
