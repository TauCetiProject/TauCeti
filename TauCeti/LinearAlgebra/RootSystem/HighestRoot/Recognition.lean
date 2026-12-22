/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Short
import TauCeti.LinearAlgebra.RootSystem.Reduced

/-!
# Recognizing the highest root, the highest short root and the lacing number

In an explicit root system the highest root is found by comparing the values of one linear form:
a form equal to `1` on every simple root computes heights, and the highest root is the only root of
largest height. Applied to the flipped pairing this recognizes the highest short root by a form on
the coroots. The lacing number is then the ratio of two Cartan integers.

## Main results

* `RootPairing.Base.highestRoot_eq_of_forall_apply_le`
* `RootPairing.Base.highestShortRoot_eq_of_forall_apply_le`
* `RootPairing.Base.lacingNumber_eq_of_pairingIn_eq_mul`
-/

public section

namespace RootPairing.Base

variable {ι R M N : Type*} [Finite ι] [Nonempty ι] [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {b : P.Base}

/-- **Recognizing the highest root**: let `P` be a finite, reduced, irreducible, crystallographic
root pairing over a linearly ordered commutative ring, and `f` a linear form equal to `1` on every
simple root. If `f` takes its largest value on the roots at `αⱼ`, then `αⱼ` is the highest root. -/
theorem highestRoot_eq_of_forall_apply_le {j : ι} (f : M →ₗ[R] R)
    (hf : ∀ i ∈ b.support, f (P.root i) = 1) (hj : ∀ i, f (P.root i) ≤ f (P.root j)) :
    b.highestRoot = j := by
  by_contra h
  have h1 := hj b.highestRoot
  simp only [b.apply_root_eq_height_zsmul f hf, zsmul_one, Int.cast_le] at h1
  exact h1.not_gt (b.height_lt_height_highestRoot (Ne.symm h))

/-- **Recognizing the highest short root**: let `P` be a finite, reduced, irreducible,
crystallographic root pairing over a linearly ordered commutative ring, and `f` a linear form equal
to `1` on every simple coroot. If `f` takes its largest value on the coroots at `αⱼ^∨`, then `αⱼ`
is the highest short root. -/
theorem highestShortRoot_eq_of_forall_apply_le {j : ι} (f : N →ₗ[R] R)
    (hf : ∀ i ∈ b.support, f (P.coroot i) = 1) (hj : ∀ i, f (P.coroot i) ≤ f (P.coroot j)) :
    b.highestShortRoot = j := by
  have := P.flip_isReduced
  rw [highestShortRoot_def]
  exact highestRoot_eq_of_forall_apply_le f (by simpa using hf) (by simpa using hj)

omit [LinearOrder R] [IsStrictOrderedRing R] [P.IsReduced] [P.IsIrreducible] in
/-- **The lacing number as a ratio of Cartan integers**: let `P` be a finite crystallographic root
pairing over a commutative ring of characteristic zero, with highest root `θ` and highest short root
`θ_s`. If `⟨θ, θ_s^∨⟩ = m ⟨θ_s, θ^∨⟩` and `⟨θ_s, θ^∨⟩ ≠ 0`, then the lacing number is `m`. -/
theorem lacingNumber_eq_of_pairingIn_eq_mul [Fintype ι] [CharZero R] {m : ℤ}
    (h0 : P.pairingIn ℤ b.highestShortRoot b.highestRoot ≠ 0)
    (h : P.pairingIn ℤ b.highestRoot b.highestShortRoot =
      m * P.pairingIn ℤ b.highestShortRoot b.highestRoot) :
    b.lacingNumber = m := by
  have key := (P.posRootForm ℤ).pairingIn_mul_eq_pairingIn_mul_swap b.highestRoot
    b.highestShortRoot
  rw [h, mul_comm m, mul_assoc, mul_right_inj' h0] at key
  rw [lacingNumber_def, key, Int.mul_ediv_cancel _
    ((P.posRootForm ℤ).rootLength_pos b.highestShortRoot).ne']

end RootPairing.Base
