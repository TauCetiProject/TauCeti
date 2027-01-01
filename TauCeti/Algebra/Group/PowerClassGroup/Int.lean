/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Inclusion
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

/-!
# Power classes of the integers

The `n`-th powers of the infinite cyclic group `Multiplicative ℤ` are the multiples of `n`, the
kernel of the reduction `ℤ ↠ ℤ/n` (`TauCeti.powerSubgroup_multiplicative_int`). So its group of
`n`-th power classes is `ℤ/n` (`TauCeti.powerClassIntMulEquiv`), the class of `m` being `m mod n`.

The reduction is `TauCeti.RootsOfUnityGroup.toMultiplicativeZMod`, whose kernel is identified with
the multiples of `n` by `TauCeti.RootsOfUnityGroup.ker_toMultiplicativeZMod_eq_range`.

## Main declarations

* `TauCeti.powerClassIntMulEquiv`: `Multiplicative ℤ ⧸ (Multiplicative ℤ)ⁿ ≃* Multiplicative (ℤ/n)`.
-/

public section

namespace TauCeti

open RootsOfUnityGroup

variable (n : ℕ)

/-- The `n`-th powers of `Multiplicative ℤ` are the multiples of `n`, the kernel of the reduction
modulo `n`. -/
theorem powerSubgroup_multiplicative_int :
    powerSubgroup (Multiplicative ℤ) n = (toMultiplicativeZMod n).ker := by
  rw [powerSubgroup_eq_range_powMonoidHom, ker_toMultiplicativeZMod_eq_range]

/-- **The `n`-th power classes of the integers** are the residues modulo `n`: the class of
`ofAdd m` is `ofAdd (m : ZMod n)` (`powerClassIntMulEquiv_mk`). -/
noncomputable def powerClassIntMulEquiv :
    powerClassQuotient (Multiplicative ℤ) n ≃* Multiplicative (ZMod n) :=
  QuotientGroup.liftEquiv _ (toMultiplicativeZMod_surjective n) (powerSubgroup_multiplicative_int n)

/-- `powerClassIntMulEquiv` sends the class of `ofAdd m` to `ofAdd (m : ZMod n)`. -/
@[simp]
theorem powerClassIntMulEquiv_mk (m : ℤ) :
    powerClassIntMulEquiv n (QuotientGroup.mk (.ofAdd m)) = .ofAdd (m : ZMod n) := by
  rw [powerClassIntMulEquiv, QuotientGroup.liftEquiv_mk, toMultiplicativeZMod_ofAdd]

end TauCeti
