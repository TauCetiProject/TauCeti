/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Group.PowerClassGroup.Basic

/-!
# Power classes of the integers

The `n`-th powers of the infinite cyclic group `Multiplicative ℤ` are the multiples of `n`, the
kernel of the reduction `ℤ → ℤ/n` (`TauCeti.powerSubgroup_multiplicative_int`). So its group of
`n`-th power classes is `ℤ/n` (`TauCeti.powerClassIntMulEquiv`), the class of `m` being `m mod n`.

## Main declarations

* `TauCeti.powerClassIntMulEquiv`: `Multiplicative ℤ ⧸ (Multiplicative ℤ)ⁿ ≃* Multiplicative (ℤ/n)`.
-/

public section

namespace TauCeti

variable (n : ℕ)

/-- The `n`-th powers of `Multiplicative ℤ` are the multiples of `n`, the kernel of the reduction
modulo `n`. -/
theorem powerSubgroup_multiplicative_int :
    powerSubgroup (Multiplicative ℤ) n = (Int.castAddHom (ZMod n)).toMultiplicative.ker := by
  ext m
  rw [mem_powerSubgroup_iff, MonoidHom.mem_ker, AddMonoidHom.toMultiplicative_apply_apply,
    ofAdd_eq_one, Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.toAdd, by rw [toAdd_pow, nsmul_eq_mul, mul_comm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨.ofAdd k, by rw [← ofAdd_toAdd m, hk, ← nsmul_eq_mul, ofAdd_nsmul]⟩

/-- **The `n`-th power classes of the integers** are the residues modulo `n`: the class of
`ofAdd m` is `ofAdd (m : ZMod n)` (`powerClassIntMulEquiv_mk`). -/
noncomputable def powerClassIntMulEquiv :
    powerClassQuotient (Multiplicative ℤ) n ≃* Multiplicative (ZMod n) :=
  QuotientGroup.liftEquiv _
    (fun x ↦ by
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
      exact ⟨.ofAdd k, hk⟩)
    (powerSubgroup_multiplicative_int n)

/-- `powerClassIntMulEquiv` sends the class of `ofAdd m` to `ofAdd (m : ZMod n)`. -/
@[simp]
theorem powerClassIntMulEquiv_mk (m : ℤ) :
    powerClassIntMulEquiv n (QuotientGroup.mk (.ofAdd m)) = .ofAdd (m : ZMod n) :=
  QuotientGroup.liftEquiv_mk _ _ _ _

end TauCeti
