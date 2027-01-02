/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Int.Order.Units
import TauCeti.Algebra.Ring.Int.Units

/-!
# Characters with values in the signs

A character `σ : G → ℤˣ = {±1}` is its own inverse. It is nontrivial exactly when it takes the value
`-1`, and it is trivial on squares.

## Main definitions

* `MonoidHom.kerMulSelf`: the square `s * s` as an element of the kernel of a character to `ℤˣ`.

## Main results

* `MonoidHom.intUnits_mul_self`: `σ * σ = 1`.
* `MonoidHom.intUnits_ne_one_iff`: `σ ≠ 1` exactly when `σ x = -1` for some `x`.
* `MonoidHom.intUnits_eq_of_mker_eq`: the kernel determines a homomorphism to `ℤˣ`.
* `MulEquiv.subsingleton_intUnits`: there is at most one multiplicative equivalence onto `ℤˣ`.
-/

public section

/-- A character with values in the signs `ℤˣ = {±1}` squares to the trivial character. -/
@[simp] theorem MonoidHom.intUnits_mul_self {G : Type*} [MulOneClass G] (σ : G →* ℤˣ) :
    σ * σ = 1 :=
  MonoidHom.ext fun x => Int.units_mul_self (σ x)

/-- A character with values in the signs is nontrivial exactly when it takes the value `-1`. -/
theorem MonoidHom.intUnits_ne_one_iff {G : Type*} [MulOneClass G] {σ : G →* ℤˣ} :
    σ ≠ 1 ↔ ∃ x, σ x = -1 := by
  simp [DFunLike.ne_iff, Int.units_ne_iff_eq_neg]

/-- For a homomorphism `χ` to `{±1}`, the square `s * s` as an element of the kernel. -/
def MonoidHom.kerMulSelf {G : Type*} [Group G] (χ : G →* ℤˣ) (s : G) : χ.ker :=
  ⟨s * s, by rw [MonoidHom.mem_ker, map_mul, Int.units_mul_self]⟩

@[simp]
theorem MonoidHom.coe_kerMulSelf {G : Type*} [Group G] (χ : G →* ℤˣ) (s : G) :
    (χ.kerMulSelf s : G) = s * s :=
  (rfl)

/-- Two homomorphisms to the signs with the same kernel agree. -/
theorem MonoidHom.intUnits_eq_of_mker_eq {G : Type*} [MulOneClass G] {f g : G →* ℤˣ}
    (h : MonoidHom.mker f = MonoidHom.mker g) : f = g := by
  ext x : 1
  rw [← Int.units_eq_one_iff_eq_one_iff_eq, ← MonoidHom.mem_mker, ← MonoidHom.mem_mker, h]

/-- There is at most one multiplicative equivalence onto the signs. -/
instance MulEquiv.subsingleton_intUnits {G : Type*} [Mul G] : Subsingleton (G ≃* ℤˣ) where
  allEq e e' := by
    ext x : 1
    have h (f : G ≃* ℤˣ) : x * x = x ↔ f x = 1 := by
      rw [← f.injective.eq_iff, map_mul, mul_eq_left]
    exact Int.units_eq_one_iff_eq_one_iff_eq.mp ((h e).symm.trans (h e'))
