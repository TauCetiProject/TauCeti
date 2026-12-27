/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.MulCastHom

/-!
# Multiplication by `k` from `(ℤ/mℤ)²` to `(ℤ/nℤ)²`

For `n = m * k`, multiplication by `k` on both coordinates is a homomorphism `(ℤ/mℤ)² → (ℤ/nℤ)²`.
For `k ≠ 0` it is injective, and for `m ≠ 0` its image consists of the elements killed by `m`. The
groups are written multiplicatively, as `Multiplicative (ZMod m × ZMod m)`, as for the homomorphisms
out of them in `TauCeti.zmodProdMonoidHomEquiv`.

## Main definitions

* `TauCeti.zmodProdMulCastHom k h`: multiplication by `k`, as a homomorphism from `(ℤ/mℤ)²` to
  `(ℤ/nℤ)²` for `h : m * k = n`.

## Main results

* `TauCeti.zmodProdMulCastHom_injective`: multiplication by `k ≠ 0` is injective.
* `TauCeti.zmodProdMulCastHom_ofAdd_intCast`: on classes of integers it is the `k`-th multiple.
* `TauCeti.zmodProdMulCastHom_comp_zmodProdMulCastHom`: two successive multiplications compose to
  one.
* `TauCeti.mem_range_zmodProdMulCastHom_iff`: for `m ≠ 0`, the image is the `m`-torsion.
-/

public section

namespace TauCeti

variable {m n k : ℕ} (h : m * k = n)

variable (k) in
/-- **Multiplication by `k`** as a homomorphism `(ℤ/mℤ)² → (ℤ/nℤ)²`, for `m * k = n`: the map
`ZMod.mulCastHom` on both coordinates. -/
def zmodProdMulCastHom : Multiplicative (ZMod m × ZMod m) →* Multiplicative (ZMod n × ZMod n) :=
  AddMonoidHom.toMultiplicative ((ZMod.mulCastHom k h).prodMap (ZMod.mulCastHom k h))

/-- Multiplication by `k` sends `(x, y)` to `(k x, k y)`. -/
@[simp]
theorem zmodProdMulCastHom_ofAdd (x y : ZMod m) :
    zmodProdMulCastHom k h (.ofAdd (x, y)) =
      .ofAdd (ZMod.mulCastHom k h x, ZMod.mulCastHom k h y) :=
  (rfl)

/-- On the classes of integers `a` and `b`, multiplication by `k` is the `k`-th multiple of the
classes modulo `n`. -/
theorem zmodProdMulCastHom_ofAdd_intCast (a b : ℤ) :
    zmodProdMulCastHom k h (.ofAdd ((a : ZMod m), (b : ZMod m))) =
      .ofAdd ((a : ZMod n), (b : ZMod n)) ^ k := by
  simp [← ofAdd_nsmul, mul_comm]

/-- Multiplication by `k` sends `(1, 0)` to the `k`-th multiple of `(1, 0)`. -/
theorem zmodProdMulCastHom_ofAdd_one_zero :
    zmodProdMulCastHom k h (.ofAdd (1, 0)) = .ofAdd (1, 0) ^ k := by
  exact_mod_cast zmodProdMulCastHom_ofAdd_intCast h 1 0

/-- Multiplication by `k` sends `(0, 1)` to the `k`-th multiple of `(0, 1)`. -/
theorem zmodProdMulCastHom_ofAdd_zero_one :
    zmodProdMulCastHom k h (.ofAdd (0, 1)) = .ofAdd (0, 1) ^ k := by
  exact_mod_cast zmodProdMulCastHom_ofAdd_intCast h 0 1

/-- Multiplication by `k ≠ 0` embeds `(ℤ/mℤ)²` into `(ℤ/nℤ)²`. -/
theorem zmodProdMulCastHom_injective (hk : k ≠ 0) :
    Function.Injective (zmodProdMulCastHom k h) := by
  rw [zmodProdMulCastHom, AddMonoidHom.coe_toMultiplicative, AddMonoidHom.coe_prodMap]
  exact Multiplicative.ofAdd.injective.comp
    (((ZMod.mulCastHom_injective k h hk).prodMap (ZMod.mulCastHom_injective k h hk)).comp
      Multiplicative.toAdd.injective)

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem zmodProdMulCastHom_one : zmodProdMulCastHom 1 (mul_one m) = MonoidHom.id _ :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp

/-- Multiplication by `k` and then by `k'` is multiplication by `k * k'`. -/
theorem zmodProdMulCastHom_comp_zmodProdMulCastHom {n' k' : ℕ} (h' : n * k' = n')
    (h'' : m * (k * k') = n') :
    (zmodProdMulCastHom k' h').comp (zmodProdMulCastHom k h) = zmodProdMulCastHom (k * k') h'' :=
  MonoidHom.ext fun x ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    simp only [MonoidHom.comp_apply, zmodProdMulCastHom_ofAdd,
      ZMod.mulCastHom_mulCastHom k h k' h' h'']

/-- For `n = m * k` with `m ≠ 0`, the elements of `(ℤ/nℤ)²` killed by `m` are the multiples of
`k`. -/
theorem mem_range_zmodProdMulCastHom_iff (hm : m ≠ 0) {z : Multiplicative (ZMod n × ZMod n)} :
    z ∈ (zmodProdMulCastHom k h).range ↔ z ^ m = 1 := by
  have key (y : ZMod n) : (∃ x, ZMod.mulCastHom k h x = y) ↔ m • y = 0 := by
    rw [nsmul_eq_mul, ZMod.natCast_mul_eq_zero_iff k h hm]
    exact (ZMod.exact_mulCastHom_castHom k h y).symm
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective z
  rw [← ofAdd_nsmul, ofAdd_eq_one, Prod.smul_mk, Prod.mk_eq_zero, ← key, ← key]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective x
    rw [zmodProdMulCastHom_ofAdd, Multiplicative.ofAdd.injective.eq_iff, Prod.mk.injEq] at hx
    exact ⟨⟨x, hx.1⟩, ⟨y, hx.2⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    exact ⟨.ofAdd (x, y), zmodProdMulCastHom_ofAdd h x y⟩

end TauCeti
