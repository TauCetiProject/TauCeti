/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
import TauCeti.Algebra.Algebra.NatCast

/-!
# Rational scalar actions

Every module over `ℚ` is a module over `ℚ≥0` by restriction of scalars along
`algebraMap ℚ≥0 ℚ`. This is deliberately not a global instance: Mathlib already builds
`Module ℚ≥0 R` from `DivisionSemiring R`, so a second global path would put two structures on
types such as `ℚ` itself; they agree by `subsingleton_nnrat_module`, but not definitionally.

Consumers activate it where they need it with
`attribute [local instance] TauCeti.moduleNNRat`. The typical use is to obtain Mathlib's
`BinomialRing` instance — which is stated for a `Module ℚ≥0` — on a possibly noncommutative
`ℚ`-algebra such as a universal enveloping algebra, so that `Ring.choose` elaborates there.

Over a semiring that is a `ℚ`-module, scaling by `(n : ℚ)⁻¹` undoes multiplication by a nonzero
natural number `n`. More generally, in a module over any division ring `K`, multiplication by an
integer `n` undoes scaling by `(n : K)⁻¹` when `(n : K) ≠ 0`, and multiplication by a nonzero
integer is bijective when `K` has characteristic zero.

## Main definitions

* `TauCeti.moduleNNRat`: the `ℚ≥0`-module structure on a `ℚ`-module.

## Main statements

* `TauCeti.inv_natCast_smul_nsmul`: `(n : ℚ)⁻¹ • (n • x) = x` for `n ≠ 0`.
* `TauCeti.inv_natCast_smul_natCast_mul`: `(n : ℚ)⁻¹ • (n * x) = x` for `n ≠ 0`.
* `TauCeti.inv_natCast_mul_smul_nsmul`: `((n * m : ℕ) : ℚ)⁻¹ • (n • x) = (m : ℚ)⁻¹ • x` for `n ≠ 0`.
* `TauCeti.zsmul_inv_intCast_smul`: `n • ((n : K)⁻¹ • x) = x` in a module over a division ring `K`,
  for an integer `n` with `(n : K) ≠ 0`.
* `TauCeti.bijective_zsmul_of_ne_zero`: multiplication by a nonzero integer is bijective on a module
  over a division ring of characteristic zero.
* `LinearMap.rat_to_int_eq_zero`: every `ℤ`-linear map `ℚ → ℤ` is zero.
* `AddMonoidHom.eq_zero_of_forall_mem_range_intCast`: an additive map from a `ℚ`-module to a
  ring of characteristic zero whose values are all integers is zero.
-/

public section

namespace TauCeti

/-- The nonnegative-rational module structure induced on a rational module. -/
@[instance_reducible]
def moduleNNRat {A : Type*} [AddCommMonoid A] [Module ℚ A] : Module ℚ≥0 A :=
  Module.compHom _ (algebraMap ℚ≥0 ℚ)

/-- In a `ℚ`-module, `(n : ℚ)⁻¹ •` undoes the multiple by a nonzero natural number `n`. -/
theorem inv_natCast_smul_nsmul {A : Type*} [AddCommMonoid A] [Module ℚ A] {n : ℕ} (hn : n ≠ 0)
    (x : A) : (n : ℚ)⁻¹ • n • x = x := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    algebraMap_inv_natCast_smul_nsmul (K := ℚ) (R := ℚ) (Nat.cast_ne_zero.2 hn) x

/-- Over a semiring that is a `ℚ`-module, `(n : ℚ)⁻¹ •` undoes multiplication by a nonzero natural
number `n`. -/
theorem inv_natCast_smul_natCast_mul {A : Type*} [Semiring A] [Module ℚ A] {n : ℕ} (hn : n ≠ 0)
    (x : A) : (n : ℚ)⁻¹ • ((n : A) * x) = x := by
  rw [← nsmul_eq_mul, inv_natCast_smul_nsmul hn]

/-- In a `ℚ`-module, a factor `n ≠ 0` of `n * m` cancels against `n •`:
`((n * m : ℕ) : ℚ)⁻¹ • (n • x) = (m : ℚ)⁻¹ • x`. -/
theorem inv_natCast_mul_smul_nsmul {A : Type*} [AddCommMonoid A] [Module ℚ A] {n m : ℕ}
    (hn : n ≠ 0) (x : A) : ((n * m : ℕ) : ℚ)⁻¹ • (n • x) = (m : ℚ)⁻¹ • x := by
  rw [Nat.cast_mul, mul_inv_rev, mul_smul, inv_natCast_smul_nsmul hn]

/-- In a module over a division ring `K`, multiplication by an integer `n` undoes the scalar
`(n : K)⁻¹`, provided `n` is nonzero in `K`. -/
@[simp]
theorem zsmul_inv_intCast_smul {K M : Type*} [DivisionRing K] [AddCommGroup M] [Module K M] {n : ℤ}
    (hn : (n : K) ≠ 0) (x : M) : n • (n : K)⁻¹ • x = x := by
  rw [← Int.cast_smul_eq_zsmul K, smul_inv_smul₀ hn]

/-- Multiplication by a nonzero integer is bijective on a module over a division ring of
characteristic zero. -/
theorem bijective_zsmul_of_ne_zero (K : Type*) {M : Type*} [DivisionRing K] [CharZero K]
    [AddCommGroup M] [Module K M] {n : ℤ} (hn : n ≠ 0) : Function.Bijective fun x : M ↦ n • x := by
  simpa only [← Int.cast_smul_eq_zsmul K] using
    (Int.cast_ne_zero.mpr hn : (n : K) ≠ 0).isUnit.smul_bijective (β := M)

end TauCeti

/-- An additive map from a `ℚ`-module to a ring of characteristic zero whose values are all integers
is zero: if its value at `v` were an integer `k ≠ 0`, its value at `(2k)⁻¹ • v` would be an integer
`m` with `2 * m = 1`. The multiplication of the ring plays no role, so the codomain is only assumed
to be an additive group with one. -/
theorem AddMonoidHom.eq_zero_of_forall_mem_range_intCast {V R : Type*} [AddCommGroup V] [Module ℚ V]
    [AddGroupWithOne R] [CharZero R] (f : V →+ R) (h : ∀ v, f v ∈ Set.range ((↑) : ℤ → R)) :
    f = 0 := by
  ext v
  obtain ⟨k, hk⟩ := h v
  by_contra hv
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hv (by simpa using hk.symm)
  obtain ⟨w, rfl⟩ := (TauCeti.bijective_zsmul_of_ne_zero ℚ (M := V)
    (mul_ne_zero two_ne_zero hk0)).surjective v
  obtain ⟨m, hm⟩ := h w
  have hkm : k = 2 * k * m := by
    rw [map_zsmul, ← hm, ← Int.coe_castAddHom, ← map_zsmul, smul_eq_mul] at hk
    exact Int.cast_injective hk
  have h2 : 2 * m = 1 := mul_left_cancel₀ hk0 <| by
    rw [mul_one, mul_left_comm, ← mul_assoc, ← hkm]
  omega

/-- Every `ℤ`-linear map `ℚ → ℤ` is zero: followed by the inclusion `ℤ → ℚ`, it is an additive map
from `ℚ` to `ℚ` with integer values (`AddMonoidHom.eq_zero_of_forall_mem_range_intCast`). -/
theorem LinearMap.rat_to_int_eq_zero (f : ℚ →ₗ[ℤ] ℤ) : f = 0 := by
  ext q
  have := DFunLike.congr_fun
    (((Int.castAddHom ℚ).comp f.toAddMonoidHom).eq_zero_of_forall_mem_range_intCast
      fun v ↦ ⟨f v, rfl⟩) q
  simpa using this
