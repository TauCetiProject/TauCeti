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
natural number `n`. More generally, multiplication by a nonzero integer is bijective on any module
over a division ring of characteristic zero.

## Main definitions

* `TauCeti.moduleNNRat`: the `ℚ≥0`-module structure on a `ℚ`-module.

## Main statements

* `TauCeti.inv_natCast_smul_nsmul`: `(n : ℚ)⁻¹ • (n • x) = x` for `n ≠ 0`.
* `TauCeti.inv_natCast_smul_natCast_mul`: `(n : ℚ)⁻¹ • (n * x) = x` for `n ≠ 0`.
* `TauCeti.inv_natCast_mul_smul_nsmul`: `((n * m : ℕ) : ℚ)⁻¹ • (n • x) = (m : ℚ)⁻¹ • x` for `n ≠ 0`.
* `TauCeti.bijective_zsmul_of_ne_zero`: multiplication by a nonzero integer is bijective on a module
  over a division ring of characteristic zero.
* `LinearMap.rat_to_int_eq_zero`: every `ℤ`-linear map `ℚ → ℤ` is zero.
* `AddMonoidHom.eq_zero_of_forall_mem_range_intCast`: an additive map from a `ℚ`-module to a
  division ring of characteristic zero whose values are all integers is zero.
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

/-- Multiplication by a nonzero integer is bijective on a module over a division ring of
characteristic zero. -/
theorem bijective_zsmul_of_ne_zero (K : Type*) {M : Type*} [DivisionRing K] [CharZero K]
    [AddCommGroup M] [Module K M] {n : ℤ} (hn : n ≠ 0) : Function.Bijective fun x : M ↦ n • x := by
  simpa only [← Int.cast_smul_eq_zsmul K] using
    (Int.cast_ne_zero.mpr hn : (n : K) ≠ 0).isUnit.smul_bijective (β := M)

end TauCeti

/-- Every `ℤ`-linear map `ℚ → ℤ` is zero: its value at `q` is divisible by every nonzero integer
`n`, as `n` times its value at `q / n`. -/
theorem LinearMap.rat_to_int_eq_zero (f : ℚ →ₗ[ℤ] ℤ) : f = 0 := by
  ext q
  have h (n : ℤ) (hn : n ≠ 0) : n ∣ f q := ⟨f (q / n), by
    rw [← smul_eq_mul, ← f.map_smul, zsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]⟩
  exact Int.eq_zero_of_abs_lt_dvd (h (|f q| + 1) ((abs_nonneg _).trans_lt (Int.lt_succ _)).ne')
    (Int.lt_succ _)

/-- An additive map from a `ℚ`-module to a division ring of characteristic zero whose values are all
integers is zero: if its value at `v` were an integer `k ≠ 0`, its value at `(2k)⁻¹ • v` would be
`1 / 2`. -/
theorem AddMonoidHom.eq_zero_of_forall_mem_range_intCast {V K : Type*} [AddCommGroup V] [Module ℚ V]
    [DivisionRing K] [CharZero K] (f : V →+ K) (h : ∀ v, f v ∈ Set.range ((↑) : ℤ → K)) :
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
    rw [map_zsmul, ← hm, zsmul_eq_mul] at hk
    exact_mod_cast hk
  have h2 : 2 * m = 1 := mul_left_cancel₀ hk0 <| by
    rw [mul_one, mul_left_comm, ← mul_assoc, ← hkm]
  omega
