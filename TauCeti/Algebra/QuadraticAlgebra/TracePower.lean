/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Power traces of a quadratic generator

The trace of a power of the universal quadratic generator computes the sum of two
conjugate powers in any commutative ring. If the generator has trace one, it becomes
idempotent modulo any divisor of its norm. Its positive power traces are thus coprime
to every modulus whose prime divisors divide the norm.
-/

public section

namespace QuadraticAlgebra

/-- If `x + y = b` and `xy = -a`, the universal quadratic trace computes `x^j + y^j`. -/
theorem intCast_trace_omega_pow {R : Type*} [CommRing R] {a b : ℤ} {x y : R}
    (hadd : x + y = (b : R)) (hmul : x * y = -(a : R)) (j : ℕ) :
    ((trace ((ω : QuadraticAlgebra ℤ a b) ^ j) : ℤ) : R) = x ^ j + y ^ j := by
  let f : QuadraticAlgebra ℤ a b →ₐ[ℤ] R := lift ⟨x, by
    simp only [zsmul_eq_mul, mul_one]
    calc
      x * x = x * (x + y) - x * y := by ring
      _ = (a : R) + (b : R) * x := by rw [hadd, hmul, sub_neg_eq_add, add_comm, mul_comm x]⟩
  have hf : f ω = x := by simp [f]
  have hfs : f (star ω) = y := by
    apply add_left_cancel (a := x)
    calc
      x + f (star ω) = f (ω + star ω) := by rw [map_add, hf]
      _ = (b : R) := by rw [← algebraMap_trace_eq_add_star, trace_omega, AlgHom.commutes,
        algebraMap_int_eq, Int.coe_castRingHom]
      _ = x + y := hadd.symm
  simpa only [AlgHom.commutes, map_add, star_pow, map_pow, hf, hfs,
    algebraMap_int_eq, Int.coe_castRingHom, map_intCast] using
    congrArg f (algebraMap_trace_eq_add_star ((ω : QuadraticAlgebra ℤ a b) ^ j))

/-- The trace of any positive power of a trace-one quadratic generator is congruent to
one modulo any divisor of its norm. -/
theorem trace_omega_pow_modEq_one {N : ℤ} {m j : ℕ} (hm : (m : ℤ) ∣ N) (hj : 0 < j) :
    trace ((ω : QuadraticAlgebra ℤ (-N) 1) ^ j) ≡ 1 [ZMOD m] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
  let f : ℤ →+* ZMod m := Int.castRingHom _
  have hN : f (-N) = 0 := by
    have h : f N = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd N m).mpr hm
    simp only [map_neg, h, neg_zero]
  have hω : IsIdempotentElem (ω : QuadraticAlgebra (ZMod m) (f (-N)) (f 1)) := by
    rw [IsIdempotentElem, omega_mul_omega_eq_algebraMap, hN]
    simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  calc
    ((trace ((ω : QuadraticAlgebra ℤ (-N) 1) ^ k.succ) : ℤ) : ZMod m) =
      trace (mapRingHom f (-N) 1 (ω ^ k.succ)) := (trace_mapRingHom f (-N) 1 _).symm
    _ = (1 : ℤ) := by
      rw [map_pow, mapRingHom_omega, hω.pow_succ_eq, trace_omega, map_one, Int.cast_one]

end QuadraticAlgebra

namespace TauCeti

/-- If `x + y = 1` and `xy = N`, the sum of their positive `j`th powers is the cast of
an integer coprime to any `n` whose prime divisors divide `N`. -/
theorem exists_isCoprime_pow_add_pow {R : Type*} [CommRing R] {n : ℕ} {N : ℤ}
    (hN : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ N) {x y : R}
    (hadd : x + y = 1) (hmul : x * y = (N : R)) {j : ℕ} (hj : 0 < j) :
    ∃ c : ℤ, IsCoprime (n : ℤ) c ∧ (c : R) = x ^ j + y ^ j := by
  let c : ℤ := QuadraticAlgebra.trace ((QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-N) 1) ^ j)
  refine ⟨c, ?_, QuadraticAlgebra.intCast_trace_omega_pow (a := -N) (b := 1)
    (by simpa only [Int.cast_one] using hadd) (by simpa only [Int.cast_neg, neg_neg] using hmul) j⟩
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  refine Nat.coprime_of_dvd fun p hp hpn hpc ↦ ?_
  have hc : c ≡ 1 [ZMOD p] := QuadraticAlgebra.trace_omega_pow_modEq_one (hN p hp hpn) hj
  have hd : (p : ℤ) ∣ 1 := by
    simpa only [sub_add_cancel] using dvd_add hc.dvd (Int.natCast_dvd.mpr hpc)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

end TauCeti
