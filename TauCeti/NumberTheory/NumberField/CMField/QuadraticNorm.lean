/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Norm
import TauCeti.RingTheory.Ideal.LiesOver
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Integral norms in imaginary quadratic fields

The integral norm in an imaginary quadratic field is the product with the complex conjugate.
This converts an integral norm witness into a witness for a prescribed conjugate product.
-/

public section

open scoped NumberField

open NumberField.IsCMField

namespace NumberField.RingOfIntegers

/-- In an imaginary quadratic field, the product of an algebraic integer with its conjugate
is the image of its integral norm. -/
theorem intCast_norm_eq_mul_complexConj {K : Type*} [Field K] [NumberField K]
    [IsCMField K] [Algebra.IsQuadraticExtension ℚ K] (z : 𝓞 K) :
    (Algebra.norm ℤ z : 𝓞 K) = z * ringOfIntegersComplexConj K z := by
  let σ : K ≃ₐ[ℚ] K := (complexConj K).restrictScalars ℚ
  have hσ : σ ≠ 1 := by
    intro h
    apply complexConj_ne_one K
    ext x
    simpa only [σ, AlgEquiv.restrictScalars_apply, AlgEquiv.one_apply] using
      DFunLike.congr_fun h x
  apply RingOfIntegers.coe_injective
  have hnorm := Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul ℚ K hσ (z : K)
  rw [← Algebra.coe_norm_int, map_intCast] at hnorm
  rw [map_mul, map_intCast, ← coe_eq_algebraMap, ← coe_eq_algebraMap,
    coe_ringOfIntegersComplexConj]
  simpa only [σ, AlgEquiv.restrictScalars_apply] using hnorm

/-- Let `x` be an integer of an imaginary quadratic field `K`, `P` a prime of the integers of an
extension `L` of `K` that contains `x`, and `l` a prime number in `P`. Then `l` divides the norm
`x conj(x)`, so `x ^ n conj(x) ^ n` kills everything that `l ^ n` kills.

Adapted from `New.Variety.pow_smul_conj_pow_smul_eq_zero` in
`src/Lib/Shimura/CongruenceRelation/HeckeNeighbours.lean` of the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
`bc0e48a9c6`), which descends from grh-lean (https://github.com/lsernau/grh-lean). -/
theorem pow_smul_complexConj_pow_smul_eq_zero {K L : Type*} [Field K] [NumberField K] [IsCMField K]
    [Algebra.IsQuadraticExtension ℚ K] [Field L] [Algebra K L] {P : Ideal (𝓞 L)} [P.IsPrime]
    {M : Type*} [AddCommGroup M] [Module (𝓞 L) M] {x : 𝓞 K} (hx : algebraMap (𝓞 K) (𝓞 L) x ∈ P)
    {l : ℕ} (hl : l.Prime) (hlP : (l : 𝓞 L) ∈ P) {n : ℕ} {s : M} (hs : l ^ n • s = 0) :
    algebraMap (𝓞 K) (𝓞 L) x ^ n •
      algebraMap (𝓞 K) (𝓞 L) (ringOfIntegersComplexConj K x) ^ n • s = 0 := by
  have hnorm : ((Algebra.norm ℤ x : ℤ) : 𝓞 L) = algebraMap (𝓞 K) (𝓞 L) x *
      algebraMap (𝓞 K) (𝓞 L) (ringOfIntegersComplexConj K x) := by
    rw [← map_mul, ← intCast_norm_eq_mul_complexConj, map_intCast]
  -- the norm lies in `P ∩ ℤ = l ℤ`
  have : P.LiesOver (Ideal.span {(l : ℤ)}) :=
    (Ideal.liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.1 hl)).2
      (by simpa using hlP)
  obtain ⟨m, hm⟩ : (l : ℤ) ∣ Algebra.norm ℤ x :=
    (Ideal.algebraMap_mem_iff_dvd_of_liesOver P _).1
      (by rw [eq_intCast, hnorm]; exact P.mul_mem_right _ hx)
  rw [← mul_smul, ← mul_pow, ← hnorm, hm, Int.cast_mul, mul_pow, mul_comm, mul_smul,
    Int.cast_natCast, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hs, smul_zero]

end NumberField.RingOfIntegers
