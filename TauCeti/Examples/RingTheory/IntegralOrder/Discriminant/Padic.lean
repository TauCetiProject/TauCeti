/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.IntegralOrder.Discriminant.ReducedTrace
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.IntegralOrder.Discriminant.Padic
import TauCeti.RingTheory.IntegralOrder.Discriminant.SemisimpleFiber

/-!
# Examples of orders at primes dividing and not dividing the discriminant

* `M_p(ℤ)` has discriminant `± 1`, so its fibre at `p` is semisimple, although the degree of the
  algebra `M_p(ℚ)` is zero modulo `p`.
* `ℤ[2i]` has discriminant `-16`. At an odd prime `p` its completion is a product of matrix algebras
  over unramified extensions of `ℤ_p`.
* At the prime `2`, which divides the discriminant, the fibre of `ℤ[2i]` is not semisimple: the
  class of `2i` is nonzero and has square zero.
-/

open QuadraticAlgebra TauCeti.IntegralOrder.StarOrderExample
open scoped TensorProduct

namespace TauCeti.IntegralOrder.ReducedTraceDiscriminantExample

-- The fibre of `M_p(ℤ)` at `p` is semisimple.
example (p : ℕ) [Fact p.Prime] : IsSemisimpleRing (ZMod p ⊗[ℤ]
    ((⊥ : Subalgebra ℤ ℚ).matrix : Subalgebra ℤ (Matrix (Fin p) (Fin p) ℚ))) := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  refine (isOrder_matrix p).isSemisimpleRing_tensorProduct_of_not_discrIdeal_le (ZMod p)
    (ZMod.ringHom_surjective _) fun h ↦ ?_
  have hmem := h ((isOrder_matrix p).discrIdeal_eq_span_discr.ge (Ideal.mem_span_singleton_self _))
  rw [discr_matrix, algebraMap_int_eq, ZMod.ker_intCastRingHom, Ideal.mem_span_singleton] at hmem
  exact hp.not_isUnit (isUnit_of_dvd_unit hmem (isUnit_one.neg.pow _))

-- The order `ℤ[2i]` at an odd prime.
example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :=
  isOrder_adjoin_two_omega.exists_algEquiv_pi_matrix_integralClosure p <| by
    have h2 : ¬ p ∣ 2 ^ 4 := fun h ↦
      hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
        ((Fact.out : p.Prime).dvd_of_dvd_pow h))
    rw [discr_adjoin_two_omega, Int.dvd_neg]
    exact_mod_cast h2

-- The fibre of `ℤ[2i]` at `2` is not semisimple.
example : ¬ IsSemisimpleRing (ZMod 2 ⊗[ℤ]
    Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)}) := by
  intro h
  let x : Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)} :=
    ⟨2 * ω, Algebra.self_mem_adjoin_singleton ℤ _⟩
  have hx : x * x = (2 : ℤ) • ((-2 : ℤ) : Algebra.adjoin ℤ _) := by
    refine Subtype.ext ?_
    have hω : (ω * ω : QuadraticAlgebra ℚ (-1) 0) = -1 := by ext <;> simp
    have : (2 * ω * (2 * ω) : QuadraticAlgebra ℚ (-1) 0) = 2 * -2 := by linear_combination 4 * hω
    have h2 := map_ofNat (Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)}).val 2
    rw [Subalgebra.coe_val] at h2
    simpa [x, h2] using this
  have h0 : (1 : ZMod 2) ⊗ₜ[ℤ] x = 0 := by
    have hnil : IsNilpotent ((1 : ZMod 2) ⊗ₜ[ℤ] x) := ⟨2, by
      rw [pow_two, Algebra.TensorProduct.tmul_mul_tmul, hx, ← TensorProduct.smul_tmul]
      have : (2 : ℤ) • (1 * 1 : ZMod 2) = 0 := by decide
      rw [this, TensorProduct.zero_tmul]⟩
    exact hnil.eq_zero
  have hmem : x ∈ LinearMap.ker (TensorProduct.mk ℤ (ZMod 2)
      (Algebra.adjoin ℤ {(2 * ω : QuadraticAlgebra ℚ (-1) 0)}) 1) := by
    rwa [LinearMap.mem_ker, TensorProduct.mk_apply]
  rw [TensorProduct.ker_mk_one_of_surjective (ZMod.ringHom_surjective _), algebraMap_int_eq,
    ZMod.ker_intCastRingHom, Submodule.ideal_span_singleton_smul] at hmem
  obtain ⟨y, -, hy⟩ := hmem
  -- `2 y = 2 i` in `ℚ(i)`, so `y = i`, which is not in `ℤ[2i]`.
  have hy' : (2 : ℚ) • (y : QuadraticAlgebra ℚ (-1) 0) = (2 : ℚ) • ω := by
    have := congrArg Subtype.val hy
    simpa [x, two_smul, two_mul] using this
  have hω : (ω : QuadraticAlgebra ℚ (-1) 0) = ⟨(0 : ℤ), (1 : ℤ)⟩ := by ext <;> simp
  have hyω := (smul_right_injective _ (two_ne_zero (α := ℚ)) hy').trans hω
  exact Int.not_even_one (mk_mem_adjoin_two_omega_iff.mp (hyω ▸ y.property))

end TauCeti.IntegralOrder.ReducedTraceDiscriminantExample
