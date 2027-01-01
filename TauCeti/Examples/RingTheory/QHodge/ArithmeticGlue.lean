/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.RingTheory.QHodge.Glue
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Patching.ArithmeticSquare

/-!
# The glued filtration over the integers

The case `D = ℤ` of the gluing in `TauCeti.RingTheory.QHodge.Glue`, for the filtration `F¹ = 0`. The
arithmetic square of `ℤ` is exact by `TauCeti.RingTheory.Patching.ArithmeticSquare`. Gluing the
trivial deformation `(∏ ℤ_p)⟦X⟧` of `∏ ℤ_p` with `ℚ⟦X⟧` along this square gives `ℤ⟦X⟧`, and the naive
filtration of the glued ring is the `X`-adic one. Without the rational corner one only has a
deformation of `∏ ℤ_p`, which is not `ℤ`.

The product `∏ ℤ_p` is treated as one ring here. The construction of comparison data on a product
from separate data at each prime, in `TauCeti.RingTheory.QHodge.Arithmetic`, is not used.

## Main results

* `TauCeti.QHodge.exactSquare_int`: the arithmetic square of `ℤ`.
* `TauCeti.QHodge.not_surjective_algebraMap_pi_padicInt`: `ℤ → ∏ ℤ_p` is not surjective.
* `TauCeti.QHodge.comap_glueMapEquiv_naiveFiltration_int`: the glued filtration is `X`-adic.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Construction 4.28.
-/

public section

open PowerSeries

namespace TauCeti.QHodge

variable (L : Type*) [CommRing L] [Algebra (∀ p : Nat.Primes, ℤ_[p]) L] [Algebra ℚ L]
  [IsLocalization (Algebra.algebraMapSubmonoid (∀ p : Nat.Primes, ℤ_[p]) (nonZeroDivisors ℤ)) L]

/-- The arithmetic square of `ℤ` is exact: `ℤ` is the pullback of `∏ ℤ_p` and `ℚ` over the ring
`L = (∏ ℤ_p) ⊗ ℚ` of finite adeles. -/
theorem exactSquare_int : ExactSquare ℤ (∀ p : Nat.Primes, ℤ_[p]) ℚ L := by
  have : IsLocalization (Algebra.algebraMapSubmonoid ℤ (nonZeroDivisors ℤ)) ℚ := by
    rw [Algebra.algebraMapSubmonoid_self]
    infer_instance
  refine exactSquare_pi_primes ℤ _ ℚ L (fun p ℓ h ↦ ?_) (fun p y ↦ ?_) (fun p x hx ↦ ?_)
  · rw [PadicInt.isUnit_natCast_iff, Nat.prime_dvd_prime_iff_eq p.prop ℓ.prop]
    exact fun h' ↦ h (Subtype.ext h'.symm)
  · obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range y
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hn
    obtain ⟨z, hz⟩ := hn
    exact ⟨n, z, by simp [← hz]⟩
  · simpa using (PadicInt.pow_p_dvd_int_iff 1 x).1 (by simpa using hx)

/-- The product of the `ℤ_p` alone is not `ℤ`: the rational corner is needed. -/
theorem not_surjective_algebraMap_pi_padicInt :
    ¬ Function.Surjective (algebraMap ℤ (∀ p : Nat.Primes, ℤ_[p])) := by
  intro h
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  let q : Nat.Primes := ⟨3, Nat.prime_three⟩
  have hqp : q ≠ p := fun h ↦ absurd congr(($h : ℕ)) (by decide)
  obtain ⟨n, hn⟩ := h (Pi.single p 1)
  have hp := congr_fun hn p
  have hq := congr_fun hn q
  rw [Pi.algebraMap_apply, eq_intCast, Pi.single_eq_same, Int.cast_eq_one] at hp
  rw [Pi.algebraMap_apply, eq_intCast, Pi.single_eq_of_ne hqp, Int.cast_eq_zero] at hq
  exact one_ne_zero (hp.symm.trans hq)

/-- **The glued filtration over the integers is the `X`-adic one.** The ring glued from
`(∏ ℤ_p)⟦X⟧` and `ℚ⟦X⟧` is `ℤ⟦X⟧` by `glueMapEquiv`, and for the filtration of `ℤ` with `F¹ = 0`
the `n`-th step of the naive filtration is `Xⁿ ℤ⟦X⟧`. -/
theorem comap_glueMapEquiv_naiveFiltration_int :
    (naiveFiltration (⊥ : Ideal ℤ).algFiltration
      ((PowerSeries.map (algebraMap (∀ p : Nat.Primes, ℤ_[p]) L)).pullbackSnd
        (PowerSeries.map (algebraMap ℚ L)))).comap (glueMapEquiv (exactSquare_int L) : ℤ⟦X⟧ →+* _) =
      (Ideal.span {X}).algFiltration := by
  rw [comap_glueMapEquiv_naiveFiltration, AlgFiltration.powerSeries_algFiltration_bot]
  ext1
  funext n
  rw [AlgFiltration.comap_ideal, AlgFiltration.map_ideal, Ideal.algFiltration_ideal]
  cases n with
  | zero => rw [pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.comap_top]
  | succ n =>
    rw [Ideal.bot_pow n.succ_ne_zero, Ideal.map_bot]
    exact Ideal.comap_bot_of_injective _ (algebraMap ℤ ℚ).injective_int

end TauCeti.QHodge
