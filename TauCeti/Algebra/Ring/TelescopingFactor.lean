/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.Ring.FrobeniusLift
import TauCeti.RingTheory.Jacobson.LiftingTheExponent

/-!
# Telescoping endomorphism factorizations and prime-power lifting

If `φ : R →* R` satisfies `Associated (E * τ) μ` and `φ τ = μ`, then `φ^[a] μ` and `φ^[a + 1] τ`
are associated to `τ * ∏ b ∈ Finset.range (a + 1), φ^[b] E` (`associated_iterate_eq_mul_prod`,
`associated_iterate_succ_eq_mul_prod`). Under `E * τ ∣ μ`, `φ^[a] E ∣ φ^[b] τ` for `a < b`
(`iterate_dvd_iterate_of_lt`), giving pairwise non-divisibility of prime iterates
(`not_iterate_dvd_iterate_of_ne`). In a commutative ring with `φ x = x ^ p`, this yields
`x ^ p ^ a - 1` and `x ^ n - 1` factorizations (`associated_pow_pow_sub_one`,
`associated_pow_sub_one_of_isUnit_geom_sum`, `associated_pow_sub_one_of_sub_one_mem_jacobson`) and
modular linear combinations (`exists_mul_add_mul_eq_mul_of_dvd_mul_prod`,
`exists_mul_pow_add_mul_eq_mul_pow_sub_one`).

## References

* Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` (`associated_teichmuller_pow_p_pow_sub_one`,
  `associated_teichmuller_pow_sub_one`, `exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one`) and
  `src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` (`frobE_dvd_phi_pow_tau`,
  `not_frobE_dvd_frobE_of_ne`).
-/

public section

namespace TauCeti

section CommMonoid

variable {R : Type*} [CommMonoid R]

/-- Telescoping factorization of iterates: if `φ : R →* R` satisfies `Associated (E * τ) μ` and
`φ τ = μ`, then `φ^[a] μ` is associated to `τ * ∏ b ∈ Finset.range (a + 1), φ^[b] E`. -/
theorem associated_iterate_eq_mul_prod (φ : R →* R) {E τ μ : R}
    (hstep : Associated (E * τ) μ) (hφτ : φ τ = μ) (a : ℕ) :
    Associated (φ^[a] μ) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] E) := by
  induction a with
  | zero =>
    rw [Function.iterate_zero_apply, Finset.prod_range_one, Function.iterate_zero_apply, mul_comm]
    exact hstep.symm
  | succ a ih =>
    have hmap := ih.map φ
    rw [← Function.iterate_succ_apply' φ a μ, map_mul, hφτ, map_prod] at hmap
    refine hmap.trans ((hstep.symm.mul_right _).trans ?_)
    have hprod : ∏ b ∈ Finset.range (a + 1), φ (φ^[b] E) =
        ∏ b ∈ Finset.range (a + 1), φ^[b + 1] E :=
      Finset.prod_congr rfl fun b _ ↦ (Function.iterate_succ_apply' φ b E).symm
    rw [hprod, mul_comm E τ, mul_assoc, mul_comm E,
      Finset.prod_range_succ' (fun b ↦ φ^[b] E) (a + 1), Function.iterate_zero_apply]

/-- Companion form of `associated_iterate_eq_mul_prod` expressed in terms of `φ^[a + 1] τ`. -/
theorem associated_iterate_succ_eq_mul_prod (φ : R →* R) {E τ μ : R}
    (hstep : Associated (E * τ) μ) (hφτ : φ τ = μ) (a : ℕ) :
    Associated (φ^[a + 1] τ) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] E) := by
  rw [Function.iterate_succ_apply, hφτ]
  exact associated_iterate_eq_mul_prod φ hstep hφτ a

/-- If `E * τ ∣ μ` and `φ τ = μ`, then `φ^[a] E ∣ φ^[b] τ` for all `a < b`. -/
theorem iterate_dvd_iterate_of_lt (φ : R →* R) {E τ μ : R}
    (hstep : E * τ ∣ μ) (hφτ : φ τ = μ) {a b : ℕ} (hab : a < b) :
    φ^[a] E ∣ φ^[b] τ := by
  have hiter (n : ℕ) {x y : R} (h : x ∣ y) : φ^[n] x ∣ φ^[n] y := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact map_dvd φ ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  clear hab
  induction d with
  | zero =>
    rw [Nat.add_zero, Function.iterate_succ_apply, hφτ]
    exact hiter a ((dvd_mul_right E τ).trans hstep)
  | succ d ih =>
    rw [← Nat.add_assoc a d 1, Function.iterate_succ_apply]
    exact ih.trans (hiter (a + d + 1) (hφτ ▸ (dvd_mul_left τ E).trans hstep))

end CommMonoid

/-- If `E * τ ∣ μ`, `φ τ = μ`, `φ^[a] E` and `φ^[b] E` are prime, and `φ^[a] E ∤ φ^[a] τ`,
`φ^[b] E ∤ φ^[b] τ`, then `φ^[a] E ∤ φ^[b] E` whenever `a ≠ b`. -/
theorem not_iterate_dvd_iterate_of_ne {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    (φ : R →* R) {E τ μ : R} (hstep : E * τ ∣ μ) (hφτ : φ τ = μ) {a b : ℕ}
    (hpa : Prime (φ^[a] E)) (hpb : Prime (φ^[b] E))
    (ha : ¬ φ^[a] E ∣ φ^[a] τ) (hb : ¬ φ^[b] E ∣ φ^[b] τ) (hab : a ≠ b) :
    ¬ φ^[a] E ∣ φ^[b] E := by
  intro hdvd
  rcases hab.lt_or_gt with hlt | hgt
  · exact hb ((hpa.associated_of_dvd hpb hdvd).dvd'.trans
      (iterate_dvd_iterate_of_lt φ hstep hφτ hlt))
  · exact ha (hdvd.trans (iterate_dvd_iterate_of_lt φ hstep hφτ hgt))

section CommRing

variable {R : Type*} [CommRing R]

/-- Telescoping factorization of `x ^ p ^ a - 1`: if `φ x = x ^ p`, `Associated (E * τ) (x - 1)`,
and `φ τ = x - 1`, then `x ^ p ^ a - 1` is associated to `τ * ∏ b ∈ range (a + 1), φ^[b] E`. -/
theorem associated_pow_pow_sub_one (φ : R →+* R) {p : ℕ} {x E τ : R}
    (hφx : φ x = x ^ p) (hstep : Associated (E * τ) (x - 1)) (hφτ : φ τ = x - 1) (a : ℕ) :
    Associated (x ^ p ^ a - 1) (τ * ∏ b ∈ Finset.range (a + 1), φ^[b] E) := by
  have hiter : φ^[a] (x - 1) = x ^ p ^ a - 1 := by
    rw [← RingHom.coe_pow, map_sub, map_one, pow_apply_of_apply_eq_pow hφx]
  rw [← hiter]
  exact associated_iterate_eq_mul_prod φ.toMonoidHom hstep hφτ a

/-- Telescoping factorization of `x ^ n - 1` when the prime-to-`p` geometric sum is a unit. -/
theorem associated_pow_sub_one_of_isUnit_geom_sum (φ : R →+* R) {p n : ℕ} {x E τ : R}
    (hφx : φ x = x ^ p) (hstep : Associated (E * τ) (x - 1)) (hφτ : φ τ = x - 1)
    (hunit : IsUnit (∑ i ∈ Finset.range (n.divMaxPow p), (x ^ p ^ padicValNat p n) ^ i)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] E) := by
  refine Associated.trans ?_ (associated_pow_pow_sub_one φ hφx hstep hφτ (padicValNat p n))
  have hpow : x ^ n = (x ^ p ^ padicValNat p n) ^ n.divMaxPow p := by
    rw [← pow_mul, mul_comm, Nat.divMaxPow_mul_pow_padicValNat]
  rw [hpow, ← mul_geom_sum]
  exact associated_mul_unit_left _ _ hunit

/-- Jacobson-radical form of `associated_pow_sub_one_of_isUnit_geom_sum` for
`x - 1 ∈ Ring.jacobson R` and unit `n.divMaxPow p`. -/
theorem associated_pow_sub_one_of_sub_one_mem_jacobson (φ : R →+* R) {p n : ℕ} {x E τ : R}
    (hφx : φ x = x ^ p) (hstep : Associated (E * τ) (x - 1)) (hφτ : φ τ = x - 1)
    (hx : x - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R)) :
    Associated (x ^ n - 1) (τ * ∏ b ∈ Finset.range (padicValNat p n + 1), φ^[b] E) := by
  have hxpow : x ^ p ^ padicValNat p n - 1 ∈ Ring.jacobson R := by
    rw [← geom_sum_mul]
    exact Ideal.mul_mem_left _ _ hx
  exact associated_pow_sub_one_of_isUnit_geom_sum φ hφx hstep hφτ
    (isUnit_geom_sum_of_sub_one_mem_jacobson hxpow hm)

/-- If `y ∣ τ * ∏ b ∈ Finset.range (v + 1), f b` and `z ∣ f (b + 1) - c` for all `b < v`, then
`τ * f 0 * (c ^ v + β * z) = α * y` for some `α, β : R`. -/
theorem exists_mul_add_mul_eq_mul_of_dvd_mul_prod {f : ℕ → R} {y τ z c : R} {v : ℕ}
    (hdvd : y ∣ τ * ∏ b ∈ Finset.range (v + 1), f b) (hz : ∀ b < v, z ∣ f (b + 1) - c) :
    ∃ α β : R, τ * f 0 * (c ^ v + β * z) = α * y := by
  obtain ⟨α, hα⟩ := hdvd
  have hprod_dvd : z ∣ (∏ b ∈ Finset.range v, f (b + 1)) - c ^ v := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_pow]
    have hterm : ∀ b ∈ Finset.range v,
        Ideal.Quotient.mk (Ideal.span {z}) (f (b + 1)) = Ideal.Quotient.mk (Ideal.span {z}) c :=
      fun b hb ↦ Ideal.Quotient.eq.mpr
        (Ideal.mem_span_singleton.mpr (hz b (Finset.mem_range.mp hb)))
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  obtain ⟨β, hβ⟩ := hprod_dvd
  rw [Finset.prod_range_succ'] at hα
  exact ⟨α, β, by rw [mul_comm β z, ← hβ, add_sub_cancel, mul_assoc, mul_comm (f 0), hα, mul_comm]⟩

/-- Specialization of `exists_mul_add_mul_eq_mul_of_dvd_mul_prod` to `x ^ n - 1`: if
`z ∣ φ^[b + 1] E - c` for `b < padicValNat p n`, `τ * E * (c ^ v + β * z) = α * (x ^ n - 1)`. -/
theorem exists_mul_pow_add_mul_eq_mul_pow_sub_one (φ : R →+* R) {p n : ℕ} {x E τ z c : R}
    (hφx : φ x = x ^ p) (hstep : Associated (E * τ) (x - 1)) (hφτ : φ τ = x - 1)
    (hx : x - 1 ∈ Ring.jacobson R) (hm : IsUnit ((n.divMaxPow p : ℕ) : R))
    (hz : ∀ b < padicValNat p n, z ∣ φ^[b + 1] E - c) :
    ∃ α β : R, τ * E * (c ^ padicValNat p n + β * z) = α * (x ^ n - 1) :=
  exists_mul_add_mul_eq_mul_of_dvd_mul_prod
    (associated_pow_sub_one_of_sub_one_mem_jacobson φ hφx hstep hφτ hx hm).dvd hz

end CommRing

end TauCeti
