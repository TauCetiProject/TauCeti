/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import TauCeti.Algebra.Algebra.Subalgebra.Pi

/-!
# Elements with prescribed values under finitely many algebra maps

Let `η t : A →ₐ[R] R` (`t ∈ T`, finite) be algebra maps to the base ring and `a ∈ A`. The values
`η t' (P(a)) = P(η t' a)` of a polynomial in `a` interpolate: if `∏_{t' ≠ t} (η t a - η t' a)`
divides `C`, a multiple of `∏_{t' ≠ t} (a - η t' a)` takes the value `C` under `η t` and `0` under
every other `η t'` (`TauCeti.exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd`). In Ribet's
method these elements of a group algebra cut out one character among several up to the constant
`C`.

If `R` is a domain, then an algebra map `χ : A →ₐ[R] R` can be separated from finitely many other
algebra maps by one element of `A`, at which they vanish but `χ` does not
(`AlgHom.exists_apply_ne_zero_and_forall_mem_apply_eq_zero`). In particular two distinct algebra
maps from `A` to a field `F` over `F` are separated by an element with the values `1` and `0`
(`AlgHom.exists_apply_eq_one_and_apply_eq_zero_of_ne`).

## Provenance

`TauCeti.exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd` follows
`New.Selmer.exists_apply_eq_ite_of_prod_dvd` in grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), used in the file
`src/New/Congruences/FirstOrder/RibetLemma.lean`.
-/

public section

namespace TauCeti

/-- Let `η t : A →ₐ[R] R` (`t ∈ T`) be finitely many algebra maps and `a ∈ A`. If
`∏_{t' ≠ t} (η t a - η t' a)` divides `C`, some `q ∈ A` has `η t q = C` and `η t' q = 0` for
every `t' ≠ t`. -/
theorem exists_forall_algHom_apply_eq_ite_of_prod_sub_dvd {R A T : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [Fintype T] [DecidableEq T] (η : T → A →ₐ[R] R) (a : A) {t : T} {C : R}
    (h : ∏ t' ∈ {t}ᶜ, (η t a - η t' a) ∣ C) :
    ∃ q : A, ∀ t', η t' q = if t' = t then C else 0 := by
  obtain ⟨c, hc⟩ := h
  refine ⟨Polynomial.aeval a
    (Polynomial.C c * ∏ t' ∈ {t}ᶜ, (Polynomial.X - Polynomial.C (η t' a))), fun t' ↦ ?_⟩
  rw [← Polynomial.aeval_algHom_apply]
  simp only [map_mul, map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with ht
  · rw [ht, hc, mul_comm]
  · rw [Finset.prod_eq_zero (i := t') (by simpa using ht) (sub_self _), mul_zero]

end TauCeti

/-- Over a domain `R`, finitely many algebra maps `A →ₐ[R] R` can be separated from another one `χ`
by one element: there is an element at which they vanish but `χ` does not. -/
theorem AlgHom.exists_apply_ne_zero_and_forall_mem_apply_eq_zero {R A : Type*} [CommRing R]
    [IsDomain R] [Semiring A] [Algebra R A] {χ : A →ₐ[R] R} {s : Finset (A →ₐ[R] R)}
    (hs : χ ∉ s) : ∃ a, χ a ≠ 0 ∧ ∀ ψ ∈ s, ψ a = 0 := by
  classical
  -- The values of `A` at the finitely many maps in `insert χ s` form an algebra of functions.
  obtain ⟨⟨_, a, rfl⟩, ha, hχ⟩ :=
    Subalgebra.exists_mem_supportedIdeal_singleton_apply_ne_zero
      (A := (AlgHom.pi fun ψ : (insert χ s : Finset (A →ₐ[R] R)) ↦ ψ.val).range)
      (x := ⟨χ, s.mem_insert_self χ⟩) fun ψ hψ ↦ by
        obtain ⟨b, hb⟩ := DFunLike.ne_iff.mp (Subtype.coe_ne_coe.mpr hψ).symm
        exact ⟨_, ⟨b, rfl⟩, hb⟩
  refine ⟨a, by simpa using hχ, fun ψ hψ ↦ ?_⟩
  simpa using Subalgebra.mem_supportedIdeal.mp ha ⟨ψ, Finset.mem_insert_of_mem hψ⟩
    fun h ↦ hs (Subtype.mk.inj h ▸ hψ)

/-- Two distinct algebra maps to a field are separated by an element: if `φ ψ : A →ₐ[F] F` are
distinct, some `f : A` has `φ f = 1` and `ψ f = 0`. -/
theorem AlgHom.exists_apply_eq_one_and_apply_eq_zero_of_ne {F A : Type*} [Field F] [Semiring A]
    [Algebra F A] (φ : A →ₐ[F] F) {ψ : A →ₐ[F] F} (h : φ ≠ ψ) : ∃ f : A, φ f = 1 ∧ ψ f = 0 := by
  obtain ⟨a, ha, h₀⟩ := AlgHom.exists_apply_ne_zero_and_forall_mem_apply_eq_zero
    (Finset.notMem_singleton.mpr h)
  exact ⟨(φ a)⁻¹ • a, by simp [ha], by simp [h₀ ψ (Finset.mem_singleton_self ψ)]⟩
