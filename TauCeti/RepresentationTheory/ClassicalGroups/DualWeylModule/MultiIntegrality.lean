/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

import TauCeti.Algebra.MvPolynomial.Coeff
import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basis
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality

/-!
# Multi-place integer dual functionals and additive-subgroup integrality

For a finite index type `Φ` of places, dimensions `N, n : Φ → ℕ`, and Young diagrams
`μ : Φ → YoungDiagram` with `(μ τ).colLen 0 ≤ n τ`, multiplying the one-place integer dual
functionals (`TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant` and
`TauCeti.DualWeylModule.exists_int_dual_coeffs_pow_mul_bideterminant`) over `τ : Φ` via
`MvPolynomial.exists_int_dual_coeffs_prod_rename` yields finite integer dual functionals on
monomial coefficients of multi-place products of standard and determinant-shifted standard
bideterminants.

Consequently, over every commutative ring `R`, if an additive subgroup `A : AddSubgroup R` contains
every polynomial coefficient of a linear combination of multi-place standard bideterminants
`∏ τ, rename (Sigma.mk τ) b_{U τ}` (where `b_{U τ}` is the standard bideterminant of `U τ`) or of
multi-place determinant-shifted standard bideterminants
`∏ τ, rename (Sigma.mk τ) (Δ_τ ^ d τ * b_{U τ})` with `d τ` full columns of height `N τ` factored
out at each place `τ` (where `Δ_τ` is the minor of the `N τ × n τ` matrix of variables on all rows
and the first `N τ` columns), then `A` contains every scalar coefficient
(`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem` and
`AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem`).

## Main results

* `TauCeti.DualWeylModule.exists_int_dual_coeffs_prod_bideterminant`: finite integer dual
  functionals on monomial coefficients recovering the coordinates of any `ℤ`-linear combination of
  multi-place standard bideterminants.
* `AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem`: multi-place additive-subgroup
  integrality for standard bideterminants over any commutative ring `R`.
* `AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem`: multi-place
  additive-subgroup integrality for determinant-shifted standard bideterminants
  `∏ τ, rename (Sigma.mk τ) (Δ_τ ^ d τ * b_{U τ})` over any commutative ring `R`, where `Δ_τ` is the
  leading `N τ × N τ` minor and `b_{U τ}` is the standard bideterminant of `U τ`.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.

Adapted from `src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.GL.coord_mem_of_coeff_mem`) in
`grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix MvPolynomial Finset

namespace TauCeti.DualWeylModule

/-- Multi-place products of standard bideterminants over `ℤ` admit finite integer dual functionals
on monomial coefficients: there exist a finite set `S` of monomials and `c` such that
`∑ m ∈ S, c T m * coeff m (∏ τ, rename (Sigma.mk τ) b_{U τ}) = if T = U then 1 else 0`, where
`b_{U τ}` is the standard bideterminant of `U τ`. -/
theorem exists_int_dual_coeffs_prod_bideterminant {Φ : Type*} [Fintype Φ] {N n : Φ → ℕ}
    (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))] :
    ∃ (S : Finset ((Σ τ : Φ, Fin (N τ) × Fin (n τ)) →₀ ℕ))
      (c : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ((Σ τ : Φ, Fin (N τ) × Fin (n τ)) →₀ ℕ) → ℤ),
      ∀ T U : ∀ τ, BoundedSSYT (N τ) (μ τ),
        ∑ m ∈ S, c T m *
          (∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m =
          if T = U then 1 else 0 := by
  classical
  exact exists_int_dual_coeffs_prod_rename
    (fun τ u ↦ bideterminant ℤ (μ τ) (hμ τ) (ssytFilling u))
    (fun τ ↦ exists_int_dual_coeffs_bideterminant (N τ) (μ τ) (hμ τ))

/-- **Multi-place additive-subgroup integrality for standard bideterminants.** Over any commutative
ring `R`, if an additive subgroup `A ≤ R` contains every polynomial coefficient of
`∑ U, x U • ∏ τ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))`, then `A`
contains every scalar `x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ)
    {x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R}
    (hx : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m ∈ A)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) : x T ∈ A := by
  let _ (τ : Φ) : DecidableEq (BoundedSSYT (N τ) (μ τ)) := Classical.decEq _
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_prod_bideterminant (N := N) μ hμ
  have hsum_eq :
      ∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U • MvPolynomial.map (Int.castRingHom R)
        (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))) =
      ∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ))) :=
    Finset.sum_congr rfl fun U _ ↦ by simp only [map_prod, map_rename, map_bideterminant]
  exact AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem
    (σ := Σ τ : Φ, Fin (N τ) × Fin (n τ)) (ι := ∀ τ, BoundedSSYT (N τ) (μ τ)) A
    (fun U ↦ ∏ τ : Φ, rename (Sigma.mk τ)
      (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))) hc
    (fun m ↦ by rw [hsum_eq]; exact hx m) T

/-- **Multi-place additive-subgroup integrality for determinant-shifted standard bideterminants.**
Over any commutative ring `R`, if `(μ τ).colLen 0 ≤ N τ ≤ n τ` at every place `τ` and an additive
subgroup `A ≤ R` contains every polynomial coefficient of
`∑ U, x U • ∏ τ, rename (Sigma.mk τ) (Δ_τ ^ d τ * b_{U τ})` (where `Δ_τ` is the minor of the
`N τ × n τ` matrix of variables on all rows and the first `N τ` columns, and `b_{U τ}` is the
standard bideterminant of `U τ`), then `A` contains every scalar `x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n d : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hN : ∀ τ, N τ ≤ n τ)
    {x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R}
    (hx : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
          bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))).coeff m ∈ A)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) : x T ∈ A := by
  let _ (τ : Φ) : DecidableEq (BoundedSSYT (N τ) (μ τ)) := Classical.decEq _
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_prod_rename
    (fun τ u ↦ mvPolynomialMinor ℤ id (Fin.castLE (hN τ)) ^ d τ *
      bideterminant ℤ (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling u))
    (fun τ ↦ exists_int_dual_coeffs_pow_mul_bideterminant (d := d τ) (μ τ) (hμ τ) (hN τ))
  have hsum_eq :
      ∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U • MvPolynomial.map (Int.castRingHom R)
        (∏ τ : Φ, rename (Sigma.mk τ)
          (mvPolynomialMinor ℤ id (Fin.castLE (hN τ)) ^ d τ *
            bideterminant ℤ (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))) =
      ∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
        ∏ τ : Φ, rename (Sigma.mk τ)
          (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
            bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ))) :=
    Finset.sum_congr rfl fun U _ ↦ by
      simp only [map_prod, map_rename, map_mul, map_pow, map_mvPolynomialMinor, map_bideterminant]
  exact AddSubgroup.mem_of_forall_coeff_sum_smul_map_intCast_mem
    (σ := Σ τ : Φ, Fin (N τ) × Fin (n τ)) (ι := ∀ τ, BoundedSSYT (N τ) (μ τ)) A
    (fun U ↦ ∏ τ : Φ, rename (Sigma.mk τ)
      (mvPolynomialMinor ℤ id (Fin.castLE (hN τ)) ^ d τ *
        bideterminant ℤ (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))) hc
    (fun m ↦ by rw [hsum_eq]; exact hx m) T

end TauCeti.DualWeylModule
