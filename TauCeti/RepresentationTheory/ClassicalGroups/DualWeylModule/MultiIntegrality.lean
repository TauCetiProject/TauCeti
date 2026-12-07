/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

import TauCeti.Algebra.MvPolynomial.Rename
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Integrality

/-!
# Multi-place integer dual functionals and additive-subgroup integrality

For a finite index type `Φ` of places, dimensions `N, n : Φ → ℕ`, and Young diagrams
`μ : Φ → YoungDiagram` with `(μ τ).colLen 0 ≤ n τ`, taking the product over `τ : Φ` of the
one-place integer dual functionals (`TauCeti.DualWeylModule.exists_int_dual_coeffs_bideterminant`)
yields finite integer dual functionals on monomial coefficients of multi-place products of standard
bideterminants (`TauCeti.DualWeylModule.exists_int_dual_coeffs_prod_bideterminant`).

Consequently, over every commutative ring `R`, if an additive subgroup `A : AddSubgroup R` contains
every polynomial coefficient of a linear combination of multi-place standard bideterminants (or of
multi-place determinant-shifted standard bideterminants with `d τ` full columns of height `N τ`
factored out at each place `τ`), then `A` contains every scalar coefficient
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
  `∏ τ, rename (Sigma.mk τ) (Δ_τ ^ d τ * b_{U τ})` over any commutative ring `R`.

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
`∑ m ∈ S, c T m * coeff m (∏ τ, rename (Sigma.mk τ) (b_{U τ})) = if T = U then 1 else 0`. -/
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
  have h1 : ∀ τ : Φ, ∃ (Sτ : Finset (Fin (N τ) × Fin (n τ) →₀ ℕ))
      (cτ : BoundedSSYT (N τ) (μ τ) → (Fin (N τ) × Fin (n τ) →₀ ℕ) → ℤ),
      ∀ t u : BoundedSSYT (N τ) (μ τ),
        ∑ m ∈ Sτ, cτ t m * (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling u)).coeff m =
          if t = u then 1 else 0 :=
    fun τ ↦ exists_int_dual_coeffs_bideterminant (N τ) (μ τ) (hμ τ)
  choose Sτ cτ hcτ using h1
  refine ⟨(Fintype.piFinset Sτ).image Finsupp.sigmaFinsuppEquivPiFinsupp.symm,
    fun T m ↦ ∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp m τ), fun T U ↦ ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Finsupp.sigmaFinsuppEquivPiFinsupp.symm.injective h)]
  have hterm (d : ∀ τ : Φ, Fin (N τ) × Fin (n τ) →₀ ℕ) :
      (∏ τ : Φ, cτ τ (T τ) (Finsupp.sigmaFinsuppEquivPiFinsupp
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) τ)) *
        (∏ τ : Φ, rename (Sigma.mk τ)
          (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff
          (Finsupp.sigmaFinsuppEquivPiFinsupp.symm d) =
      ∏ τ : Φ, cτ τ (T τ) (d τ) *
        (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ))).coeff (d τ) := by
    rw [coeff_prod_rename_sigma, Equiv.apply_symm_apply, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Finset.prod_univ_sum Sτ
    (fun τ m ↦ cτ τ (T τ) m * (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ))).coeff m)]
  simp_rw [hcτ, Finset.prod_boole]
  by_cases hTU : T = U
  · subst hTU; simp
  · have hne : ¬ ∀ τ : Φ, T τ = U τ := fun h ↦ hTU (funext h)
    simp [hTU, hne]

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
  classical
  obtain ⟨S, c, hc⟩ := exists_int_dual_coeffs_prod_bideterminant μ hμ
  have hcoeff (m : (Σ τ : Φ, Fin (N τ) × Fin (n τ)) →₀ ℕ) :
      (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
        ∏ τ : Φ, rename (Sigma.mk τ)
          (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m =
        ∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ),
          (∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m • x U := by
    rw [coeff_sum]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hmap : MvPolynomial.map (Int.castRingHom R)
        (∏ τ : Φ, rename (Sigma.mk τ) (bideterminant ℤ (μ τ) (hμ τ) (ssytFilling (U τ)))) =
        ∏ τ : Φ, rename (Sigma.mk τ) (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ))) := by
      simp [map_prod, map_rename, map_bideterminant]
    rw [smul_eq_C_mul, coeff_C_mul, ← hmap, coeff_map]
    simp [mul_comm]
  have hsum : ∑ m ∈ S, c T m • (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant R (μ τ) (hμ τ) (ssytFilling (U τ)))).coeff m = x T := by
    simp_rw [hcoeff, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← smul_assoc, smul_eq_mul, ← Finset.sum_smul, hc]
    simp
  rw [← hsum]
  exact A.sum_mem fun m _ ↦ A.zsmul_mem (hx m) (c T m)

/-- **Multi-place additive-subgroup integrality for determinant-shifted standard bideterminants.**
Over any commutative ring `R`, if `(μ τ).colLen 0 ≤ N τ ≤ n τ` at every place `τ` and an additive
subgroup `A ≤ R` contains every polynomial coefficient of
`∑ U, x U • ∏ τ, rename (Sigma.mk τ) (Δ_τ ^ d τ * b_{U τ})`, then `A` contains every scalar
`x T`. -/
theorem _root_.AddSubgroup.mem_of_forall_coeff_sum_smul_prod_pow_mul_bideterminant_mem {R : Type*}
    [CommRing R] (A : AddSubgroup R) {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n d : Φ → ℕ}
    {μ : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hN : ∀ τ, N τ ≤ n τ)
    {x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R}
    (hx : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (μ τ), x U •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
          bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (U τ)))).coeff m ∈ A)
    (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) : x T ∈ A := by
  let ν : Φ → YoungDiagram := fun τ ↦
    YoungDiagram.ofRowLensFin (fun i : Fin (N τ) ↦ (μ τ).rowLen i + d τ)
      (fun _ _ h ↦ Nat.add_le_add_right ((μ τ).rowLen_anti _ _ h) (d τ))
  have hν : ∀ τ, (ν τ).colLen 0 ≤ N τ := fun τ ↦ YoungDiagram.colLen_zero_ofRowLensFin_le _ _
  have hrow : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ := fun τ i hi ↦
    YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  let e := Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (hrow τ)
  have hx' : ∀ m, (∑ U : ∀ τ, BoundedSSYT (N τ) (ν τ), x (e U) •
      ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (U τ)))).coeff m ∈ A := by
    intro m
    have hEq : ∑ U : ∀ τ, BoundedSSYT (N τ) (ν τ), x (e U) •
          ∏ τ : Φ, rename (Sigma.mk τ)
            (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (U τ))) =
        ∑ T' : ∀ τ, BoundedSSYT (N τ) (μ τ), x T' •
          ∏ τ : Φ, rename (Sigma.mk τ)
            (mvPolynomialMinor R id (Fin.castLE (hN τ)) ^ d τ *
              bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (T' τ))) := by
      refine Fintype.sum_equiv e _ _ fun U ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [bideterminant_ssytFilling_eq_pow_mul (hμ τ) (hν τ) (hrow τ) (hN τ),
        Equiv.piCongrRight_apply, Pi.map_apply]
    rw [hEq]
    exact hx m
  simpa [e] using
    A.mem_of_forall_coeff_sum_smul_prod_bideterminant_mem (fun τ ↦ (hν τ).trans (hN τ)) hx'
      (e.symm T)

end TauCeti.DualWeylModule
