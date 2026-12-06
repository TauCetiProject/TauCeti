/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.WeylCharacter.Product

/-!
# Multi-place Schur matrices and product-group representations

Let `Φ` be a finite index type (of places), `N, N' : Φ → ℕ`, and `μ : Φ → YoungDiagram`. Taking
the Kronecker product `Matrix.kroneckerPi` of the one-place Schur matrices
`TauCeti.DualWeylModule.schurMatrix (μ τ) (z τ)` yields the multi-place Schur matrix
`TauCeti.DualWeylModule.prodSchurMatrix μ z` and, for `N' = N` and determinant exponents
`e : Φ → ℤ`, the product-group representation `TauCeti.DualWeylModule.prodSchurRep μ e` from
`∀ τ, GL (Fin (N τ)) R` to `GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`.

This supplies the actual product-group representation object whose character is
`TauCeti.DualWeylModule.prodSchurChar` (in `DualWeylModule.WeylCharacter.Product`), establishing
base change, multiplicativity, homogeneity, diagonal action, and Weyl's character formula directly
on `Matrix.trace (prodSchurRep μ e g)`.

## Main definitions

* `TauCeti.DualWeylModule.prodSchurMatrix`: the multi-place Schur matrix
  `Matrix.kroneckerPi (fun τ ↦ schurMatrix (μ τ) (z τ))`.
* `TauCeti.DualWeylModule.prodSchurRep`: the product-group representation
  `g ↦ (∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g` as a group homomorphism
  `(∀ τ, GL (Fin (N τ)) R) →* GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`.

## Main results

* `TauCeti.DualWeylModule.prodSchurMatrix_apply`: entry formula as the product over `τ` of the
  one-place Schur matrix entries.
* `TauCeti.DualWeylModule.prodSchurMatrix_map`: base change along any ring homomorphism `φ`.
* `TauCeti.DualWeylModule.prodSchurMatrix_one`, `TauCeti.DualWeylModule.prodSchurMatrix_mul`,
  `TauCeti.DualWeylModule.submatrix_prodSchurMatrix_mul_eq_det_pow_smul`,
  `TauCeti.DualWeylModule.prodSchurMatrix_smul`: identity, rectangular multiplicativity,
  right-multiplication with full-column determinant factors, and factorwise homogeneity
  `∏ τ, t τ ^ (μ τ).card`.
* `TauCeti.DualWeylModule.prodSchurMatrix_diagonal`, `TauCeti.DualWeylModule.trace_prodSchurMatrix`,
  `TauCeti.DualWeylModule.trace_prodSchurMatrix_diagonal_mul_prod_det`: diagonal action by
  products of tableau content monomials, trace factorization, and the untwisted Weyl character
  alternant identity for arbitrary (possibly singular) diagonal families.
* `TauCeti.DualWeylModule.coe_prodSchurRep_apply` and
  `TauCeti.DualWeylModule.coe_prodSchurRep_eq_smul_prodSchurMatrix`: matrix formulas for
  `prodSchurRep`.
* `TauCeti.DualWeylModule.trace_prodSchurRep_eq_prodSchurChar` and
  `TauCeti.DualWeylModule.trace_prodSchurRep_mul_prod_det_of_isRoot_charpoly`: the trace of
  `prodSchurRep μ e g` equals `prodSchurChar N μ e g` and satisfies Weyl's character formula.

## References

* C. De Concini, D. Eisenbud, and C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
* K. Akin, D. A. Buchsbaum, and J. Weyman, *Schur functors and Schur complexes*, Adv. Math.
  **44** (1982), 207–278.

Adapted from `src/Lib/GLn/SchurModule/SchurMatrix.lean` (`New.schur_apply_eq_prod`,
`New.schur_map`, `New.schur_one`, `New.schur_mul_left`, `New.schur_smul`, `New.schur_diagonal`,
`New.weylRep`, `New.weyl_character`) in `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

namespace DualWeylModule

section CommRing

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ]
variable {N N' N'' : Φ → ℕ}

/-- The multi-place Schur matrix of a family of rectangular matrices
`z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R`, defined as the Kronecker product of the
one-place Schur matrices `schurMatrix (μ τ) (z τ)`. -/
noncomputable def prodSchurMatrix (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    Matrix (∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  kroneckerPi fun τ ↦ schurMatrix (μ τ) (z τ)

/-- Each entry of `prodSchurMatrix μ z` is the product over `τ` of the corresponding entries of the
one-place Schur matrices `schurMatrix (μ τ) (z τ)`. -/
@[simp]
theorem prodSchurMatrix_apply (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (T : ∀ τ : Φ, BoundedSSYT (N' τ) (μ τ)) (U : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) :
    prodSchurMatrix μ z T U = ∏ τ : Φ, schurMatrix (μ τ) (z τ) (T τ) (U τ) :=
  kroneckerPi_apply _ T U

/-- Base change of `prodSchurMatrix` along any ring homomorphism `φ : R →+* S`. -/
theorem prodSchurMatrix_map {S : Type*} [CommRing S] (μ : Φ → YoungDiagram) (φ : R →+* S)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    (prodSchurMatrix μ z).map φ = prodSchurMatrix μ (fun τ ↦ (z τ).map φ) := by
  rw [prodSchurMatrix, map_kroneckerPi]
  simp only [prodSchurMatrix, schurMatrix_map]

/-- The multi-place Schur matrix of the identity family is the identity matrix. -/
@[simp]
theorem prodSchurMatrix_one (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    prodSchurMatrix μ (fun τ ↦ (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) = 1 := by
  classical
  simp only [prodSchurMatrix, schurMatrix_one, kroneckerPi_one]

/-- Rectangular multiplicativity of `prodSchurMatrix`:
`prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z`. -/
theorem prodSchurMatrix_mul [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (g : ∀ τ : Φ, Matrix (Fin (N'' τ)) (Fin (N' τ)) R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ g τ * z τ) = prodSchurMatrix μ g * prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_mul, kroneckerPi_mul]

/-- Right-multiplication of `prodSchurMatrix` with full columns split off: if for each `τ` the
shape `ν τ` is `μ τ` with `d τ` full columns of height `N τ` prepended, then reindexing the source
tableaux by `BoundedSSYT.fullColumnsEquiv` splits off the determinant factor
`∏ τ, (g τ).det ^ d τ`. -/
theorem submatrix_prodSchurMatrix_mul_eq_det_pow_smul [DecidableEq Φ] {d : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R)
    (g : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    (prodSchurMatrix ν (fun τ ↦ z τ * g τ)).submatrix id
        (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
      (∏ τ : Φ, (g τ).det ^ d τ) •
        ((prodSchurMatrix ν z).submatrix id
            (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm *
          prodSchurMatrix μ g) := by
  have hsub (w : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
      (prodSchurMatrix ν w).submatrix id
          (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm =
        kroneckerPi fun τ ↦ (schurMatrix (ν τ) (w τ)).submatrix id
          (BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)).symm := by
    ext T U
    simp [prodSchurMatrix, kroneckerPi_apply]
  rw [hsub, hsub, prodSchurMatrix, ← kroneckerPi_mul, ← kroneckerPi_smul]
  congr 1
  ext τ T U
  exact congrFun (congrFun (submatrix_schurMatrix_mul_eq_det_pow_smul (hμ τ) (hν τ) (h τ)
    (z τ) (g τ)) T) U

/-- Factorwise homogeneity of `prodSchurMatrix`: scaling the `τ`-th matrix by `t τ` scales
`prodSchurMatrix` by `∏ τ, t τ ^ (μ τ).card`. -/
theorem prodSchurMatrix_smul (μ : Φ → YoungDiagram) (t : Φ → R)
    (z : ∀ τ : Φ, Matrix (Fin (N' τ)) (Fin (N τ)) R) :
    prodSchurMatrix μ (fun τ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ (μ τ).card) • prodSchurMatrix μ z := by
  simp only [prodSchurMatrix, schurMatrix_smul, kroneckerPi_smul]

/-- Diagonal families act diagonally through `prodSchurMatrix`, by the product over `τ` of the
content monomials of the factor tableaux. -/
theorem prodSchurMatrix_diagonal (μ : Φ → YoungDiagram)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (x : ∀ τ : Φ, Fin (N τ) → R) :
    prodSchurMatrix μ (fun τ ↦ diagonal (x τ)) =
      diagonal fun T : ∀ τ : Φ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ : Φ, ∏ a : Fin (N τ), x τ a ^ (T τ).val.content a := by
  ext T U
  by_cases hTU : T = U
  · subst hTU
    simp [prodSchurMatrix_apply, schurMatrix_diagonal]
  · obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hTU
    rw [diagonal_apply_ne _ hTU, prodSchurMatrix_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ τ₀) (by simp [schurMatrix_diagonal, hτ₀])

/-- The trace of `prodSchurMatrix μ z` is the product over `τ` of the factor traces
`trace (schurMatrix (μ τ) (z τ))`. -/
theorem trace_prodSchurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (z : ∀ τ : Φ, Matrix (Fin (N τ)) (Fin (N τ)) R) :
    trace (prodSchurMatrix μ z) = ∏ τ : Φ, trace (schurMatrix (μ τ) (z τ)) := by
  simp only [prodSchurMatrix, trace, diag, kroneckerPi_apply, Fintype.prod_sum]

/-- **Untwisted Weyl character formula for `prodSchurMatrix` on arbitrary diagonal families.**
For any `x : ∀ τ, Fin (N τ) → R` (including singular diagonal matrices), the trace of
`prodSchurMatrix μ (fun τ ↦ diagonal (x τ))` times the product of the Vandermonde alternants equals
the product of the shifted alternants. -/
theorem trace_prodSchurMatrix_diagonal_mul_prod_det [DecidableEq Φ] (μ : Φ → YoungDiagram)
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (x : ∀ τ : Φ, Fin (N τ) → R) :
    trace (prodSchurMatrix μ (fun τ ↦ diagonal (x τ))) *
        ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦ x τ a ^ (N τ - 1 - (b : ℕ))) =
      ∏ τ : Φ, det (of fun a b : Fin (N τ) ↦
        x τ a ^ ((μ τ).rowLen b + (N τ - 1 - b))) := by
  rw [trace_prodSchurMatrix, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun τ _ ↦ trace_schurMatrix_diagonal_mul_det (μ τ) (hμ τ) (x τ)

/-- The multi-place determinant-twisted Schur representation
`g ↦ (∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g` as a group homomorphism from
`∏ τ, GL (Fin (N τ)) R` to `GL (∀ τ, BoundedSSYT (N τ) (μ τ)) R`. -/
noncomputable def prodSchurRep [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] :
    (∀ τ : Φ, GL (Fin (N τ)) R) →* GL (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R)
      map_one' := by simp [kroneckerPi_one]
      map_mul' := fun g h ↦ by
        simp only [Pi.mul_apply, map_mul, Units.val_mul, kroneckerPi_mul] }

/-- Underlying matrix of `prodSchurRep μ e g` as a Kronecker product of one-place `schurRep`
matrices. -/
@[simp]
theorem coe_prodSchurRep_apply [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      kroneckerPi fun τ ↦
        (schurRep (μ τ) (e τ) (g τ) : Matrix (BoundedSSYT (N τ) (μ τ))
          (BoundedSSYT (N τ) (μ τ)) R) := by
  unfold prodSchurRep
  rfl

/-- `prodSchurRep μ e g` equals `(∏ τ, det (g τ) ^ e τ) • prodSchurMatrix μ g`. -/
theorem coe_prodSchurRep_eq_smul_prodSchurMatrix [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) =
      (∏ τ : Φ, ((GeneralLinearGroup.det (g τ) ^ e τ : Rˣ) : R)) •
        prodSchurMatrix μ (fun τ ↦ (g τ : Matrix (Fin (N τ)) (Fin (N τ)) R)) := by
  simp only [coe_prodSchurRep_apply, coe_schurRep_apply, kroneckerPi_smul, prodSchurMatrix]

/-- The trace of the product-group representation `prodSchurRep μ e g` equals
`prodSchurChar N μ e g`. -/
theorem trace_prodSchurRep_eq_prodSchurChar [DecidableEq Φ] (μ : Φ → YoungDiagram) (e : Φ → ℤ)
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))] (g : ∀ τ : Φ, GL (Fin (N τ)) R) :
    trace (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
      (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) = prodSchurChar N μ e g := by
  simp only [coe_prodSchurRep_apply, prodSchurChar_def, trace, diag, kroneckerPi_apply,
    Fintype.prod_sum]

end CommRing

section Domain

variable {R : Type*} [CommRing R] [IsDomain R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]

/-- **Weyl's character formula for `prodSchurRep`.** The trace of the product-group representation
`prodSchurRep μ e g` times the product of the Vandermonde alternants equals the product of the
shifted alternants. -/
theorem trace_prodSchurRep_mul_prod_det_of_isRoot_charpoly (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    (e : Φ → ℤ) [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (g : ∀ τ, GL (Fin (N τ)) R)
    (x : ∀ τ, Fin (N τ) → Rˣ)
    (hg : ∀ τ a, ((g τ : Matrix (Fin (N τ)) (Fin (N τ)) R).charpoly.IsRoot (x τ a))) :
    trace (prodSchurRep μ e g : Matrix (∀ τ : Φ, BoundedSSYT (N τ) (μ τ))
        (∀ τ : Φ, BoundedSSYT (N τ) (μ τ)) R) *
        ∏ τ, det (of fun a b : Fin (N τ) ↦ (x τ a : R) ^ (N τ - 1 - (b : ℕ))) =
      ∏ τ, det (of fun a b : Fin (N τ) ↦
        ((x τ a ^ (e τ + (((μ τ).rowLen b + (N τ - 1 - b) : ℕ) : ℤ)) : Rˣ) : R)) := by
  rw [trace_prodSchurRep_eq_prodSchurChar]
  exact prodSchurChar_mul_prod_det_of_isRoot_charpoly N μ e hμ g x hg

end Domain

end DualWeylModule

end TauCeti
