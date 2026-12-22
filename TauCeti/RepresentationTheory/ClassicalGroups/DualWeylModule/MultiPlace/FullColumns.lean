/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.MultiPlace
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.FullColumns.Basic

/-!
# Removing full columns at every place

For diagrams `μ τ` with at most `N τ` rows, let `ν τ` be obtained by prepending `d τ`
columns of height `N τ`. Multiplication by the product of the corresponding powers of
full-row minors identifies the multi-place dual Weyl modules of `μ` and `ν`, over every
commutative ring. In particular every polynomial in the latter module admits a unique
quotient in the former module. For square blocks these minors are determinants, so this
identification removes the determinant factors from polynomial semi-invariants after
clearing denominators of regular functions on a product of general linear groups.

The basis is obtained by deleting the forced entries in the full columns of each
semistandard tableau. The construction uses the one-place full-column factorization
and the multi-place standard basis; it does not require the coefficient ring to be a domain.
The theorem `TauCeti.DualWeylModule.prod_rename_bideterminant_eq_prod_pow_mul` factors the
full-row minor powers out of each multi-place standard bideterminant.

## References

* C. De Concini, D. Eisenbud, C. Procesi, *Young diagrams and determinantal varieties*,
  Invent. Math. **56** (1980), 129–165.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

/-- **Multi-place bideterminant with full columns factored out.** If `ν τ` is `μ τ` with `d τ`
columns of full height `N τ` prepended at each place `τ`, then the multi-place standard
bideterminant of shape `ν` equals the product of the `d τ`-th powers of the full-row minors
`Δ_τ(y_τ)` times the multi-place bideterminant of shape `μ` obtained by deleting the full columns
at every place. -/
theorem prod_rename_bideterminant_eq_prod_pow_mul {R : Type*} [CommRing R] {Φ : Type*}
    [Fintype Φ] {N n : Φ → ℕ}
    {μ ν : Φ → YoungDiagram} {d : Φ → ℕ} (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ)
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ) (hN : ∀ τ, N τ ≤ n τ)
    (V : ∀ τ, BoundedSSYT (N τ) (ν τ)) :
    ∏ τ : Φ, rename (Sigma.mk τ)
        (bideterminant R (ν τ) ((hν τ).trans (hN τ)) (ssytFilling (V τ))) =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        ∏ τ : Φ, rename (Sigma.mk τ)
          (bideterminant R (μ τ) ((hμ τ).trans (hN τ))
            (ssytFilling
              (Equiv.piCongrRight (fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ)) V τ)))
      := by
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [bideterminant_ssytFilling_eq_pow_mul (hμ τ) (hν τ) (h τ) (hN τ), map_mul, map_pow,
    Equiv.piCongrRight_apply, Pi.map_apply]

variable (R : Type*) [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N n d : Φ → ℕ} {μ ν : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hν : ∀ τ, (ν τ).colLen 0 ≤ N τ)
    (h : ∀ τ i, i < N τ → (ν τ).rowLen i = (μ τ).rowLen i + d τ)
    (hN : ∀ τ, N τ ≤ n τ)

/-- The basis of the multi-place dual Weyl module with full columns prepended,
indexed by the tableaux before prepending those columns. -/
noncomputable def multiFullColumnsBasis :
    Module.Basis (∀ τ, BoundedSSYT (N τ) (μ τ)) R
      (multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (ν τ).rowLen s)) :=
  (multiStandardBasis R N (fun τ ↦ (hν τ).trans (hN τ))).reindex
    (Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hμ τ) (hν τ) (h τ))

/-- A shifted basis vector is the product of the full-row minor powers times the
corresponding unshifted basis vector. -/
@[simp]
theorem coe_multiFullColumnsBasis (T : ∀ τ, BoundedSSYT (N τ) (μ τ)) :
    (multiFullColumnsBasis R hμ hν h hN T :
        MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        ∏ τ : Φ, rename (Sigma.mk τ)
          (bideterminant R (μ τ) ((hμ τ).trans (hN τ)) (ssytFilling (T τ))) := by
  rw [multiFullColumnsBasis, Module.Basis.reindex_apply, coe_multiStandardBasis,
    prod_rename_bideterminant_eq_prod_pow_mul hμ hν h hN, Equiv.apply_symm_apply]

/-- Multiplication by the product of the full-row minor powers is an equivalence
between the unshifted and shifted multi-place dual Weyl modules. -/
noncomputable def multiFullColumnsEquiv :
    multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s) ≃ₗ[R]
      multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (ν τ).rowLen s) :=
  (multiStandardBasis R N (fun τ ↦ (hμ τ).trans (hN τ))).equiv
    (multiFullColumnsBasis R hμ hν h hN) (Equiv.refl _)

/-- The full-column equivalence acts on polynomials by multiplication by the
product of the full-row minor powers. -/
@[simp]
theorem coe_multiFullColumnsEquiv_apply
    (f : multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s)) :
    (multiFullColumnsEquiv R hμ hν h hN f :
        MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) =
      (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) * f := by
  let b := multiStandardBasis R N (fun τ ↦ (hμ τ).trans (hN τ))
  have hb (T) : multiFullColumnsEquiv R hμ hν h hN (b T) =
      multiFullColumnsBasis R hμ hν h hN T := Module.Basis.equiv_apply _ _ _ _
  rw [← b.sum_repr f, map_sum, Submodule.coe_sum, Submodule.coe_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [map_smul, Submodule.coe_smul, hb, coe_multiFullColumnsBasis, Submodule.coe_smul,
    coe_multiStandardBasis, mul_smul_comm]

/-- Multiplying the quotient supplied by the inverse equivalence recovers the original
polynomial. -/
@[simp]
theorem prod_pow_mul_multiFullColumnsEquiv_symm_apply
    (f : multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (ν τ).rowLen s)) :
    (∏ τ : Φ, rename (Sigma.mk τ) (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) *
        ((multiFullColumnsEquiv R hμ hν h hN).symm f :
          MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R) = f := by
  rw [← coe_multiFullColumnsEquiv_apply R hμ hν h hN, LinearEquiv.apply_symm_apply]

include hμ hν h in
/-- Removing all the prepended full columns gives a unique polynomial in the
unshifted multi-place dual Weyl module. -/
theorem existsUnique_eq_prod_pow_mul_of_mem_multiDualWeylModule_rowLen
    {f : MvPolynomial (Σ τ : Φ, Fin (N τ) × Fin (n τ)) R}
    (hf : f ∈ multiDualWeylModule R N (fun τ s ↦ (ν τ).rowLen s)) :
    ∃! g : multiDualWeylModule R N (fun τ (s : Fin (n τ)) ↦ (μ τ).rowLen s),
      f = (∏ τ : Φ, rename (Sigma.mk τ)
        (mvPolynomialMinor R id (Fin.castLE (hN τ))) ^ d τ) * g := by
  let e := multiFullColumnsEquiv R hμ hν h hN
  refine ⟨e.symm ⟨f, hf⟩, ?_, fun g hg ↦ ?_⟩
  · exact (prod_pow_mul_multiFullColumnsEquiv_symm_apply R hμ hν h hN ⟨f, hf⟩).symm
  · apply e.injective
    apply Subtype.ext
    rw [coe_multiFullColumnsEquiv_apply, ← hg]
    exact (congrArg Subtype.val (e.apply_symm_apply ⟨f, hf⟩)).symm

end TauCeti.DualWeylModule
