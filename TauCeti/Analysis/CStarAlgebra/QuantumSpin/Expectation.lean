/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.Trace.Partial

/-!
# Operator-norm bounds and localization for quantum spin conditional expectations

For finite regions `Λ ⊆ Λ'` of a site set `L`, with single-site basis `S` and local matrix
algebras `A_Λ = Matrix (Λ → S) (Λ → S) ℂ` carrying the Euclidean (`ℓ²`) operator norm, the
normalized partial trace `QuantumSpin.expectation h : A_Λ' → A_Λ` is norm-contractive
(`QuantumSpin.norm_expectation_le`).

Moreover, if an observable `X ∈ A_Λ'` satisfies `‖[X, ι_{Λ' \ Λ} U]‖ ≤ ε` for every unitary `U`
supported on `Λ' \ Λ`, then `‖X - ι_Λ (expectation h X)‖ ≤ ε`
(`QuantumSpin.norm_sub_inclusion_expectation_le`). This follows by transferring the unitary
commutator localization bound for `Matrix.partialTraceRight` along `configurationEquiv h`.

## Main results

* `QuantumSpin.norm_expectation_le`: `‖expectation h X‖ ≤ ‖X‖`.
* `QuantumSpin.norm_sub_inclusion_expectation_le`: unitary-commutator localization by the
  conditional expectation `ι_Λ (expectation h X)`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, (7.12)–(7.13), p. 37.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

namespace TauCeti.QuantumSpin

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

/-- The normalized partial trace `QuantumSpin.expectation` is contractive in the Euclidean (`ℓ²`)
operator norm: `‖E X‖ ≤ ‖X‖`. -/
theorem norm_expectation_le (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    ‖expectation h X‖ ≤ ‖X‖ := by
  rw [expectation_apply, partialTrace_def]
  exact (Matrix.l2_opNorm_inv_card_smul_partialTraceRight_le _).trans_eq
    (Matrix.l2_opNorm_submatrix_equiv X (configurationEquiv h).symm (configurationEquiv h).symm)

/-- **Conditional-expectation localization.** If an observable `X` on `Λ'` satisfies
`‖[X, ι_{Λ' \ Λ} U]‖ ≤ ε` for every unitary `U` supported on `Λ' \ Λ`, then `X` lies within `ε`
of its conditional expectation `ι_Λ (expectation h X)` in the Euclidean (`ℓ²`) operator norm. -/
theorem norm_sub_inclusion_expectation_le (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) ℂ) {ε : ℝ}
    (hε : ∀ U : unitary (Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ),
      ‖X * inclusion Finset.sdiff_subset (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) -
        inclusion Finset.sdiff_subset (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) * X‖ ≤ ε) :
    ‖X - inclusion h (expectation h X)‖ ≤ ε := by
  let ec := Equiv.arrowCongr (Equiv.Finset.subtypeNotMemEquivSdiff Λ' Λ) (.refl S)
  let Y := X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm
  have hsub : (X - inclusion h (expectation h X)).submatrix
      (configurationEquiv h).symm (configurationEquiv h).symm =
      Y - ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ
        (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ ℂ) := by
    simp only [Y, Matrix.submatrix_sub, Pi.sub_apply, submatrix_inclusion, expectation_apply,
      partialTrace_def]
  rw [← Matrix.l2_opNorm_submatrix_equiv _ (configurationEquiv h).symm (configurationEquiv h).symm,
    hsub]
  refine Matrix.l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le Y fun V => ?_
  let U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ := V.val.submatrix ec.symm ec.symm
  have hUmem : U ∈ unitary (Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) :=
    Matrix.submatrix_equiv_mem_unitary.mpr V.property
  have hinc := submatrix_inclusion_sdiff (S := S) h U
  rw [show U.submatrix ec ec = (V : Matrix _ _ ℂ) by
    ext σ τ; simp only [submatrix_apply, U]; rw [ec.symm_apply_apply, ec.symm_apply_apply]] at hinc
  have hcomm :
      Y * ((1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) -
        ((1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) * Y =
      (X * inclusion Finset.sdiff_subset U - inclusion Finset.sdiff_subset U * X).submatrix
        (configurationEquiv h).symm (configurationEquiv h).symm := by
    simp only [Y, Matrix.submatrix_sub, Pi.sub_apply,
      ← submatrix_mul_equiv _ _ _ (configurationEquiv h).symm, hinc]
  rw [hcomm, Matrix.l2_opNorm_submatrix_equiv _ (configurationEquiv h).symm
    (configurationEquiv h).symm]
  exact hε ⟨U, hUmem⟩

end TauCeti.QuantumSpin
