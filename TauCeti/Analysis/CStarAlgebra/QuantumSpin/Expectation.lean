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

omit [DecidableEq S] in
private theorem partialTrace_eq_partialTraceRight (h : Λ ⊆ Λ')
    (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    partialTrace h X =
      partialTraceRight (X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm) := by
  ext σ τ
  simp [partialTrace_apply, partialTraceRight_apply]

private def complSdiffEquiv (Λ Λ' : Finset L) : {i : Λ' // (i : L) ∉ Λ} ≃ ↥(Λ' \ Λ) :=
  (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Λ') (· ∉ Λ)).trans
    (Equiv.subtypeEquivRight fun _ => Finset.mem_sdiff.symm)

private theorem submatrix_inclusion_sdiff (h : Λ ⊆ Λ')
    (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) :
    (inclusion Finset.sdiff_subset U).submatrix (configurationEquiv h).symm
        (configurationEquiv h).symm =
      (1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ
        U.submatrix (Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S))
          (Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S)) := by
  ext ⟨σ₀, ζ⟩ ⟨τ₀, η⟩
  simp only [submatrix_apply, inclusion_apply, kronecker_apply, Matrix.one_apply]
  have hagree : (∀ i : Λ', (i : L) ∉ Λ' \ Λ →
      (configurationEquiv h).symm (σ₀, ζ) i = (configurationEquiv h).symm (τ₀, η) i) ↔
      σ₀ = τ₀ := by
    refine ⟨fun H => funext fun i => ?_, fun H i hi => ?_⟩
    · have := H ⟨i.val, h i.property⟩ (by simp [i.property])
      rwa [configurationEquiv_symm_apply_of_mem h (σ₀, ζ) i.property,
        configurationEquiv_symm_apply_of_mem h (τ₀, η) i.property] at this
    · subst H
      have hiΛ : (i : L) ∈ Λ := by
        by_contra hnot; exact hi (Finset.mem_sdiff.2 ⟨i.property, hnot⟩)
      rw [configurationEquiv_symm_apply_of_mem h (σ₀, ζ) hiΛ,
        configurationEquiv_symm_apply_of_mem h (σ₀, η) hiΛ]
  rw [if_congr hagree rfl rfl]
  split_ifs with hστ
  · subst hστ
    rw [one_mul]
    congr 1 <;> ext i
    · exact (configurationEquiv_symm_apply_of_notMem h (σ₀, ζ)
        (i := ⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩) (Finset.mem_sdiff.1 i.property).2).trans
        (by rfl)
    · exact (configurationEquiv_symm_apply_of_notMem h (σ₀, η)
        (i := ⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩) (Finset.mem_sdiff.1 i.property).2).trans
        (by rfl)
  · simp

/-- The normalized partial trace `QuantumSpin.expectation` is contractive in the Euclidean (`ℓ²`)
operator norm: `‖E X‖ ≤ ‖X‖`. -/
theorem norm_expectation_le (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    ‖expectation h X‖ ≤ ‖X‖ := by
  rw [expectation_apply, partialTrace_eq_partialTraceRight h X]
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
  let ec := Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S)
  let Y := X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm
  have hsub : (X - inclusion h (expectation h X)).submatrix
      (configurationEquiv h).symm (configurationEquiv h).symm =
      Y - ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ
        (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ ℂ) := by
    simp only [Y, Matrix.submatrix_sub, Pi.sub_apply, submatrix_inclusion, expectation_apply,
      partialTrace_eq_partialTraceRight h X]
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
