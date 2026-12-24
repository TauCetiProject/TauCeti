/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching

/-!
# Schatten gauges of finite sums of orthogonal rank-one operators

For orthonormal families `(eᵢ)` in `E` and `(fᵢ)` in `F` and a finite set `s` of indices, the
operator `Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*` is diagonal: its nonzero approximation numbers are the nonzero
magnitudes `‖cᵢ‖` (`Orthonormal.exists_equiv_singularValue_sum_smul_rankOne`), and for
`1 ≤ p < ∞`

`‖Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*‖_p = (Σ_{i ∈ s} ‖cᵢ‖^p)^(1/p)`

(`Orthonormal.schattenGauge_sum_smul_rankOne`). Consequently the matrix entries of a bounded
operator `X` along two orthonormal families satisfy
`(Σ_{i ∈ s} ‖⟪fᵢ, X eᵢ⟫‖^p)^(1/p) ≤ ‖X‖_p`
(`Orthonormal.rpow_sum_enorm_inner_rpow_le_schattenGauge`), since
`Σ_{i ∈ s} ⟪fᵢ, X eᵢ⟫ fᵢ ⊗ eᵢ*` is a pinching of `X`. These two statements reduce trace duality
between Schatten classes to the duality of `ℓᵖ` and `ℓ^q`.

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace Orthonormal

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  {e : ι → E} {f : ι → F}

/-- **Schatten gauge of an orthogonal sum of rank-one operators.** For orthonormal families `(eᵢ)`
and `(fᵢ)` and `1 ≤ p < ∞`, `‖Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*‖_p = (Σ_{i ∈ s} ‖cᵢ‖^p)^(1/p)`. -/
theorem schattenGauge_sum_smul_rankOne (hp : p ≠ ∞) (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) (s : Finset ι) (c : ι → 𝕜) :
    schattenGauge p (∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)) =
      (∑ i ∈ s, ‖c i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  obtain ⟨σ, hσ, hσ0⟩ := he.exists_equiv_singularValue_sum_smul_rankOne hf s c
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [schattenGauge_eq_tsum_of_ne_top p hp, tsum_eq_sum (s := Finset.range s.card) fun n hn ↦ by
    simp [hσ0 n (by simpa using hn), hp0], Finset.sum_range]
  simp only [hσ, ← eNorm_eq_nnNorm]
  rw [σ.sum_comp fun i : s ↦ ‖c i‖ₑ ^ p.toReal, s.sum_coe_sort fun i ↦ ‖c i‖ₑ ^ p.toReal]

/-- **Matrix entries along orthonormal families.** For orthonormal families `(eᵢ)` and `(fᵢ)` and
`1 ≤ p < ∞`, `(Σ_{i ∈ s} ‖⟪fᵢ, X eᵢ⟫‖^p)^(1/p) ≤ ‖X‖_p`. -/
theorem rpow_sum_enorm_inner_rpow_le_schattenGauge (hp : p ≠ ∞) (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) (s : Finset ι) (X : E →L[𝕜] F) :
    (∑ i ∈ s, ‖⟪f i, X (e i)⟫_𝕜‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ schattenGauge p X := by
  rw [← he.schattenGauge_sum_smul_rankOne p hp hf]
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)) <|
    (schattenGauge_sum_smul_comp_comp_le p (P := fun i ↦ rankOne 𝕜 (f i) (f i))
      (Q := fun i ↦ rankOne 𝕜 (e i) (e i)) (fun i _ ↦ isStarProjection_rankOne_self (hf.1 i))
      (hf.pairwise_isStarOrtho_rankOne.set_pairwise _)
      (fun i _ ↦ isStarProjection_rankOne_self (he.1 i))
      (he.pairwise_isStarOrtho_rankOne.set_pairwise _) (c := 1) (M := 1)
      (fun _ _ ↦ by simp) X).trans_eq (by simp)
  ext x
  simp [smul_smul, mul_comm]

end Orthonormal
