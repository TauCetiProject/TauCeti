/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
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

An operator of rank at most one has a single approximation number, so all its Schatten gauges,
including the compact endpoint, are its operator norm (`TauCeti.schattenGauge_of_rank_le_one`). In
particular `‖x ⊗ y*‖_p = ‖x‖ ‖y‖` for every `p` (`TauCeti.schattenGauge_rankOne`).

## References

* B. Simon, *Trace Ideals and Their Applications*, second edition, AMS, 2005, Chapter 2.
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every Schatten gauge of an operator of rank at most one is its operator norm. -/
theorem schattenGauge_of_rank_le_one {X : E →L[𝕜] F} (hX : X.rank ≤ 1) :
    schattenGauge p X = ‖X‖ₑ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · exact schattenGauge_top_of_rank_le (k := 1) (by simpa using hX)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  rw [schattenGauge_eq_tsum_of_ne_top p hp, tsum_eq_single 0 fun n hn ↦ ?_,
    X.singularValue_zero, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
    eNorm_eq_nnNorm]
  rw [X.singularValue_eq_zero_of_rank_le
    (hX.trans (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)), ENNReal.coe_zero,
    ENNReal.zero_rpow_of_pos hp0]

/-- Every Schatten gauge of the rank-one operator `z ↦ ⟪y, z⟫ x` is `‖x‖ ‖y‖`. -/
@[simp]
theorem schattenGauge_rankOne (x : F) (y : E) :
    schattenGauge p (rankOne 𝕜 x y) = ‖x‖ₑ * ‖y‖ₑ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [schattenGauge_eq_zero_iff]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [schattenGauge_eq_zero_iff]
  rw [schattenGauge_of_rank_le_one p (rank_rankOne hx hy).le, eNorm_rankOne]

end TauCeti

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
