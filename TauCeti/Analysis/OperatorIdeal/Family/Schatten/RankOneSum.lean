/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching

/-!
# Schatten gauges of finite sums of orthogonal rank-one operators

For orthonormal families `(eᵢ)` in `E` and `(fᵢ)` in `F` and a finite set `s` of indices, the
operator `Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*` is diagonal: its nonzero approximation numbers are the magnitudes
`‖cᵢ‖`, and for `1 ≤ p < ∞`

`‖Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*‖_p = (Σ_{i ∈ s} ‖cᵢ‖^p)^(1/p)`

(`Orthonormal.schattenGauge_sum_smul_rankOne`). Consequently the matrix entries of a bounded
operator `X` along two orthonormal families satisfy
`(Σ_{i ∈ s} ‖⟪fᵢ, X eᵢ⟫‖^p)^(1/p) ≤ ‖X‖_p` (`Orthonormal.sum_enorm_inner_rpow_le_schattenGauge`),
since `Σ_{i ∈ s} ⟪fᵢ, X eᵢ⟫ fᵢ ⊗ eᵢ*` is a pinching of `X`. These two statements reduce trace
duality between Schatten classes to the duality of `ℓᵖ` and `ℓ^q`.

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

omit [CompleteSpace F] in
/-- The approximation numbers of `Σ_{i ∈ s} cᵢ fᵢ ⊗ eᵢ*`, for orthonormal families `(eᵢ)` and
`(fᵢ)`, are the magnitudes `‖cᵢ‖` listed along some enumeration of `s`, followed by zeros. -/
private theorem exists_equiv_singularValue_sum_smul_rankOne (he : Orthonormal 𝕜 e)
    (hf : Orthonormal 𝕜 f) (s : Finset ι) (c : ι → 𝕜) :
    ∃ σ : Fin s.card ≃ s,
      (∀ k : Fin s.card,
        (∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)).singularValue k = ‖c (σ k)‖₊) ∧
      ∀ n, s.card ≤ n → (∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)).singularValue n = 0 := by
  classical
  set D : E →L[𝕜] F := ∑ i ∈ s, c i • rankOne 𝕜 (f i) (e i)
  -- Enumerate `s` with nonincreasing `‖cᵢ‖`.
  set σ : Fin s.card ≃ s :=
    (Tuple.sortDesc fun k ↦ ‖c (s.equivFin.symm k)‖).trans s.equivFin.symm
  have hσ : Antitone fun k ↦ ‖c (σ k)‖ := Tuple.antitone_sortDesc fun k ↦ ‖c (s.equivFin.symm k)‖
  -- Extend `(eᵢ)` to a Hilbert basis of `E`; `D` vanishes on the added vectors.
  obtain ⟨w, b, hw, hb⟩ := he.toSubtypeRange.exists_hilbertBasis_extension
  have hDe {i : ι} (hi : i ∈ s) : D (e i) = c i • f i := by
    simp [D, orthonormal_iff_ite.1 he, hi]
  let π : Fin s.card ↪ w := ⟨fun k ↦ ⟨e (σ k), hw ⟨σ k, rfl⟩⟩, fun k l h ↦ σ.injective <|
    Subtype.ext <| he.linearIndependent.injective <| congrArg Subtype.val h⟩
  have hbπ (k : Fin s.card) : b (π k) = e (σ k) := congrFun hb (π k)
  have hπ (k : Fin s.card) : D (b (π k)) = c (σ k) • f (σ k) := by
    rw [hbπ, hDe (σ k).property]
  have h0 (j : w) (hj : j ∉ Set.range π) : D (b j) = 0 := by
    simp only [D, sum_apply, smul_apply, rankOne_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : π (σ.symm ⟨i, hi⟩) ≠ j := fun h ↦ hj ⟨_, h⟩
    have h : ⟪e i, (j : E)⟫_𝕜 = 0 := by
      simpa only [hbπ, σ.apply_symm_apply, hb] using b.orthonormal.2 hij
    simp [hb, h]
  have hD : Pairwise fun i j ↦ ⟪D (b i), D (b j)⟫_𝕜 = 0 := by
    intro i j hij
    by_cases hi : i ∈ Set.range π
    · by_cases hj : j ∈ Set.range π
      · obtain ⟨k, rfl⟩ := hi
        obtain ⟨l, rfl⟩ := hj
        have hkl : (σ k : ι) ≠ σ l := fun h ↦ hij (congrArg π (σ.injective (Subtype.ext h)))
        simp only [hπ, inner_smul_left, inner_smul_right, hf.2 hkl, mul_zero]
      · simp only [h0 j hj, inner_zero_right]
    · simp only [h0 i hi, inner_zero_left]
  have hnorm (k : Fin s.card) : ‖D (b (π k))‖ = ‖c (σ k)‖ := by
    rw [hπ, norm_smul, hf.1, mul_one]
  refine ⟨σ, fun k ↦ ?_, fun n hn ↦ ?_⟩
  · rw [b.singularValue_eq_of_pairwise_inner_eq_zero hD π (by simpa only [hnorm] using hσ) h0]
    exact NNReal.coe_injective (hnorm k)
  · refine singularValue_eq_zero_of_rank_le (le_trans ?_ (Nat.cast_le.2 hn))
    have hD' : D = ∑ i ∈ s, rankOne 𝕜 (c i • f i) (e i) := by simp [D]
    rw [hD']
    exact rank_sum_rankOne_le s (fun i ↦ c i • f i) e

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
theorem sum_enorm_inner_rpow_le_schattenGauge (hp : p ≠ ∞) (he : Orthonormal 𝕜 e)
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
