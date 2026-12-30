/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Algebra.Star.Projection.Family
public import TauCeti.Analysis.InnerProductSpace.PosOpValMeasure.Basic
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Idempotent.Sum
import TauCeti.LinearAlgebra.Matrix.StarProjection.Basic

/-!
# Finite-outcome POVMs and finite Naimark dilation

A finite-outcome POVM on `ℂⁿ` is a family `effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ` of
positive semidefinite matrices summing to `1` (`TauCeti.FinitePOVM`).

This file proves the finite-dimensional Naimark dilation theorem in its sharp minimal-dimension
form: every finite family `(E i)` of positive semidefinite matrices over an `RCLike` scalar field
`𝕜` summing to `1` dilates to a mutually orthogonal family of star projections `(Q i)` summing to
`1` on a space of dimension `∑ i, (E i).rank`, via an isometry `V` with `Vᴴ * V = 1` and
`E i = Vᴴ * Q i * V` (`TauCeti.exists_naimark_dilation_matrix`). Conversely, every matrix Naimark
dilation has ambient dimension at least `∑ i, (E i).rank`
(`TauCeti.sum_rank_le_of_naimark_dilation_matrix`), so `∑ i, (E i).rank` is the exact minimal
dilation dimension.

Specializing to `TauCeti.FinitePOVM n outcomes` and bounding each rank by `n` yields
`TauCeti.naimark_dilation_finite` with `m ≤ n * outcomes`. We also connect `FinitePOVM` to the
measurable-space carrier `TauCeti.PosOpValMeasure` via `FinitePOVM.toPosOpValMeasure`.

## Main declarations

* `TauCeti.exists_naimark_dilation_matrix`: minimal matrix Naimark dilation of dimension
  `∑ i, (E i).rank` over any `RCLike` field.
* `TauCeti.sum_rank_le_of_naimark_dilation_matrix`: lower bound `∑ i, (E i).rank ≤ |μ|` on any
  matrix Naimark dilation.
* `TauCeti.FinitePOVM`: finite-outcome POVMs on `ℂⁿ`.
* `TauCeti.FinitePOVM.isHermitian`, `le_one`, `sum_rank_le_mul`, `toPosOpValMeasure`: basic API
  for `FinitePOVM`.
* `TauCeti.naimark_dilation_finite`: finite Naimark dilation with `m ≤ n * outcomes`.

## References

* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press (2002),
  Theorem 4.6.
* M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
  University Press (2000), §2.2.6.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace TauCeti

section MatrixDilation

variable {𝕜 ι κ μ : Type*} [RCLike 𝕜] [Finite ι] [Fintype κ]

/-- Helper: block-coordinate projections indexed by a tag map form a complete orthogonal
projection family on `Fin m`. -/
private theorem isCompleteOrthogonalProjectionFamily_diagonal_tag {m : ℕ}
    (tag : Fin m → κ) :
    IsCompleteOrthogonalProjectionFamily (R := Matrix (Fin m) (Fin m) 𝕜)
      fun i => Matrix.diagonal ({p : Fin m | tag p = i}.indicator 1) := by
  classical
  have hstar (i : κ) :
      IsStarProjection (Matrix.diagonal ({p : Fin m | tag p = i}.indicator (1 : Fin m → 𝕜))) :=
    Matrix.isStarProjection_diagonal_indicator_one _
  refine ⟨⟨⟨fun i => (hstar i).isIdempotentElem, fun i j hij => ?_⟩, ?_⟩,
    fun i => (hstar i).isSelfAdjoint⟩
  · dsimp only
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
    congr 1
    ext p
    by_cases hp : tag p = i <;> simp [hp, hij]
  · ext p q
    by_cases hpq : p = q
    · subst hpq
      simp [Matrix.sum_apply, Set.indicator_apply]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

/-- **Minimal finite-dimensional Naimark dilation**: every finite family `(E i)` of positive
semidefinite matrices summing to `1` is the compression `E i = Vᴴ * Q i * V` of a complete
orthogonal projection family on `Fin (∑ i, (E i).rank)` along an isometry `V` with `Vᴴ * V = 1`. -/
theorem exists_naimark_dilation_matrix [DecidableEq ι] (E : κ → Matrix ι ι 𝕜)
    (hpos : ∀ i, (E i).PosSemidef) (hsum : ∑ i, E i = 1) :
    ∃ (V : Matrix (Fin (∑ i, (E i).rank)) ι 𝕜)
      (Q : κ → Matrix (Fin (∑ i, (E i).rank)) (Fin (∑ i, (E i).rank)) 𝕜),
      Vᴴ * V = 1 ∧ IsCompleteOrthogonalProjectionFamily Q ∧ ∀ i, E i = Vᴴ * Q i * V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  choose A hA using fun i : κ =>
    (hpos i).exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin (E i).rank)
      (by rw [Fintype.card_fin])
  let m : ℕ := ∑ i, (E i).rank
  let e : (Σ i : κ, Fin (E i).rank) ≃ Fin m :=
    (Fintype.equivFin (Σ i : κ, Fin (E i).rank)).trans (finCongr (by simp [m]))
  let V : Matrix (Fin m) ι 𝕜 := Matrix.of fun p j => A (e.symm p).1 (e.symm p).2 j
  let Q : κ → Matrix (Fin m) (Fin m) 𝕜 :=
    fun i => Matrix.diagonal ({p : Fin m | (e.symm p).1 = i}.indicator 1)
  have hQ : IsCompleteOrthogonalProjectionFamily Q :=
    isCompleteOrthogonalProjectionFamily_diagonal_tag (𝕜 := 𝕜) (fun p => (e.symm p).1)
  have hdil (i : κ) : E i = Vᴴ * Q i * V := by
    ext r s
    rw [hA i, Matrix.conjTranspose_mul_diagonal_mul_apply, ← Equiv.sum_comp e, Fintype.sum_sigma]
    have hterm :
        (∑ k : κ, ∑ j : Fin (E k).rank,
            star (V (e ⟨k, j⟩) r) * ({p : Fin m | (e.symm p).1 = i}.indicator 1 (e ⟨k, j⟩)) *
              V (e ⟨k, j⟩) s) =
          ∑ j : Fin (E i).rank,
            star (V (e ⟨i, j⟩) r) * ({p : Fin m | (e.symm p).1 = i}.indicator 1 (e ⟨i, j⟩)) *
              V (e ⟨i, j⟩) s :=
      Finset.sum_eq_single i
        (fun k _ hk => Finset.sum_eq_zero fun j _ => by simp [e.symm_apply_apply, hk])
        (fun h => (h (Finset.mem_univ i)).elim)
    rw [hterm, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hV_eq (k : ι) : V (e ⟨i, j⟩) k = A i j k := by
      change A (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 k = A i j k
      cases h : e.symm (e ⟨i, j⟩) with
      | mk fst snd =>
        have h' : (⟨fst, snd⟩ : Σ i : κ, Fin (E i).rank) = ⟨i, j⟩ :=
          h.symm.trans (e.symm_apply_apply _)
        cases h'
        rfl
    have he : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, he, Set.indicator_of_mem, Pi.one_apply, mul_one,
      Matrix.conjTranspose_apply, hV_eq, RCLike.star_def]
  have hV : Vᴴ * V = 1 := by
    calc Vᴴ * V = Vᴴ * (∑ i, Q i) * V := by rw [hQ.complete, Matrix.mul_one]
      _ = ∑ i, Vᴴ * Q i * V := by simp [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ i, E i := Finset.sum_congr rfl fun i _ => (hdil i).symm
      _ = 1 := hsum
  exact ⟨V, Q, hV, hQ, hdil⟩

/-- **Minimality lower bound**: any matrix Naimark dilation of `(E i)` on an index type `μ` has
cardinality at least `∑ i, (E i).rank`. -/
theorem sum_rank_le_of_naimark_dilation_matrix [Fintype μ] [DecidableEq μ]
    (E : κ → Matrix ι ι 𝕜) (V : Matrix μ ι 𝕜) (Q : κ → Matrix μ μ 𝕜)
    (hQ : ∀ i, IsStarProjection (Q i)) (hsum : ∑ i, Q i = 1)
    (hdil : ∀ i, E i = Vᴴ * Q i * V) :
    ∑ i, (E i).rank ≤ Fintype.card μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hle (i : κ) : (E i).rank ≤ (Q i).rank := by
    rw [hdil i]
    exact (Matrix.rank_mul_le_left (Vᴴ * Q i) V).trans (Matrix.rank_mul_le_right Vᴴ (Q i))
  have hsum_idem : IsIdempotentElem (∑ i, Q i) := hsum ▸ IsIdempotentElem.one
  have hrank_sum : (∑ i, Q i).rank = ∑ i, (Q i).rank :=
    ((Matrix.tfae_orthogonalIdempotents_of_isIdempotentElem_sum Q hsum_idem).out 1 3).mp
      fun i => (hQ i).isIdempotentElem
  rw [hsum, Matrix.rank_one] at hrank_sum
  exact (Finset.sum_le_sum fun i _ => hle i).trans_eq hrank_sum.symm

end MatrixDilation

/-! ## Finite-outcome POVMs on `ℂⁿ` -/

/-- A finite-outcome POVM on `ℂⁿ`: positive semidefinite effects summing to the identity. -/
@[ext]
structure FinitePOVM (n outcomes : ℕ) where
  /-- The effect matrix for each outcome. -/
  effect : Fin outcomes → Matrix (Fin n) (Fin n) ℂ
  /-- Every effect matrix is positive semidefinite. -/
  positive : ∀ i, (effect i).PosSemidef
  /-- The effects sum to the identity matrix. -/
  complete : ∑ i, effect i = 1

namespace FinitePOVM

/-- Every effect of a `FinitePOVM` is Hermitian. -/
theorem isHermitian {n outcomes : ℕ} (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    (M.effect i).IsHermitian :=
  (M.positive i).isHermitian

/-- Every effect of a `FinitePOVM` satisfies `M.effect i ≤ 1`. -/
theorem le_one {n outcomes : ℕ} (M : FinitePOVM n outcomes) (i : Fin outcomes) :
    M.effect i ≤ 1 := by
  rw [← sub_nonneg, ← M.complete, ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    add_sub_cancel_right]
  exact Finset.sum_nonneg fun j _ => (M.positive j).nonneg

/-- The sum of the ranks of the effects of a `FinitePOVM n outcomes` is at most `n * outcomes`. -/
theorem sum_rank_le_mul {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    ∑ i, (M.effect i).rank ≤ n * outcomes := by
  calc ∑ i : Fin outcomes, (M.effect i).rank
      ≤ ∑ _ : Fin outcomes, n :=
        Finset.sum_le_sum fun i _ => by
          simpa using Matrix.rank_le_card_height (M.effect i)
    _ = n * outcomes := by simp [mul_comm]

/-- Helper: diagonal matrix elements of a `FinitePOVM`'s effect sum match the weighted sum of
Dirac measures. -/
private theorem inner_toPosOpValMeasure_effect {n outcomes : ℕ} (M : FinitePOVM n outcomes)
    (B : Set (Fin outcomes)) (ξ : EuclideanSpace ℂ (Fin n)) :
    ⟪ξ, (letI := Classical.decPred (· ∈ B)
      ∑ i ∈ Finset.univ.filter (· ∈ B), (M.effect i).toEuclideanLin.toContinuousLinearMap) ξ⟫_ℂ =
      (((∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) B).toReal : ℂ) := by
  classical
  have hquad (i : Fin outcomes) : 0 ≤ ⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ := by
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (M.positive i)).2 ξ.ofLp
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, dotProduct_comm] using hv
  have hmeas :
      (∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) B =
      ∑ i : Fin outcomes,
        ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re *
          Set.indicator B 1 i := by
    simp [sum_apply, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [hmeas, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by by_cases hi : i ∈ B <;> simp [hi]))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Complex.nonneg_iff.mp (hquad _)).1]
  rw [sum_apply, inner_sum, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · simp only [hi, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, ENNReal.toReal_one,
      Complex.ofReal_one, mul_one, LinearMap.coe_toContinuousLinearMap']
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hquad i)).2.symm
  · simp [hi]

/-- Interpret a `FinitePOVM n outcomes` as a `PosOpValMeasure` on `Fin outcomes` with the discrete
measurable space, acting on `EuclideanSpace ℂ (Fin n)`. -/
def toPosOpValMeasure {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    PosOpValMeasure (Fin outcomes) (EuclideanSpace ℂ (Fin n)) where
  effect B _ :=
    letI := Classical.decPred (· ∈ B)
    ∑ i ∈ Finset.univ.filter (· ∈ B), (M.effect i).toEuclideanLin.toContinuousLinearMap
  diag ξ := ∑ i : Fin outcomes,
    ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re • MeasureTheory.Measure.dirac i
  diag_finite ξ := by
    have (i : Fin outcomes) : MeasureTheory.IsFiniteMeasure
        (ENNReal.ofReal (⟪ξ, (M.effect i).toEuclideanLin ξ⟫_ℂ).re •
          MeasureTheory.Measure.dirac i) :=
      (MeasureTheory.Measure.dirac i).smul_finite ENNReal.ofReal_ne_top
    infer_instance
  inner_effect B _ ξ := M.inner_toPosOpValMeasure_effect B ξ
  effect_univ := by
    classical
    ext ξ i
    have hsum : (∑ c : Fin outcomes, M.effect c) *ᵥ ξ.ofLp = ξ.ofLp := by
      rw [M.complete, Matrix.one_mulVec]
    have hi := congrFun hsum i
    simpa [Finset.filter_true_of_mem, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.sum_mulVec] using hi

end FinitePOVM

/-- **Finite Naimark dilation**: every `FinitePOVM n outcomes` is the compression of a finite PVM
on `ℂᵐ` by an isometry `V : Matrix (Fin m) (Fin n) ℂ`, with `m ≤ n * outcomes`. -/
theorem naimark_dilation_finite {n outcomes : ℕ} (M : FinitePOVM n outcomes) :
    ∃ (m : ℕ) (V : Matrix (Fin m) (Fin n) ℂ) (Q : Fin outcomes → Matrix (Fin m) (Fin m) ℂ),
      m ≤ n * outcomes ∧ Vᴴ * V = 1 ∧ (∀ i, IsStarProjection (Q i)) ∧ ∑ i, Q i = 1 ∧
        ∀ i, M.effect i = Vᴴ * Q i * V := by
  obtain ⟨V, Q, hV, hQ, hdil⟩ :=
    exists_naimark_dilation_matrix M.effect M.positive M.complete
  exact ⟨∑ i, (M.effect i).rank, V, Q, M.sum_rank_le_mul, hV, hQ.isStarProjection, hQ.complete,
    hdil⟩

end TauCeti
