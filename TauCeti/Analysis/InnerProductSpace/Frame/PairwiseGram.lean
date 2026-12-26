/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Gram

/-!
# Frame inequalities from pairwise Gram bounds

A nearly tight frame of linear maps `A i : E i →ₗ[𝕜] H` is described by two inequalities: a bound
on the summed Gram defects `A i† A i - 1`, and a bound on the second moment of the frame operator
`Q = ∑ i, A i A i†`. This file derives the second-moment bound from bounds on each pair
`A i† A j` with `i ≠ j`, the bound on the summed Gram defects, and lower bounds for the total source
dimension, so that the rank bound for nearly tight frames applies to such families.

## Main results

* `TauCeti.sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram`: a bound for `‖Q‖_F²`.
* `TauCeti.finrank_mul_sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram`: the second-moment
  inequality `dim H ‖Q‖_F² ≤ C (re (tr Q))²` with an explicit constant `C`.
* `TauCeti.finrank_mul_sq_frobenius_sum_comp_adjoint_le_one_add_five_mul`: `C = 1 + 5 ϖ` for
  small parameters.
* `TauCeti.finrank_orthogonal_iSup_map_le_of_pairwise_gram`: the resulting rank bound.

## References

The two frame inequalities are the hypotheses of the rank estimate for nearly tight frames in
Levent Alpöge's `Formalism.HN.FrameLA1` in [`StatementFrameF.lean`][alpoege].

Alpöge's `Formalism.LFunctionChainParameters.MatrixLatticeEstimates.InputSG`, in
[`FrameTraceRatioFinEquiv.lean`][alpoege-pairwise], assumes the pairwise Gram bounds, a bound on
each Gram defect and the bound for `dim H`, with the same parameters `D*`, `η₀`, `η₁`, `e₀`. Here
the bounds on the single defects are weakened to the bound on their sum. The
range `η₀, η₁, √e₀ ≤ ϖ / 2` and the constant `5 ϖ` occur in `JointARam` of the same file, which uses
`InputSG` for a slope estimate.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/HarderNarasimhan/StatementFrameF.lean
[alpoege-pairwise]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/SizeWindowBrackets/FrameTraceRatioFinEquiv.lean
-/

public section

open Module LinearMap Finset
open TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)]

namespace TauCeti

/-- Let `d i = dim (E i)` and `R = ∑ i, d i`. Assume `0 ≤ D'`, `-1 ≤ η₀`,
`‖A i† A j‖_F² ≤ (1 + η₀) d i d j / D'` for all `i ≠ j`, and `∑ i, ‖A i† A i - 1‖_F² ≤ e₀ R`.
Then `‖∑ i, A i A i†‖_F² ≤ (1 + η₀) R² / D' + (1 + √e₀)² R`. -/
theorem sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram (A : ∀ i, E i →ₗ[𝕜] H)
    {D' η₀ e₀ : ℝ} (hD' : 0 ≤ D') (hη₀ : -1 ≤ η₀)
    (hpair : ∀ i j, i ≠ j → frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
      (1 + η₀) * ((finrank 𝕜 (E i) : ℝ) * (finrank 𝕜 (E j) : ℝ)) / D')
    (hgram : ∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e₀ * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η₀) * (∑ i, (finrank 𝕜 (E i) : ℝ)) ^ 2 / D' +
        (1 + √e₀) ^ 2 * ∑ i, (finrank 𝕜 (E i) : ℝ) := by
  classical
  set d := fun i ↦ (finrank 𝕜 (E i) : ℝ)
  have hd (i : ι) : 0 ≤ d i := Nat.cast_nonneg _
  have hη : 0 ≤ 1 + η₀ := by linarith
  have hrow (i : ι) : ∑ j, frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
      (∑ j, (1 + η₀) * (d i * d j) / D') +
        frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i) ^ 2 := by
    have hoff : ∑ j ∈ univ.erase i, frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
        ∑ j, (1 + η₀) * (d i * d j) / D' :=
      (sum_le_sum fun j hj ↦ hpair i j (ne_of_mem_erase hj).symm).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ ↦
          div_nonneg (mul_nonneg hη (mul_nonneg (hd i) (hd j))) hD')
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_add hoff le_rfl
  rw [sq_frobenius_sum_comp_adjoint A univ]
  refine (sum_le_sum fun i _ ↦ hrow i).trans ?_
  rw [sum_add_distrib]
  refine (add_le_add le_rfl (sum_sq_frobenius_le_of_sum_sq_frobenius_sub_one_le
    (fun i ↦ (A i).adjoint ∘ₗ A i) hgram)).trans_eq ?_
  simp only [← sum_div, ← mul_sum, ← sum_mul]
  ring

/-- **Frame inequality from pairwise Gram bounds.** Let `d i = dim (E i)`, `R = ∑ i, d i` and
`Q = ∑ i, A i A i†`. Assume `0 < D'`, `e₀ < 1`, `-1 ≤ η₀`,
`‖A i† A j‖_F² ≤ (1 + η₀) d i d j / D'` for all `i ≠ j`, `∑ i, ‖A i† A i - 1‖_F² ≤ e₀ R`,
`dim H ≤ (1 + η₁) D'` and `D' ≤ ϖ R`. Then
`dim H ‖Q‖_F² ≤ C (re (tr Q))²` with
`C = (1 + η₁) (1 + η₀ + (1 + √e₀)² ϖ) / (1 - √e₀)²`.

This is the second-moment hypothesis of
`TauCeti.finrank_orthogonal_iSup_map_le_of_frame_defect` with `η = C - 1`. That rank bound does
not ask for `0 ≤ η`, so no maximum with `0` is taken. -/
theorem finrank_mul_sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram
    (A : ∀ i, E i →ₗ[𝕜] H) {D' ϖ η₀ η₁ e₀ : ℝ} (hD' : 0 < D') (he₀ : e₀ < 1)
    (hη₀ : -1 ≤ η₀)
    (hpair : ∀ i j, i ≠ j → frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
      (1 + η₀) * ((finrank 𝕜 (E i) : ℝ) * (finrank 𝕜 (E j) : ℝ)) / D')
    (hgram : ∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e₀ * ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hdim : (finrank 𝕜 H : ℝ) ≤ (1 + η₁) * D')
    (hR : D' ≤ ϖ * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η₁) * (1 + η₀ + (1 + √e₀) ^ 2 * ϖ) / (1 - √e₀) ^ 2 *
        (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2 := by
  have hQ := sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram A hD'.le hη₀ hpair hgram
  have hmass := (one_sub_sqrt_mul_sum_finrank_le_sum_sq_frobenius A hgram).trans_eq
    (re_trace_sum_comp_adjoint_eq_sum_sq_frobenius A univ).symm
  set R := ∑ i, (finrank 𝕜 (E i) : ℝ)
  set t := RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))
  set F := frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint)
  have hR₀ : 0 ≤ R := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hϖ : 0 ≤ ϖ := (pos_of_mul_pos_left (hD'.trans_le hR) hR₀).le
  have hδ : 0 < 1 - √e₀ := sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by rwa [one_pow]))
  have hη : 0 ≤ 1 + η₀ := by linarith
  have hη₁ : 0 ≤ 1 + η₁ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hdim) hD'
  have hsecond : D' * F ^ 2 ≤ (1 + η₀ + (1 + √e₀) ^ 2 * ϖ) * R ^ 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hQ hD'.le
    have h₂ := mul_le_mul_of_nonneg_left hR (mul_nonneg (sq_nonneg (1 + √e₀)) hR₀)
    rw [mul_add, mul_div_cancel₀ _ hD'.ne'] at h₁
    linarith only [h₁, h₂]
  calc (finrank 𝕜 H : ℝ) * F ^ 2 ≤ (1 + η₁) * D' * F ^ 2 := by gcongr
    _ = (1 + η₁) * (D' * F ^ 2) := mul_assoc _ _ _
    _ ≤ (1 + η₁) * ((1 + η₀ + (1 + √e₀) ^ 2 * ϖ) * R ^ 2) := by gcongr
    _ = (1 + η₁) * (1 + η₀ + (1 + √e₀) ^ 2 * ϖ) / (1 - √e₀) ^ 2 *
        ((1 - √e₀) * R) ^ 2 := by field_simp
    _ ≤ _ := by gcongr

/-- **Frame inequality for small pairwise parameters.** Let `d i = dim (E i)`, `R = ∑ i, d i` and
`Q = ∑ i, A i A i†`. Assume `0 < D'`, `ϖ ≤ 1 / 4`, `η₀ ≤ ϖ / 2`, `η₁ ≤ ϖ / 2`,
`√e₀ ≤ ϖ / 2`, `‖A i† A j‖_F² ≤ (1 + η₀) d i d j / D'` for all `i ≠ j`,
`∑ i, ‖A i† A i - 1‖_F² ≤ e₀ R`, `dim H ≤ (1 + η₁) D'` and `D' ≤ ϖ R`. Then
`dim H ‖Q‖_F² ≤ (1 + 5 ϖ) (re (tr Q))²`. -/
theorem finrank_mul_sq_frobenius_sum_comp_adjoint_le_one_add_five_mul
    (A : ∀ i, E i →ₗ[𝕜] H) {D' ϖ η₀ η₁ e₀ : ℝ} (hD' : 0 < D') (hϖ : ϖ ≤ 1 / 4)
    (hη₀ϖ : η₀ ≤ ϖ / 2) (hη₁ϖ : η₁ ≤ ϖ / 2) (he₀ϖ : √e₀ ≤ ϖ / 2)
    (hpair : ∀ i j, i ≠ j → frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
      (1 + η₀) * ((finrank 𝕜 (E i) : ℝ) * (finrank 𝕜 (E j) : ℝ)) / D')
    (hgram : ∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e₀ * ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hdim : (finrank 𝕜 H : ℝ) ≤ (1 + η₁) * D')
    (hR : D' ≤ ϖ * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + 5 * ϖ) * (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2 := by
  have hϖ₀ : 0 ≤ ϖ := by linarith [Real.sqrt_nonneg e₀]
  have hsqrt : √e₀ < 1 := by linarith
  have he₀ : e₀ < 1 := by simpa using (Real.sqrt_lt' one_pos).1 hsqrt
  have hpair' (i j : ι) (hij : i ≠ j) :
      frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
        (1 + ϖ / 2) * ((finrank 𝕜 (E i) : ℝ) * (finrank 𝕜 (E j) : ℝ)) / D' :=
    (hpair i j hij).trans (by gcongr)
  refine (finrank_mul_sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram A hD' he₀
    (by linarith) hpair' hgram hdim hR).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hδ : 0 < 1 - √e₀ := sub_pos.2 hsqrt
  have hhalf : 0 ≤ 1 - ϖ / 2 := by linarith
  have : 0 ≤ 1 + ϖ / 2 + (1 + √e₀) ^ 2 * ϖ :=
    add_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hϖ₀)
  rw [div_le_iff₀ (pow_pos hδ 2)]
  calc (1 + η₁) * (1 + ϖ / 2 + (1 + √e₀) ^ 2 * ϖ)
      ≤ (1 + ϖ / 2) * (1 + ϖ / 2 + (1 + ϖ / 2) ^ 2 * ϖ) := by gcongr
    _ ≤ (1 + 5 * ϖ) * (1 - ϖ / 2) ^ 2 := by
      nlinarith [mul_nonneg hϖ₀ (sub_nonneg.2 hϖ), pow_nonneg hϖ₀ 3,
        mul_nonneg (pow_nonneg hϖ₀ 2) (sub_nonneg.2 hϖ),
        mul_nonneg (pow_nonneg hϖ₀ 3) (sub_nonneg.2 hϖ)]
    _ ≤ (1 + 5 * ϖ) * (1 - √e₀) ^ 2 := by gcongr

/-- **Rank bound from pairwise Gram bounds.** Under the hypotheses of
`TauCeti.finrank_mul_sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram`, with constant `C`,
assume that the subspaces `U i` satisfy `∑ i, dim (U i)ᗮ ≤ ε ∑ i, dim (E i)`. Then the
codimension of `⨆ i, A i (U i)` is at most `(C - 1 + 2 (ε + √(ε e₀)) / (1 - √e₀)) dim H`. -/
theorem finrank_orthogonal_iSup_map_le_of_pairwise_gram (A : ∀ i, E i →ₗ[𝕜] H)
    (U : ∀ i, Submodule 𝕜 (E i)) {D' ϖ η₀ η₁ e₀ ε : ℝ} (hD' : 0 < D') (he₀ : e₀ < 1)
    (hη₀ : -1 ≤ η₀)
    (hpair : ∀ i j, i ≠ j → frobenius 𝕜 (E j) (E i) ((A i).adjoint ∘ₗ A j) ^ 2 ≤
      (1 + η₀) * ((finrank 𝕜 (E i) : ℝ) * (finrank 𝕜 (E j) : ℝ)) / D')
    (hgram : ∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e₀ * ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hdim : (finrank 𝕜 H : ℝ) ≤ (1 + η₁) * D')
    (hR : D' ≤ ϖ * ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hremoved : ∑ i, (finrank 𝕜 (U i)ᗮ : ℝ) ≤ ε * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (finrank 𝕜 (⨆ i, (U i).map (A i))ᗮ : ℝ) ≤
      ((1 + η₁) * (1 + η₀ + (1 + √e₀) ^ 2 * ϖ) / (1 - √e₀) ^ 2 - 1 +
        2 * (ε + √(ε * e₀)) / (1 - √e₀)) * (finrank 𝕜 H : ℝ) := by
  have hpos : 0 < ∑ i, (finrank 𝕜 (E i) : ℝ) :=
    pos_of_mul_pos_right (hD'.trans_le hR)
      (pos_of_mul_pos_left (hD'.trans_le hR) (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).le
  refine finrank_orthogonal_iSup_map_le_of_frame_defect A U he₀ hpos hgram ?_ hremoved
  rw [add_sub_cancel]
  exact finrank_mul_sq_frobenius_sum_comp_adjoint_le_of_pairwise_gram A hD' he₀ hη₀ hpair hgram
    hdim hR

end TauCeti
