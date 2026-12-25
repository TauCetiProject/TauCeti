/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Normed.Operator.BauerFike
public import TauCeti.Analysis.Normed.Operator.Pseudospectrum.Basic
public import TauCeti.Analysis.Normed.Ring.StableSequence

/-!
# The Bauer–Fike inclusion for pseudospectra

Let `A` be an operator on a normed space `E` over a complete nontrivially normed field that is
diagonalized by a continuous linear equivalence `V : ℓ^p(ι) ≃L E` from a finite `ℓ^p` space: `V`
sends the `i`-th coordinate vector to an eigenvector of `A` with eigenvalue `lam i`. Then the
`ε`-pseudospectrum of `A` lies in the union of the open discs of radius `ε ‖V‖ ‖V⁻¹‖` about the
`lam i` (`ContinuousLinearMap.pseudospectrum_subset_iUnion_ball`). A point `z` of the
pseudospectrum is either in the spectrum, hence some `lam i` by the Bauer–Fike theorem, or has a
unit vector of residual below `ε`, and then the residual form of the Bauer–Fike theorem
(`ContinuousLinearMap.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul`) places `z`
within `‖V‖ ‖V⁻¹‖` times that residual of some `lam i`. The inclusion is strict in the radius
because the residual is.

For a square matrix `A = V D V⁻¹` with `V` invertible and `D = diagonal d`, acting on Euclidean
space, this says that the `ε`-pseudospectrum lies in the union of the open discs of radius
`ε κ₂(V)` about the `d i`, where `κ₂(V) = ‖V‖ ‖V⁻¹‖` is the condition number of `V` in the
spectral norm (`Matrix.pseudospectrum_toEuclideanCLM_subset_iUnion_ball_conditionNumber`). For
`ε` small the discs are disjoint and the inclusion locates each component of the pseudospectrum;
a badly conditioned eigenvector basis makes the discs, and possibly the pseudospectrum, large.

## References

* L. N. Trefethen and M. Embree, *Spectra and Pseudospectra: The Behavior of Nonnormal Matrices
  and Operators*, Princeton University Press, 2005, Theorem 2.3, p. 20.
* F. L. Bauer and C. T. Fike, *Norms and exclusion theorems*, Numer. Math. 2 (1960), 137–141.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι]
  [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Bauer–Fike inclusion for pseudospectra.** If `V : ℓ^p(ι) ≃L E` sends the `i`-th coordinate
vector to an eigenvector of `A` with eigenvalue `lam i`, then the `ε`-pseudospectrum of `A` lies
in the union of the open discs of radius `ε ‖V‖ ‖V⁻¹‖` about the `lam i`. -/
theorem pseudospectrum_subset_iUnion_ball (A : E →L[𝕜] E)
    (V : PiLp p (fun _ : ι ↦ 𝕜) ≃L[𝕜] E) {lam : ι → 𝕜}
    (hV : ∀ i, A (V (PiLp.single p i 1)) = lam i • V (PiLp.single p i 1)) (ε : ℝ) :
    A.pseudospectrum ε ⊆ ⋃ i, Metric.ball (lam i)
      (ε * (‖(V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)‖ *
        ‖(V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖)) := by
  set κ := ‖(V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)‖ * ‖(V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜))‖
  intro z hz
  -- The pseudospectrum is empty on the zero space, so `E` is nontrivial, `ι` is nonempty and
  -- `κ ≥ 1`.
  have : Nontrivial E := by
    by_contra hE
    rw [not_nontrivial_iff_subsingleton] at hE
    simp [pseudospectrum_eq_empty_of_subsingleton] at hz
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    exact hu (V.symm.injective (Subsingleton.elim _ _))
  have hκ : 1 ≤ κ := by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hu)
    calc 1 * ‖u‖ = ‖V (V.symm u)‖ := by rw [V.apply_symm_apply, one_mul]
      _ ≤ ‖(V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E)‖ * ‖V.symm u‖ :=
          (V : PiLp p (fun _ : ι ↦ 𝕜) →L[𝕜] E).le_opNorm _
      _ ≤ κ * ‖u‖ := by
          rw [mul_assoc]
          gcongr
          exact (V.symm : E →L[𝕜] PiLp p (fun _ : ι ↦ 𝕜)).le_opNorm u
  refine Set.mem_iUnion.2 ?_
  simp only [Metric.mem_ball, dist_eq_norm, norm_sub_rev z]
  rcases mem_pseudospectrum_iff.1 hz with ⟨hε, hz⟩ | ⟨v, hv, hlt⟩
  · -- A point of the spectrum is some `lam i`.
    obtain ⟨i, hi⟩ := A.exists_norm_sub_le_cond_mul_norm_of_mem_spectrum V hV 0
      (by rwa [add_zero])
    rw [norm_zero, mul_zero] at hi
    exact ⟨i, hi.trans_lt (mul_pos hε (one_pos.trans_le hκ))⟩
  · -- A unit vector of residual below `ε` places `z` near some `lam i`.
    obtain ⟨i, hi⟩ := A.exists_norm_sub_mul_norm_le_cond_mul_norm_apply_sub_smul V hV z v
    rw [hv, mul_one, norm_sub_rev (A v)] at hi
    refine ⟨i, ?_⟩
    calc ‖lam i - z‖ ≤ κ * ‖z • v - A v‖ := hi
      _ < κ * ε := mul_lt_mul_of_pos_left hlt (one_pos.trans_le hκ)
      _ = ε * κ := mul_comm _ _

end ContinuousLinearMap

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Bauer–Fike inclusion for Euclidean pseudospectra.** If `A = V D V⁻¹` with `V` invertible
and `D = diagonal d`, then the `ε`-pseudospectrum of `A` acting on Euclidean space lies in the
union of the open discs of radius `ε κ₂(V)` about the `d i`, where `κ₂(V) = ‖V‖ ‖V⁻¹‖` is the
condition number of `V` in the spectral norm. -/
theorem pseudospectrum_toEuclideanCLM_subset_iUnion_ball_conditionNumber
    {A V : Matrix ι ι 𝕜} {d : ι → 𝕜} (hV : IsUnit V) (hA : A = V * diagonal d * V⁻¹) (ε : ℝ) :
    (toEuclideanCLM (𝕜 := 𝕜) A).pseudospectrum ε ⊆
      ⋃ i, Metric.ball (d i) (ε * TauCeti.conditionNumber V) := by
  have hdet : IsUnit V.det := (isUnit_iff_isUnit_det V).1 hV
  -- `V` acting on Euclidean space, as a continuous linear equivalence.
  let W : EuclideanSpace 𝕜 ι ≃L[𝕜] EuclideanSpace 𝕜 ι :=
    .ofContinuousLinearMap (toEuclideanCLM (𝕜 := 𝕜) V) (toEuclideanCLM (𝕜 := 𝕜) V⁻¹)
      (by rw [← ContinuousLinearMap.mul_def, ← map_mul, mul_nonsing_inv _ hdet, map_one,
        ContinuousLinearMap.one_def])
      (by rw [← ContinuousLinearMap.mul_def, ← map_mul, nonsing_inv_mul _ hdet, map_one,
        ContinuousLinearMap.one_def])
  have hAV : A * V = V * diagonal d := by
    rw [hA, mul_assoc, nonsing_inv_mul _ hdet, mul_one]
  have hW : ∀ i, toEuclideanCLM (𝕜 := 𝕜) A (W (PiLp.single 2 i 1)) =
      d i • W (PiLp.single 2 i 1) := by
    intro i
    have hD : diagonal d *ᵥ Pi.single i 1 = d i • Pi.single i (1 : 𝕜) := by
      ext j
      by_cases hij : j = i <;> simp [mulVec_diagonal, hij]
    have key : A *ᵥ (V *ᵥ Pi.single i 1) = d i • (V *ᵥ Pi.single i 1) := by
      rw [mulVec_mulVec, hAV, ← mulVec_mulVec, hD, mulVec_smul]
    apply WithLp.ofLp_injective
    simp only [W, ContinuousLinearEquiv.coe_ofContinuousLinearMap, ofLp_toEuclideanCLM,
      WithLp.ofLp_smul, PiLp.ofLp_single]
    exact key
  have hκ : TauCeti.conditionNumber V =
      ‖(W : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)‖ *
        ‖(W.symm : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 ι)‖ := by
    rw [TauCeti.conditionNumber_def, ← nonsing_inv_eq_ringInverse, ← l2_opNorm_toEuclideanCLM,
      ← l2_opNorm_toEuclideanCLM]
    simp only [W, ContinuousLinearEquiv.symm_ofContinuousLinearMap,
      ContinuousLinearEquiv.toContinuousLinearMap_ofContinuousLinearMap]
  rw [hκ]
  exact (toEuclideanCLM (𝕜 := 𝕜) A).pseudospectrum_subset_iUnion_ball W hW ε

end Matrix
