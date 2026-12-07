/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.ProjectionBounds

/-!
# Rank of a nearly tight frame after restricting its sources

A frame assembled from linear maps has two defects: deviation of each source Gram operator
from the identity, and deviation of the frame operator from a scalar. Together they control
the codimension of the sum of the images after the source spaces are restricted. No individual
map is required to be surjective. The bound applies over both `ℝ` and `ℂ`.

This is the rank estimate for nearly tight frames in Levent Alpöge's
`Formalism.HN.FrameLA1` in [`StatementFrameF.lean`][alpoege], with the summed Gram defect and
with the mixed term depending on the fraction of dimensions removed.

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/HarderNarasimhan/StatementFrameF.lean
-/

public section

open Module LinearMap Finset
open TauCeti.UnitarilyInvariantSeminorm

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

namespace TauCeti

private theorem frame_codimension_le {D k t L F η : ℝ} (hD : 0 < D) (ht : 0 < t)
    (hk : 0 ≤ k) (htrace : t ≤ √k * F + L)
    (hmoment : D * F ^ 2 ≤ (1 + η) * t ^ 2) :
    D - k ≤ (η + 2 * L / t) * D := by
  have hyoung : 2 * t * (√k * F) ≤ k * t ^ 2 / D + D * F ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := F) (b := √k * t) hD
    rw [mul_pow, Real.sq_sqrt hk, ← div_eq_inv_mul] at h
    linarith only [h]
  have h := mul_le_mul_of_nonneg_left htrace (show 0 ≤ 2 * t by positivity)
  have h' : (D - k) * t ^ 2 ≤ ((η + 2 * L / t) * D) * t ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hmoment hD.le
    have hy := mul_le_mul_of_nonneg_right hyoung hD.le
    have htr := mul_le_mul_of_nonneg_right h hD.le
    have hcancel : (η + 2 * L / t) * D * t ^ 2 = (η * t ^ 2 + 2 * L * t) * D := by
      field_simp
    rw [hcancel]
    have he : k * t ^ 2 / D * D = k * t ^ 2 := div_mul_cancel₀ _ hD.ne'
    rw [add_mul, he] at hy
    linarith only [hm, hy, htr]
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos ht)).mp h'

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]
  [∀ i, FiniteDimensional 𝕜 (E i)]

private theorem frame_loss_le (A : ∀ i, E i →ₗ[𝕜] H) (U : ∀ i, Submodule 𝕜 (E i))
    (S : Submodule 𝕜 H) (hS : ∀ i, (U i).map (A i) ≤ S) :
    RCLike.re (trace 𝕜 H (Sᗮ.starProjection.toLinearMap ∘ₗ ∑ i, A i ∘ₗ (A i).adjoint)) ≤
      ∑ i, frobenius 𝕜 (E i) H (A i ∘ₗ (U i)ᗮ.starProjection.toLinearMap) ^ 2 := by
  rw [← Module.End.mul_eq_comp, mul_sum]
  simp only [map_sum, Module.End.mul_eq_comp]
  refine sum_le_sum fun i _ ↦ ?_
  have hfactor (x : E i) : Sᗮ.starProjection (A i x) =
      Sᗮ.starProjection (A i ((U i)ᗮ.starProjection x)) := by
    symm
    apply Submodule.apply_starProjection_eq_of_forall_mem_orthogonal
      (T := Sᗮ.starProjection.toLinearMap ∘ₗ A i) (U := (U i)ᗮ) ?_ x
    intro y hy
    rw [Submodule.orthogonal_orthogonal] at hy
    exact S.starProjection_orthogonal_apply_eq_zero (hS i (Submodule.mem_map_of_mem hy))
  have hnorm : frobenius 𝕜 (E i) H (Sᗮ.starProjection.toLinearMap ∘ₗ A i) ≤
      frobenius 𝕜 (E i) H (A i ∘ₗ (U i)ᗮ.starProjection.toLinearMap) := by
    refine frobenius_le_frobenius_of_norm_le fun x ↦ ?_
    simpa only [comp_apply, ContinuousLinearMap.coe_coe, hfactor x] using
      Sᗮ.norm_starProjection_apply_le (A i ((U i)ᗮ.starProjection x))
  have henergy := congrArg (RCLike.re : 𝕜 → ℝ) (sq_frobenius_starProjection_comp Sᗮ (A i))
  rw [RCLike.ofReal_re, Sᗮ.starProjection_isSymmetric.adjoint_eq] at henergy
  rw [← henergy]
  exact pow_le_pow_left₀ (apply_nonneg ..) hnorm 2

private theorem frame_trace_ge (A : ∀ i, E i →ₗ[𝕜] H) {e : ℝ}
    (hgram : (∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤
      e * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (1 - √e) * (∑ i, (finrank 𝕜 (E i) : ℝ)) ≤
      RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint)) := by
  have htrace : RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint)) =
      ∑ i, frobenius 𝕜 (E i) H (A i) ^ 2 := by
    simp only [map_sum, sq_frobenius_eq_re_trace, trace_comp_comm' (A _) (adjoint (A _))]
  have h := (abs_le.mp
    (abs_sum_sq_frobenius_comp_starProjection_sub_sum_finrank_le A (fun _ ↦ ⊤))).1
  simp only [Submodule.starProjection_top, ContinuousLinearMap.coe_id, comp_id, finrank_top] at h
  let R := ∑ i, (finrank 𝕜 (E i) : ℝ)
  have hR : 0 ≤ R := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hbound : √R * √(∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤
      √e * R := by
    calc
      _ ≤ √R * √(e * R) := by gcongr
      _ = _ := by rw [Real.sqrt_mul' e hR, mul_left_comm, Real.mul_self_sqrt hR]
  rw [htrace]
  linarith only [h, hbound]

private theorem frame_removed_trace_le (A : ∀ i, E i →ₗ[𝕜] H)
    (U : ∀ i, Submodule 𝕜 (E i)) (S : Submodule 𝕜 H) (hS : ∀ i, (U i).map (A i) ≤ S)
    {R e ε : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e) (hε : 0 ≤ ε)
    (hgram : (∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤ e * R)
    (hremoved : (∑ i, (finrank 𝕜 (U i)ᗮ : ℝ)) ≤ ε * R) :
    RCLike.re (trace 𝕜 H (Sᗮ.starProjection.toLinearMap ∘ₗ ∑ i, A i ∘ₗ (A i).adjoint)) ≤
      (ε + √(ε * e)) * R := by
  have h := (abs_le.mp
    (abs_sum_sq_frobenius_comp_starProjection_sub_sum_finrank_le A (fun i ↦ (U i)ᗮ))).2
  have hbound : √(∑ i, (finrank 𝕜 (U i)ᗮ : ℝ)) *
      √(∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2) ≤ √(ε * e) * R := by
    calc
      _ ≤ √(ε * R) * √(e * R) := by gcongr
      _ = _ := by
        rw [Real.sqrt_mul hε, Real.sqrt_mul he, Real.sqrt_mul hε]
        calc
          _ = √ε * √e * (√R * √R) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hR]
  have hloss := frame_loss_le A U S hS
  linarith only [hloss, h, hremoved, hbound]

/-- **Rank bound for a nearly tight frame.** Let `A i` be the maps from the source spaces to
`H`. For weights `γ i > 0` on maps `B i`, take `A i = √(γ i) • B i` with the square root
coerced to the scalar field. Assume the summed squared Gram error is at most `e` times the
total source dimension, the frame operator has second moment
at most `1 + η` times that of a scalar with the same trace, and the restrictions to `U i`
remove at most a fraction `ε` of the total source dimension. Then the codimension of the sum
of the restricted images is at most `(η + 2 (ε + √(ε e)) / (1 - √e)) * dim H`. -/
theorem finrank_orthogonal_iSup_map_le_of_frame_defect (A : ∀ i, E i →ₗ[𝕜] H)
    (U : ∀ i, Submodule 𝕜 (E i)) {e ε η : ℝ} (he : e < 1)
    (hR : 0 < ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hgram : ∑ i, frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e * ∑ i, (finrank 𝕜 (E i) : ℝ))
    (hmoment : (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η) * (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2)
    (hremoved : ∑ i, (finrank 𝕜 (U i)ᗮ : ℝ) ≤ ε * ∑ i, (finrank 𝕜 (E i) : ℝ)) :
    (finrank 𝕜 (⨆ i, (U i).map (A i))ᗮ : ℝ) ≤
      (η + 2 * (ε + √(ε * e)) / (1 - √e)) * (finrank 𝕜 H : ℝ) := by
  set R := ∑ i, (finrank 𝕜 (E i) : ℝ)
  set Q := ∑ i, A i ∘ₗ (A i).adjoint
  let S := ⨆ i, (U i).map (A i)
  let t := RCLike.re (trace 𝕜 H Q)
  let D := (finrank 𝕜 H : ℝ)
  let g := fun i ↦ frobenius 𝕜 (E i) (E i) ((A i).adjoint ∘ₗ A i - 1)
  have he₀ : 0 ≤ e := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun i _ ↦ sq_nonneg (g i)).trans hgram) hR
  have hε₀ : 0 ≤ ε := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun _ _ ↦ Nat.cast_nonneg _).trans hremoved) hR
  have hδ : 0 < 1 - √e := sub_pos.2 (by simpa using Real.sqrt_lt_sqrt he₀ he)
  have hmass := frame_trace_ge A hgram
  have ht : 0 < t := (mul_pos hδ hR).trans_le hmass
  have htD : 0 < D := by
    by_contra! h
    have hz : (finrank 𝕜 H : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    have := Module.finrank_zero_iff.mp (by exact_mod_cast hz : finrank 𝕜 H = 0)
    have hQ : Q = 0 := Subsingleton.elim _ _
    simp [t, hQ] at ht
  have hremove := frame_removed_trace_le A U S (fun i ↦ le_iSup (fun j ↦ (U j).map (A j)) i)
    hR.le he₀ hε₀ hgram hremoved
  have htraceSplit : trace 𝕜 H Q = trace 𝕜 H (S.starProjection.toLinearMap ∘ₗ Q) +
      trace 𝕜 H (Sᗮ.starProjection.toLinearMap ∘ₗ Q) := by
    conv_lhs => rw [← id_comp Q, S.id_eq_sum_starProjection_toLinearMap_self_orthogonalComplement]
    simp only [add_comp, map_add]
  have hsplit := congrArg (RCLike.re : 𝕜 → ℝ) htraceSplit
  rw [map_add] at hsplit
  have hkeep := (RCLike.re_le_norm _).trans (S.norm_trace_starProjection_comp_le Q)
  have htbound : t ≤ √(finrank 𝕜 S : ℝ) * frobenius 𝕜 H H Q +
      (ε + √(ε * e)) / (1 - √e) * t := by
    have hscale : (ε + √(ε * e)) * R ≤ (ε + √(ε * e)) / (1 - √e) * t := by
      calc
        _ = (ε + √(ε * e)) / (1 - √e) * ((1 - √e) * R) := by field_simp
        _ ≤ _ := by gcongr
    linarith only [hsplit, hkeep, hremove.trans hscale]
  have hcodim := frame_codimension_le htD ht (Nat.cast_nonneg _) htbound hmoment
  rw [← mul_assoc, mul_div_cancel_right₀ _ ht.ne', ← mul_div_assoc] at hcodim
  have hdim : (finrank 𝕜 S : ℝ) + (finrank 𝕜 Sᗮ : ℝ) = (finrank 𝕜 H : ℝ) := by
    exact_mod_cast S.finrank_add_finrank_orthogonal
  have hresult : (finrank 𝕜 Sᗮ : ℝ) ≤ (η + 2 * (ε + √(ε * e)) / (1 - √e)) * D := by
    dsimp only [D] at hcodim ⊢
    linarith only [hcodim, hdim]
  exact hresult

end TauCeti
