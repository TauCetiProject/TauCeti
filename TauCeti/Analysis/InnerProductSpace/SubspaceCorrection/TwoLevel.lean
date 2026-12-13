/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Symmetrized
public import TauCeti.Analysis.InnerProductSpace.Projection.InverseQuadratic

/-!
# The exact two-level identity

For a smoother with `‖1 - T‖ < 1` and a proper closed coarse subspace of a Hilbert space,
the squared norm of the two-level error operator equals one minus the reciprocal of a
coarse-space approximation constant. The constant measures the worst best approximation in
the inverse symmetrized
smoother quadratic form.

## References

* J. Xu, L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  Lemma 5.2 and Theorem 5.3, pp. 619–620.
* B. Braams, [lean-NASC](https://github.com/bjbraams/lean-NASC), commit 609a366,
  `NASC/Multilevel.lean` (prior formalization of the related two-level identity).
-/

public section

open scoped InnerProductSpace
open Metric

namespace ContinuousLinearMap

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

section CompleteSpace

variable [CompleteSpace V]

/-- The worst best approximation from the coarse space on the unit sphere, measured in
the inverse symmetrized smoother quadratic form using `Ring.inverse`, which is zero for a
noninvertible operator. When `‖1 - T‖ < 1`, this uses the ordinary inverse and gives
the two-level approximation constant. -/
noncomputable def twoLevelConstant (T : V →L[𝕜] V) (K : Submodule 𝕜 V) : ℝ :=
  sSup ((fun v : V => sInf (Set.range fun w : K =>
    RCLike.re ⟪Ring.inverse T.symmetrized (v - w), v - w⟫_𝕜)) '' {v : V | ‖v‖ = 1})

/-- The defining supremum of coarse-space approximation energies. -/
theorem twoLevelConstant_def (T : V →L[𝕜] V) (K : Submodule 𝕜 V) :
    T.twoLevelConstant K =
      sSup ((fun v : V => sInf (Set.range fun w : K =>
        RCLike.re ⟪Ring.inverse T.symmetrized (v - w), v - w⟫_𝕜)) '' {v : V | ‖v‖ = 1}) :=
  (rfl)

/-- For `‖1 - T‖ < 1`, the two-level constant is the
supremum of the inverse-compression quadratic form on projected unit vectors. -/
theorem twoLevelConstant_eq_sSup_compression (T : V →L[𝕜] V) (hT : ‖1 - T‖ < 1)
    (K : Submodule 𝕜 V) :
    T.twoLevelConstant K =
      sSup ((fun v : V =>
        RCLike.re ⟪Ring.inverse (T.symmetrized.compression Kᗮ.subtypeL)
          (Kᗮ.orthogonalProjectionOnto v), Kᗮ.orthogonalProjectionOnto v⟫_𝕜) ''
          {v : V | ‖v‖ = 1}) := by
  have hc : 0 < 1 - ‖1 - T‖ ^ 2 := by nlinarith [norm_nonneg (1 - T)]
  rw [twoLevelConstant_def]
  congr 2
  funext v
  exact T.symmetrized.sInf_re_inner_ringInverse_sub
    T.isSelfAdjoint_symmetrized hc T.mul_norm_sq_le_re_inner_symmetrized K v

/-- For `‖1 - T‖ < 1` and a proper closed coarse subspace of a Hilbert space,
the two-level approximation constant is the reciprocal of one minus the squared norm of
the forward error operator restricted to the orthogonal
complement. -/
theorem twoLevelConstant_eq_inv_one_sub_norm_comp_subtypeL_sq (T : V →L[𝕜] V)
    (hT : ‖1 - T‖ < 1) (K : Submodule 𝕜 V) [K.HasOrthogonalProjection] (hK : K ≠ ⊤) :
    T.twoLevelConstant K = (1 - ‖(1 - T) ∘L Kᗮ.subtypeL‖ ^ 2)⁻¹ := by
  let B := T.symmetrized.compression Kᗮ.subtypeL
  let L := (1 - T) ∘L Kᗮ.subtypeL
  let a := 1 - ‖L‖ ^ 2
  have hn : ‖L‖ ≤ ‖1 - T‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) Kᗮ.norm_subtypeL_le)
  have ha : 0 < a := by dsimp [a]; nlinarith [norm_nonneg L, hn.trans_lt hT]
  have hB : ∀ z : Kᗮ, RCLike.re ⟪B z, z⟫_𝕜 = ‖z‖ ^ 2 - ‖L z‖ ^ 2 := by
    intro z
    simp only [B, compression_apply_inner, Submodule.subtypeL_apply,
      T.re_inner_symmetrized_apply, L, comp_apply,
      Submodule.norm_coe]
  have hcoer : ∀ z : Kᗮ, a * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜 := by
    intro z
    rw [hB]
    exact L.one_sub_opNorm_sq_mul_norm_sq_le z
  have : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hK (Submodule.orthogonal_eq_bot_iff.mp h))
  have hsharp (b : ℝ) (hb : a < b) :
      ∃ u : Kᗮ, ‖u‖ = 1 ∧ RCLike.re ⟪B u, u⟫_𝕜 < b := by
    by_cases hb' : b ≤ 1
    · -- Approximate the operator norm on the unit sphere at the threshold √(1 - b).
      have hr : Real.sqrt (1 - b) < ‖L‖ := by
        rw [Real.sqrt_lt (sub_nonneg.mpr hb') (norm_nonneg L)]
        dsimp [a] at hb
        linarith
      obtain ⟨u, hu, hul⟩ := L.exists_nnNorm_eq_one_lt_apply_of_lt_opNNNorm
        (r := ⟨Real.sqrt (1 - b), Real.sqrt_nonneg _⟩) (NNReal.coe_lt_coe.mp hr)
      have hu' : ‖u‖ = 1 := NNReal.coe_eq_one.mpr hu
      have hul' : Real.sqrt (1 - b) < ‖L u‖ := NNReal.coe_lt_coe.mpr hul
      refine ⟨u, hu', ?_⟩
      rw [hB, hu', one_pow]
      linarith [Real.lt_sq_of_sqrt_lt hul']
    · -- Above 1, any unit vector suffices.
      obtain ⟨⟨u, hu⟩⟩ := NormedSpace.sphere_nonempty_rclike 𝕜 (E := Kᗮ) (r := 1) zero_le_one
      have hu' := mem_sphere_zero_iff_norm.mp hu
      refine ⟨u, hu', ?_⟩
      rw [hB, hu', one_pow]
      linarith [sq_nonneg ‖L u‖]
  have hself : IsSelfAdjoint B := by
    simpa only [B, compression_def] using T.isSelfAdjoint_symmetrized.adjoint_conj Kᗮ.subtypeL
  have hpos : B.IsPositive := isPositive_def'.mpr
    ⟨hself, fun z => (mul_nonneg ha.le (sq_nonneg _)).trans (hcoer z)⟩
  rw [T.twoLevelConstant_eq_sSup_compression hT K]
  exact Kᗮ.sSup_re_inner_ringInverse_orthogonalProjectionOnto B hpos ha hcoer hsharp

/-- The squared norm of the two-level error operator, for `‖1 - T‖ < 1`
and a proper closed coarse subspace of a Hilbert space, is one minus the
reciprocal of the two-level approximation constant. -/
theorem norm_twoLevel_sq_eq_coarseOptimization (T : V →L[𝕜] V) (hT : ‖1 - T‖ < 1)
    (K : Submodule 𝕜 V) [K.HasOrthogonalProjection] (hK : K ≠ ⊤) :
    ‖(1 - T) * (1 - K.starProjection)‖ ^ 2 = 1 - 1 / T.twoLevelConstant K := by
  rw [← K.starProjection_orthogonal', mul_def, Kᗮ.norm_comp_starProjection_eq_norm_comp_subtypeL,
    T.twoLevelConstant_eq_inv_one_sub_norm_comp_subtypeL_sq hT K hK]
  simp only [one_div, inv_inv, sub_sub_cancel]

end CompleteSpace

end ContinuousLinearMap
