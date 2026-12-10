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
      T.inner_symmetrized_apply, map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re, L, comp_apply,
      Submodule.norm_coe]
  have hcoer : ∀ z : Kᗮ, a * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜 := by
    intro z
    rw [hB]
    exact L.one_sub_opNorm_sq_mul_norm_sq_le z
  have : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hK (Submodule.orthogonal_eq_bot_iff.mp h))
  have hsharp (b : ℝ) (hb : a < b) :
      ∃ u : Kᗮ, ‖u‖ = 1 ∧ RCLike.re ⟪B u, u⟫_𝕜 < b := by
    by_contra! h
    let S := (fun u : Kᗮ => ‖L u‖) '' sphere 0 1
    have : NormedSpace ℝ Kᗮ := NormedSpace.restrictScalars ℝ 𝕜 Kᗮ
    have hne : S.Nonempty := (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
    have hbd : BddAbove S := ⟨‖L‖, by
      rintro _ ⟨u, hu, rfl⟩
      exact L.unit_le_opNorm u (mem_sphere_zero_iff_norm.mp hu).le⟩
    have hclosed : IsClosed {r : ℝ | b ≤ 1 - r ^ 2} :=
      isClosed_le continuous_const (continuous_const.sub (continuous_id.pow 2))
    have hsub : S ⊆ {r : ℝ | b ≤ 1 - r ^ 2} := by
      rintro _ ⟨u, hu, rfl⟩
      have hu1 := mem_sphere_zero_iff_norm.mp hu
      simpa only [Set.mem_ofPred_eq, hB, hu1, one_pow] using h u hu1
    have hmem := closure_minimal hsub hclosed (csSup_mem_closure hne hbd)
    rw [show sSup S = ‖L‖ from L.sSup_sphere_eq_norm] at hmem
    exact hb.not_ge hmem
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
