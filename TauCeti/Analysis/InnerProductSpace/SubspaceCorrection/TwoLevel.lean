/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SubspaceCorrection.Symmetrized
public import TauCeti.Analysis.InnerProductSpace.Projection.InverseQuadratic
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Projection.ExtendByZero
import TauCeti.Analysis.Normed.Operator.Norming

/-!
# The exact two-level identity

For a strictly contracting smoother and a proper coarse space, the squared norm of the
two-level error operator equals one minus the reciprocal of a coarse-space approximation
constant. The constant measures the worst best approximation in the inverse symmetrized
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
the inverse symmetrized smoother quadratic form. For a strictly contracting smoother
this is the two-level approximation constant. -/
noncomputable def twoLevelConstant (T : V →L[𝕜] V) (K : Submodule 𝕜 V) : ℝ :=
  sSup ((fun v : V => sInf (Set.range fun w : K =>
    RCLike.re ⟪Ring.inverse T.symmetrized (v - w), v - w⟫_𝕜)) '' {v : V | ‖v‖ = 1})

/-- The defining supremum of coarse-space approximation energies. -/
theorem twoLevelConstant_def (T : V →L[𝕜] V) (K : Submodule 𝕜 V) :
    T.twoLevelConstant K =
      sSup ((fun v : V => sInf (Set.range fun w : K =>
        RCLike.re ⟪Ring.inverse T.symmetrized (v - w), v - w⟫_𝕜)) '' {v : V | ‖v‖ = 1}) :=
  (rfl)

/-- A lower bound on the symmetrized smoother quadratic form in terms of the forward
error operator norm. -/
theorem mul_norm_sq_le_re_inner_symmetrized (T : V →L[𝕜] V) (v : V) :
    (1 - ‖1 - T‖ ^ 2) * ‖v‖ ^ 2 ≤ RCLike.re ⟪T.symmetrized v, v⟫_𝕜 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) ((1 - T).le_opNorm v) 2
  rw [T.inner_symmetrized_apply]
  simp only [map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  nlinarith [mul_pow ‖1 - T‖ ‖v‖ 2]

/-- For a strictly contracting forward error operator, the two-level constant is the
supremum of the inverse-compression quadratic form on projected unit vectors. -/
theorem twoLevelConstant_eq_sSup_compression (T : V →L[𝕜] V) (hT : ‖1 - T‖ < 1)
    (K : Submodule 𝕜 V) [CompleteSpace K] :
    T.twoLevelConstant K =
      sSup ((fun v : V =>
        RCLike.re ⟪Ring.inverse (T.symmetrized.compression Kᗮ.subtypeL)
          (Kᗮ.orthogonalProjectionOnto v), Kᗮ.orthogonalProjectionOnto v⟫_𝕜) ''
          {v : V | ‖v‖ = 1}) := by
  have hc : 0 < 1 - ‖1 - T‖ ^ 2 := by nlinarith [norm_nonneg (1 - T)]
  rw [twoLevelConstant_def]
  congr 2
  funext v
  exact (T.symmetrized.isLeast_re_inner_ringInverse_sub
    T.isSelfAdjoint_symmetrized hc T.mul_norm_sq_le_re_inner_symmetrized K v).csInf_eq

end CompleteSpace

variable [ProperSpace V]

/-- For a strictly contracting smoother and a proper coarse space in an inner
product space with compact closed balls, the two-level approximation constant is the reciprocal
of one minus the squared norm of the forward error operator restricted to the orthogonal
complement. -/
theorem twoLevelConstant_eq_inv_one_sub_norm_comp_subtypeL_sq (T : V →L[𝕜] V)
    (hT : ‖1 - T‖ < 1) (K : Submodule 𝕜 V) (hK : K ≠ ⊤) :
    T.twoLevelConstant K = (1 - ‖(1 - T) ∘L Kᗮ.subtypeL‖ ^ 2)⁻¹ := by
  let B := T.symmetrized.compression Kᗮ.subtypeL
  let L := (1 - T) ∘L Kᗮ.subtypeL
  let a := 1 - ‖L‖ ^ 2
  have hn : ‖L‖ ≤ ‖1 - T‖ :=
    (opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) Kᗮ.norm_subtypeL_le)
  have ha : 0 < a := by dsimp [a]; nlinarith [norm_nonneg L, hn.trans_lt hT]
  have hB : ∀ z : Kᗮ, RCLike.re ⟪B z, z⟫_𝕜 = ‖z‖ ^ 2 - ‖L z‖ ^ 2 := by
    intro z
    simp only [B, compression_apply, adjoint_inner_left, Submodule.subtypeL_apply,
      T.inner_symmetrized_apply, map_sub, ← RCLike.ofReal_pow, RCLike.ofReal_re, L, comp_apply,
      Submodule.norm_coe]
  have hcoer : ∀ z : Kᗮ, a * ‖z‖ ^ 2 ≤ RCLike.re ⟪B z, z⟫_𝕜 := by
    intro z
    rw [hB]
    have h := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm z) 2
    dsimp only [a]
    nlinarith [mul_pow ‖L‖ ‖z‖ 2]
  have : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hK (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨u, hu1, hLu⟩ := L.exists_norm_eq_one_and_norm_apply_eq_opNorm
  have hmin : IsMinOn B.reApplyInnerSelf (sphere 0 ‖u‖) u := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa only [mem_sphere_zero_iff_norm, hu1] using hz
    have hh := hcoer z
    rw [hz1, one_pow, mul_one] at hh
    simp only [reApplyInnerSelf_apply]
    rw [hB u, hu1, hLu, one_pow]
    exact hh
  have hself : IsSelfAdjoint B := by
    simpa only [B, compression_def] using T.isSelfAdjoint_symmetrized.adjoint_conj Kᗮ.subtypeL
  have heig := hself.hasEigenvector_of_isLocalExtrOn
    (norm_ne_zero_iff.mp (hu1.trans_ne one_ne_zero)) (Or.inl hmin.isLocalMinOn)
  have hBu : B u = (a : 𝕜) • u := by
    have he := Module.End.mem_eigenspace_iff.mp heig.1
    simpa only [coe_coe, rayleighQuotient, reApplyInnerSelf_apply, hB, hu1, hLu, one_pow,
      div_one, a] using he
  rw [T.twoLevelConstant_eq_sSup_compression hT K]
  exact (Kᗮ.isGreatest_re_inner_ringInverse_orthogonalProjectionOnto B ha hcoer hu1 hBu).csSup_eq

/-- The squared norm of the two-level error operator, for a strictly contracting smoother
and proper coarse space in an inner product space with compact closed balls, is one minus the
reciprocal of the two-level approximation constant. -/
theorem norm_twoLevel_sq_eq_coarseOptimization (T : V →L[𝕜] V) (hT : ‖1 - T‖ < 1)
    (K : Submodule 𝕜 V) (hK : K ≠ ⊤) :
    ‖(1 - T) * (1 - K.starProjection)‖ ^ 2 = 1 - 1 / T.twoLevelConstant K := by
  rw [← K.starProjection_orthogonal', mul_def, Kᗮ.norm_comp_starProjection_eq_norm_comp_subtypeL,
    T.twoLevelConstant_eq_inv_one_sub_norm_comp_subtypeL_sq hT K hK]
  simp only [one_div, inv_inv, sub_sub_cancel]

end ContinuousLinearMap
