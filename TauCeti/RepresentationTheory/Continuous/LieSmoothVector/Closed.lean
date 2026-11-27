/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The derived action is closable

Let `π` be a strongly continuous representation of a real Lie group `G` on a Banach space `V`.
For a left-invariant derivation `Y`, the derived action `dπ(Y)` on smooth vectors is closable: if
smooth vectors `vₙ → v` and `dπ(Y) vₙ → z` in `V`, then `t ↦ π(exp tY) v` is differentiable at
`0` with derivative `z`, so `lieDerivative π Y v = z`. Along the one-parameter subgroup
`t ↦ exp(tY)` the derivatives `π(exp tY) dπ(Y) vₙ` converge locally uniformly to `π(exp tY) z`,
because the operators `π g` are uniformly bounded on compact sets
(`ContRepresentation.exists_norm_apply_le_of_isCompact`), so the limit `t ↦ π(exp tY) v` has
derivative `z` at `0`. This does not show that the limit `v` is a smooth vector.

## Main results

* `ContRepresentation.lieDerivative_eq_of_tendsto`: the derived action is closable, with the
  derivative of the limit given by the limit of the derivatives.
-/

public section

open Filter Topology
open scoped ContDiff Manifold

namespace ContRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V]
  {π : ContRepresentation 𝕜 G V}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The derived action is closable.** If `vₙ → v` and `dπ(Y) vₙ → z` in `V` for smooth
vectors `vₙ` of a strongly continuous representation on a Banach space, then
`t ↦ π(exp tY) v` is differentiable at `0` with derivative `z`, so `lieDerivative π Y v = z`.
The limit `v` itself is not shown to be a smooth vector. -/
theorem lieDerivative_eq_of_tendsto [CompleteSpace V]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (Y : LeftInvariantDerivation I G)
    {u : ℕ → V} (hu : ∀ n, IsLieSmoothVector I π (u n)) {v z : V}
    (hv : Tendsto u atTop (𝓝 v)) (hz : Tendsto (fun n ↦ lieDerivative π Y (u n)) atTop (𝓝 z)) :
    lieDerivative π Y v = z := by
  have hexp : Continuous fun t : ℝ ↦ lieExp (t • Y) := by
    simpa only [oneParameterSubgroup_apply] using
      (contMDiff_oneParameterSubgroup (I := I) Y).continuous
  have hderiv (n : ℕ) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • Y)) (u n))
      (π (lieExp (t • Y)) (lieDerivative π Y (u n))) t := by
    have h := (hu n).hasDerivAt_apply_mul_lieExp_smul Y (lieExp (t • Y))
    rw [← (hu n).apply_lieDerivative] at h
    have h' := ((sub_self t).symm ▸ h :
      HasDerivAt _ (π (lieExp (t • Y)) (lieDerivative π Y (u n))) (t - t)).comp_sub_const t t
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp [← lieExp_add_smul]
  have hlim : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • Y)) v) (π (lieExp ((0 : ℝ) • Y)) z) 0 := by
    refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s ↦ π (lieExp (s • Y)) (u n))
      (f' := fun n s ↦ π (lieExp (s • Y)) (lieDerivative π Y (u n)))
      (g' := fun s ↦ π (lieExp (s • Y)) z) isOpen_univ ?_
      (Eventually.of_forall fun n s _ ↦ hderiv n s)
      (fun s _ ↦ ((π (lieExp (s • Y))).continuous.tendsto v).comp hv) (Set.mem_univ 0)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨C, hC0, hC⟩ := exists_norm_apply_le_of_isCompact hπ (hK.image hexp)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt hε C
    have hz' := (tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (gt_mem_nhds hδ)
    filter_upwards [hz'] with n hn s hs
    rw [dist_eq_norm, ← map_sub]
    calc ‖π (lieExp (s • Y)) (z - lieDerivative π Y (u n))‖
        ≤ C * ‖z - lieDerivative π Y (u n)‖ := hC _ ⟨s, hs, rfl⟩ _
      _ ≤ C * δ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hn.le hC0
      _ < ε := hCδ
  rw [lieDerivative_def, hlim.deriv, zero_smul, lieExp_zero, map_one, one_apply_eq_self]

end ContRepresentation
