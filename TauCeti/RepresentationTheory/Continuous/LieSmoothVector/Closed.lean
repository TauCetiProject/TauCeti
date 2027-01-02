/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.RepresentationTheory.Continuous.OneParameter.Restriction
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# The derived action is closable

Let `π` be a representation of a real Lie group `G` by continuous operators on a normed space `V`.
For a left-invariant derivation `Y`, the derived action `dπ(Y)` on smooth vectors is closable: if
smooth vectors `vₙ → v` and `dπ(Y) vₙ → z` in `V`, then `lieDerivative π Y v = z`. In the
proof, along the one-parameter subgroup `t ↦ exp(tY)` the derivatives `π(exp tY) dπ(Y) vₙ`
converge locally uniformly to `π(exp tY) z`, because on the closure of the smooth vectors the
operators `π g` are uniformly bounded for `g` in a compact set
(`ContRepresentation.exists_norm_apply_le_of_mem_closure_isLieSmoothVector`), so the limit
`t ↦ π(exp tY) v` has derivative `z` at `0`; the statement records only the resulting equation
`lieDerivative π Y v = z`. This does not show that the limit `v` is a smooth vector.

## Main results

* `ContRepresentation.exists_norm_apply_le_of_mem_closure_isLieSmoothVector`: uniform
  bounds on compact sets for the vectors in the closure of the smooth vectors.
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

omit [T2Space G] [BoundarylessManifold I G] in
variable (I π) in
/-- **Uniform bounds near the smooth vectors.** For every compact set `K` of a real Lie group there
is a constant `C` with `‖π g v‖ ≤ C * ‖v‖` for all `g` in `K` and all `v` in the closure of the
smooth vectors. The representation need not be strongly continuous. -/
theorem exists_norm_apply_le_of_mem_closure_isLieSmoothVector {K : Set G}
    (hK : IsCompact K) : ∃ C, 0 ≤ C ∧ ∀ g ∈ K,
      ∀ v ∈ closure {v | IsLieSmoothVector I π v}, ‖π g v‖ ≤ C * ‖v‖ := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  exact exists_norm_apply_le_of_isCompact_of_mem_closure (fun v hv ↦
    ((isLieSmoothVector_iff I π).1 hv).continuous) hK

/-- **The derived action is closable.** If `vₙ → v` and `dπ(Y) vₙ → z` in `V` for smooth
vectors `vₙ` of a representation by continuous operators on a normed space, then
`lieDerivative π Y v = z`. The limit `v` itself is not shown to be a smooth vector. -/
theorem lieDerivative_eq_of_tendsto (Y : LeftInvariantDerivation I G)
    {u : ℕ → V} (hu : ∀ n, IsLieSmoothVector I π (u n)) {v z : V}
    (hv : Tendsto u atTop (𝓝 v)) (hz : Tendsto (fun n ↦ lieDerivative π Y (u n)) atTop (𝓝 z)) :
    lieDerivative π Y v = z := by
  have hlim : HasDerivAt (fun s : ℝ ↦ π (lieExp (s • Y)) v) (π (lieExp ((0 : ℝ) • Y)) z) 0 := by
    refine hasDerivAt_of_tendstoLocallyUniformlyOn (f := fun n s ↦ π (lieExp (s • Y)) (u n))
      (f' := fun n s ↦ π (lieExp (s • Y)) (lieDerivative π Y (u n)))
      (g' := fun s ↦ π (lieExp (s • Y)) z) isOpen_univ ?_
      (Eventually.of_forall fun n s _ ↦ (hu n).hasDerivAt_lieExp_smul_orbit Y s)
      (fun s _ ↦ ((π (lieExp (s • Y))).continuous.tendsto v).comp hv) (Set.mem_univ 0)
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
    intro K _ hK
    obtain ⟨C, hC0, hC⟩ :=
      exists_norm_apply_le_of_mem_closure_isLieSmoothVector I π
        (hK.image (continuous_lieExp_smul Y))
    have hsmooth n := (isLieSmoothVector_iff I π).1 ((hu n).isLieSmoothVector_lieDerivative Y)
    have hzc n : z - lieDerivative π Y (u n) ∈ closure {v | IsLieSmoothVector I π v} :=
      mem_closure_of_tendsto (hz.sub_const _) <| .of_forall fun m ↦ by
        simpa only [Set.mem_ofPred_eq, isLieSmoothVector_iff, map_sub] using
          (hsmooth m).sub (hsmooth n)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt hε C
    have hz' := (tendsto_iff_norm_sub_tendsto_zero.1 hz).eventually (gt_mem_nhds hδ)
    filter_upwards [hz'] with n hn s hs
    rw [dist_eq_norm, ← map_sub]
    calc ‖π (lieExp (s • Y)) (z - lieDerivative π Y (u n))‖
        ≤ C * ‖z - lieDerivative π Y (u n)‖ := hC _ ⟨s, hs, rfl⟩ _ (hzc n)
      _ ≤ C * δ := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hn.le hC0
      _ < ε := hCδ
  rw [lieDerivative_def, hlim.deriv, zero_smul, lieExp_zero, map_one, one_apply_eq_self]

end ContRepresentation
