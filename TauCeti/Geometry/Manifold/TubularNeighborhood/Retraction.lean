/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Submersive tubular retractions

Let `e : M → N` be a smooth embedding between manifolds with boundaryless models. The image has an
open neighbourhood `W` with a smooth retraction `r : W → M` that is a submersion at every point of
`W` (`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_forall_isSubmersionAt`).

When `M` is compact and `N` carries a metric, the retraction also has a uniform radius
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_pos_forall_dist_lt`): for every
neighbourhood `D` of the diagonal of `M` there is `ε > 0` such that every `v` within `ε` of `e x`
lies in `W`, and `(r v, x) ∈ D`. This is the form used to perturb maps into `M` relative to a
closed set through an ambient normed space (Lee, *Introduction to Smooth Manifolds*, proof of
Theorem 6.36): with a smooth cutoff `0 ≤ β ≤ 1` vanishing near the closed set, a perturbation
`e (f x) + β x • s` with `‖s‖ < ε` is pushed back to `M` by `r`, it stays `D`-close to `f` and
equals `f` where `β = 0`, and it is a submersion in the perturbation parameter where `β x > 0`.

## Main results

* `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_forall_isSubmersionAt`: a smooth
  retraction onto the image which is a submersion on its whole domain.
* `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_pos_forall_dist_lt`: for a compact source
  in a metric manifold, such a retraction together with a uniform radius controlled by a
  neighbourhood of the diagonal.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013,
  Theorems 6.24 and 6.36.
-/

public section

noncomputable section

open Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E F H G M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]

section Submersion

variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SecondCountableTopology N]

/-- **A submersive tubular retraction.** A smooth embedding `e : M → N` between manifolds with
boundaryless models, `N` Hausdorff and second countable, has, inside any open neighbourhood `O` of
its image, an open neighbourhood `W` of the image with a smooth retraction `r : W → M`,
`r ∘ e = id`, which is a submersion at every point of `W`. -/
theorem exists_contMDiffOn_retraction_forall_isSubmersionAt (e : SmoothEmbedding I J ∞ M N)
    {O : Set N} (hO : IsOpen O) (heO : range e ⊆ O) :
    ∃ W : Set N, IsOpen W ∧ range e ⊆ W ∧ W ⊆ O ∧ ∃ r : N → M,
      ContMDiffOn J I ∞ r W ∧ (∀ x, r (e x) = x) ∧
      ∀ v ∈ W, IsSubmersionAt J I ∞ r v := by
  -- `M` is finite-dimensional, as it immerses in the finite-dimensional `N`.
  have : FiniteDimensional ℝ E :=
    finiteDimensional_of_injective_mfderiv (e.isImmersion.mfderiv_injective (by simp)
      (Classical.arbitrary M))
  obtain ⟨W, hW, heW, hWO, r, hr, hre⟩ := e.exists_contMDiffOn_retraction hO heO
  refine ⟨W ∩ {v | IsSubmersionAt J I ∞ r v}, hW.inter isOpen_isSubmersionAt, ?_,
    inter_subset_left.trans hWO, r, hr.mono inter_subset_left, hre, fun v hv ↦ hv.2⟩
  rintro _ ⟨x, rfl⟩
  have hxW : e x ∈ W := heW (mem_range_self x)
  -- `e` is a smooth section of `r`, so `e x` is a regular point of `r`.
  have hs : Surjective (mfderiv J I r (e x)) :=
    isRegularPoint_iff.mp (isRegularPoint_of_contMDiffOn_section (by simp) isOpen_univ
      e.contMDiff.contMDiffOn (fun y _ ↦ hre y) (mem_univ x) (hr.contMDiffAt (hW.mem_nhds hxW)))
  exact ⟨hxW,
    (hr.isSubmersionAtOfComplement_of_surjective_mfderiv hW hxW (by simp) hs).isSubmersionAt⟩

end Submersion

section Metric

variable {N : Type*} [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [SecondCountableTopology N]

/-- **A submersive tubular retraction with a uniform radius.** For a smooth embedding `e` of a
compact manifold with a boundaryless model into a second countable metric manifold with a
boundaryless model, and a neighbourhood `D` of the diagonal of `M`, there are an open
neighbourhood `W` of the image, a smooth retraction `r : W → M` which is a submersion at every
point of `W`, and a radius `ε > 0` such that every `v` within `ε` of a point `e x` lies in `W`, with
`(r v, x) ∈ D`. -/
theorem exists_contMDiffOn_retraction_pos_forall_dist_lt [CompactSpace M]
    (e : SmoothEmbedding I J ∞ M N) {D : Set (M × M)} (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ W : Set N, IsOpen W ∧ range e ⊆ W ∧ ∃ r : N → M,
      ContMDiffOn J I ∞ r W ∧ (∀ x, r (e x) = x) ∧
      (∀ v ∈ W, IsSubmersionAt J I ∞ r v) ∧
      ∃ ε > 0, ∀ x v, dist v (e x) < ε → v ∈ W ∧ (r v, x) ∈ D := by
  -- `M` is Hausdorff, as it embeds in a metric space.
  have : T2Space M := e.isEmbedding.t2Space
  obtain ⟨W, hW, heW, -, r, hr, hre, hsub⟩ :=
    e.exists_contMDiffOn_retraction_forall_isSubmersionAt isOpen_univ (subset_univ _)
  -- A positive continuous radius around `e`, as in `SmoothEmbedding.exists_contMDiff_homotopyRel`
  -- for the identity map of `M`; its minimum over the compact `M` is a uniform radius.
  obtain ⟨δ, hδpos, hδ⟩ := hW.exists_continuous_pos_forall_dist_lt_retraction hr.continuousOn
    e.contMDiff.continuous continuous_id (fun x ↦ heW (mem_range_self x)) hre hD
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty δ.continuous.continuousOn
  exact ⟨W, hW, heW, r, hr, hre, hsub, δ x₀, hδpos x₀,
    fun x v hv ↦ hδ x v (hv.trans_le (hx₀ (mem_univ x)))⟩

end Metric

end TauCeti.SmoothEmbedding
