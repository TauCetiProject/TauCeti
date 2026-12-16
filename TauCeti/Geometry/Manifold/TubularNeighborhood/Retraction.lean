/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
public import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Submersive tubular retractions

Let `e : M → V` be a smooth embedding of a manifold with a boundaryless model into a
finite-dimensional real normed space. A tubular neighbourhood of the image gives a smooth
retraction `r : W → M` of an open neighbourhood `W` of the image
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction`). The retraction can be chosen to be a
submersion at every point of `W`
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_isSubmersionAt`): since `r ∘ e = id`,
the derivative of `r` at a point `e x` has the right inverse `de_x`, so `r` is a submersion there,
and submersion points form an open set.

When `M` is compact, the retraction also has a uniform radius
(`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_forall_dist_lt`): for every neighbourhood
`D` of the diagonal of `M` there is `ε > 0` such that every `v` within `ε` of `e x` lies in `W`,
and `(r v, x) ∈ D`. This is the form used to perturb maps into `M` relative to a closed set
through the ambient space: a perturbation `e (f x) + s` with `‖s‖ < ε` is pushed back to `M` by
`r`, it stays `D`-close to `f`, and `r` is a submersion in the perturbation parameter (Lee,
*Introduction to Smooth Manifolds*, proof of Theorem 6.36).

## Main results

* `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_isSubmersionAt`: a smooth retraction onto
  the image which is a submersion on its whole domain.
* `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction_forall_dist_lt`: for a compact source, such
  a retraction together with a uniform radius controlled by a neighbourhood of the diagonal.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013,
  Theorems 6.24 and 6.36.
-/

public section

noncomputable section

open Function Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]

/-- **A submersive tubular retraction.** A smooth embedding `e` of a manifold with a boundaryless
model into a finite-dimensional real normed space has, inside any open neighbourhood `O` of its
image, an open neighbourhood `W` of the image with a smooth retraction `r : W → M`, `r ∘ e = id`,
which is a submersion at every point of `W`. -/
theorem exists_contMDiffOn_retraction_isSubmersionAt (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V)
    {O : Set V} (hO : IsOpen O) (heO : range e ⊆ O) :
    ∃ W : Set V, IsOpen W ∧ range e ⊆ W ∧ W ⊆ O ∧ ∃ r : V → M,
      ContMDiffOn 𝓘(ℝ, V) I ∞ r W ∧ (∀ x, r (e x) = x) ∧
      ∀ v ∈ W, IsSubmersionAt 𝓘(ℝ, V) I ∞ r v := by
  obtain ⟨W, hW, heW, hWO, r, hr, hre⟩ := e.exists_contMDiffOn_retraction hO heO
  refine ⟨W ∩ {v | IsSubmersionAt 𝓘(ℝ, V) I ∞ r v}, hW.inter isOpen_isSubmersionAt, ?_,
    inter_subset_left.trans hWO, r, hr.mono inter_subset_left, hre, fun v hv ↦ hv.2⟩
  rintro _ ⟨x, rfl⟩
  have hxW : e x ∈ W := heW (mem_range_self x)
  -- The derivative of `r` at `e x` has the right inverse `de_x`, since `r ∘ e = id`.
  have hrx : MDifferentiableAt 𝓘(ℝ, V) I r (e x) :=
    (hr.contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt (by simp)
  have hs : Surjective (mfderiv 𝓘(ℝ, V) I r (e x)) :=
    hrx.surjective_mfderiv_of_eventuallyEq_id (e.contMDiff.mdifferentiableAt (x := x) (by simp))
      (Filter.Eventually.of_forall hre)
  exact ⟨hxW,
    (hr.isSubmersionAtOfComplement_of_surjective_mfderiv hW hxW (by simp) hs).isSubmersionAt⟩

/-- **A submersive tubular retraction with a uniform radius.** For a smooth embedding `e` of a
compact manifold with a boundaryless model into a finite-dimensional real normed space,
and a neighbourhood `D` of the diagonal of `M`, there are an open neighbourhood `W` of the image, a
smooth retraction `r : W → M` which is a submersion at every point of `W`, and a radius `ε > 0`
such that every `v` within `ε` of a point `e x` lies in `W`, with `(r v, x) ∈ D`. -/
theorem exists_contMDiffOn_retraction_forall_dist_lt [CompactSpace M]
    (e : SmoothEmbedding I 𝓘(ℝ, V) ∞ M V) {D : Set (M × M)} (hD : D ∈ 𝓝ˢ (diagonal M)) :
    ∃ W : Set V, IsOpen W ∧ range e ⊆ W ∧ ∃ r : V → M,
      ContMDiffOn 𝓘(ℝ, V) I ∞ r W ∧ (∀ x, r (e x) = x) ∧
      (∀ v ∈ W, IsSubmersionAt 𝓘(ℝ, V) I ∞ r v) ∧
      ∃ ε > 0, ∀ x v, dist v (e x) < ε → v ∈ W ∧ (r v, x) ∈ D := by
  -- `M` is Hausdorff, as it embeds in a normed space.
  have : T2Space M := e.isEmbedding.t2Space
  obtain ⟨W, hW, heW, -, r, hr, hre, hsub⟩ :=
    e.exists_contMDiffOn_retraction_isSubmersionAt isOpen_univ (subset_univ _)
  have hrc : ContinuousOn r W := hr.continuousOn
  -- The pairs `(x, v)` with `v ∈ W` and `(r v, x)` in the interior of `D` form an open set
  -- containing the graph of `e`. A positive continuous radius around that graph stays in it, and
  -- its minimum over the compact `M` is a uniform radius.
  let Ω : Set (M × V) := (univ ×ˢ W) ∩ (fun p ↦ (r p.2, p.1)) ⁻¹' interior D
  have hΩ : IsOpen Ω := ContinuousOn.isOpen_inter_preimage
    ((hrc.comp continuousOn_snd fun (_ : M × V) hp ↦ (mem_prod.1 hp).2).prodMk
      continuous_fst.continuousOn) (isOpen_univ.prod hW) isOpen_interior
  have heΩ (x : M) : (x, e x) ∈ Ω :=
    ⟨⟨mem_univ x, heW (mem_range_self x)⟩, subset_interior_iff_mem_nhdsSet.2 hD (by simp [hre])⟩
  obtain ⟨δ, hδpos, hδΩ⟩ := hΩ.exists_continuous_pos_forall_dist_lt e.contMDiff.continuous heΩ
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty δ.continuous.continuousOn
  refine ⟨W, hW, heW, r, hr, hre, hsub, δ x₀, hδpos x₀, fun x v hv ↦ ?_⟩
  have h := hδΩ x v (hv.trans_le (hx₀ (mem_univ x)))
  exact ⟨h.1.2, interior_subset h.2⟩

end TauCeti.SmoothEmbedding
