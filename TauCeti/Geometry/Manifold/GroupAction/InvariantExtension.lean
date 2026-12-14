/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension.Basic
public import Mathlib.Geometry.Manifold.Algebra.SMul
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Invariant extension of invariant functions for compact group actions

Let a compact group `G`, itself a smooth manifold, act smoothly on a Hausdorff σ-compact manifold
`M` modelled on a finite-dimensional space, and let `i : S → M` be a smooth embedding of a
boundaryless manifold with closed `G`-invariant image. A vector-valued `C^k` map `f` on `S` which
is invariant in the sense that `f s' = f s` whenever `i s' = a • i s` extends to a `G`-invariant
`C^k` map on `M` (`Manifold.IsSmoothEmbedding.exists_contMDiff_smul_invariant_comp_eq`).

The extension is the average `F x = ∫ F₀ (a • x) da` over the normalized Haar measure of any `C^k`
extension `F₀` of `f` (`Manifold.IsSmoothEmbedding.exists_contMDiff_extension_of_isClosed_range`).
Averaging keeps the values on the image of `i`, where every translate `a • i s` is a point
`i s'` at which `F₀` takes the value `f s`, and it is smooth by differentiation under the integral
over the compact parameter space `G`.

This is the step that identifies the smooth functions on a quotient of an invariant closed
submanifold, such as the reduced space of a regular level of a moment map, with restrictions of
invariant smooth functions on the ambient manifold.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

variable {E E' EG V H H' HG S M G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V] {k : ℕ∞}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace HG]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {IG : ModelWithCorners ℝ EG HG}
  [TopologicalSpace S] [ChartedSpace H S] [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [ChartedSpace HG G] [IsManifold IG ∞ G] [MulAction G M] [ContMDiffSMul IG J ∞ G M]

variable (IG) in
include IG in
/-- **Invariant functions on an invariant closed submanifold extend invariantly.** Let a compact
group act smoothly on a Hausdorff σ-compact manifold, and let `i` be a smooth embedding whose
image is closed and invariant: every translate `a • i s` is a point `i s'` of the image. A `C^k`
map `f` on the source with `f s' = f s` whenever `i s' = a • i s` is the restriction `F ∘ i` of a
`C^k` map `F` on the ambient manifold with `F (a • x) = F x` for every `a` and `x`. -/
theorem exists_contMDiff_smul_invariant_comp_eq {i : S → M} (hi : IsSmoothEmbedding I J k i)
    (hclosed : IsClosed (range i)) (hiG : ∀ (a : G) (s : S), a • i s ∈ range i) {f : S → V}
    (hf : ContMDiff I 𝓘(ℝ, V) k f) (hfG : ∀ (a : G) (s s' : S), i s' = a • i s → f s' = f s) :
    ∃ F : M → V, ContMDiff J 𝓘(ℝ, V) k F ∧ (∀ (a : G) x, F (a • x) = F x) ∧ F ∘ i = f := by
  borelize G
  have hk : (k : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
  have : IsManifold J k M := .of_le hk
  have : IsManifold IG k G := .of_le hk
  obtain ⟨F₀, hF₀, hF₀i⟩ := hi.exists_contMDiff_extension_of_isClosed_range hclosed hf
  set μ := TauCeti.haarProb G
  refine ⟨fun x ↦ ∫ a, F₀ (a • x) ∂μ, ?_, fun b x ↦ ?_, funext fun s ↦ ?_⟩
  · exact ContMDiff.parametric_integral (μ := μ) (n := k)
      (hF₀.comp (((contMDiff_smul (I := IG) (I' := J) (n := ∞)).of_le hk).comp
        (contMDiff_snd.prodMk contMDiff_fst)))
  · -- Right invariance of the Haar measure.
    simpa only [smul_smul] using integral_mul_right_eq_self (μ := μ) (fun a ↦ F₀ (a • x)) b
  · -- Every translate of `i s` is a point `i s'` of the image, where `F₀` takes the value `f s`.
    have hconst : ∀ a : G, F₀ (a • i s) = f s := fun a ↦ by
      obtain ⟨s', hs'⟩ := hiG a s
      rw [← hs', ← Function.comp_apply (f := F₀), hF₀i, hfG a s s' hs']
    simp [hconst]

end Manifold.IsSmoothEmbedding
