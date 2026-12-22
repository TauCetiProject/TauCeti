/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Gradient
import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Topology.VectorBundle.Smul

/-!
# Normals of a map for a nondegenerate metric

Let `g` be a nondegenerate metric of any signature and any class `C^k`, continuous metrics
included, on a manifold `M`, and let `F : S → M` be a map from a manifold `S`. A *normal* of `F` on
a set `s ⊆ S` is a section `L` of the ambient tangent bundle along `F` that is continuous on `s`,
vanishes nowhere on `s`, and is orthogonal there to the tangent image `dF_y(T_y S)`. Normals
restrict to subsets and can be rescaled by continuous nowhere vanishing functions. The metric
gradient of a `C¹` function with nonzero differential that is locally constant along `F` is a
normal of `F`.

For a null hypersurface the normals are its null normals; see
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNullHypersurface`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn`: normals of a map on a subset of its
  source.

## Main results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.mem_orthogonal`: a normal lies in the
  orthogonal complement of the tangent image.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsNormalOn.smul`: rescaling a normal.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isNormalOn_gradient`: the gradient of a function
  that is locally constant along a map is a normal.
-/

public section

noncomputable section

open Bundle Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {k : ℕ∞ω}
  (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

variable (J) in
/-- A **normal** on `s` of a map `F : S → M`: a section `L` of the ambient tangent bundle along `F`
that is continuous on `s`, vanishes nowhere on `s` and is orthogonal there to the tangent image of
`F`. For a null hypersurface it is a *null normal*, a null vector tangent to `F`; see
`IsNormalOn.isNull` and `IsNormalOn.mem_range_mfderiv`. -/
structure IsNormalOn (F : S → M) (L : (y : S) → TangentSpace I (F y)) (s : Set S) : Prop where
  /-- The section is continuous on `s`. -/
  continuousOn : ContinuousOn (fun y ↦ TotalSpace.mk' E (E := TangentSpace I) (F y) (L y)) s
  /-- The section vanishes nowhere on `s`. -/
  ne_zero : ∀ y ∈ s, L y ≠ 0
  /-- The section is orthogonal to the tangent image. -/
  apply_mfderiv : ∀ y ∈ s, ∀ v : TangentSpace J y, g (F y) (L y) (mfderiv J I F y v) = 0

variable {g} {F : S → M}

namespace IsNormalOn

variable {L : (y : S) → TangentSpace I (F y)} {s : Set S}

/-- A normal on a set is one on every subset. -/
theorem mono {t : Set S} (hL : g.IsNormalOn J F L s) (hts : t ⊆ s) : g.IsNormalOn J F L t :=
  ⟨hL.continuousOn.mono hts, fun y hy ↦ hL.ne_zero y (hts hy),
    fun y hy ↦ hL.apply_mfderiv y (hts hy)⟩

/-- A normal lies in the orthogonal complement of the tangent image. -/
theorem mem_orthogonal (hL : g.IsNormalOn J F L s) {y : S} (hy : y ∈ s) :
    L y ∈ (g (F y)).toBilinForm.orthogonal (mfderiv J I F y).range := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨v, rfl⟩
  rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]
  exact hL.apply_mfderiv y hy v

/-- Rescaling a normal by a continuous nowhere vanishing function gives a normal. -/
theorem smul {c : S → ℝ} (hL : g.IsNormalOn J F L s) (hc : ContinuousOn c s)
    (hc0 : ∀ y ∈ s, c y ≠ 0) : g.IsNormalOn J F (fun y ↦ c y • L y) s :=
  ⟨(VectorBundle.continuous_smul ℝ E (TangentSpace I : M → Type _)).comp_continuousOn
      (hc.prodMk hL.continuousOn),
    fun y hy ↦ smul_ne_zero (hc0 y hy) (hL.ne_zero y hy), fun y hy v ↦ by
      rw [map_smul, smul_apply, hL.apply_mfderiv y hy v, smul_zero]⟩

end IsNormalOn

variable [FiniteDimensional ℝ E]

/-- **Gradients are normals.** If `u` is `C¹` with nonzero differential at the points of `F(s)` and
is locally constant along `F` near each point of `s`, then `grad u` is a normal of `F` on `s`. -/
theorem isNormalOn_gradient {u : M → ℝ} {s : Set S} (hF : ContinuousOn F s)
    (hu : ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ) 1 u (F y)) (hdu : ∀ y ∈ s, mvfderiv I u (F y) ≠ 0)
    (hconst : ∀ y ∈ s, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) :
    g.IsNormalOn J F (fun y ↦ g.gradient u (F y)) s := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ g.gradient_eq_zero_iff.not.mpr (hdu y hy), fun y hy v ↦ ?_⟩
  · exact (g.continuousAt_gradient (hu y hy)).comp_continuousWithinAt (f := F) (hF y hy)
  · have h : mfderiv J I F y v ∈ (mvfderiv I u (F y)).ker := by
      rw [ker_mvfderiv]
      exact range_mfderiv_le_ker_mfderiv_of_eventually_eq (hconst y hy) ⟨v, rfl⟩
    rw [apply_gradient_left]
    exact LinearMap.mem_ker.mp h

end TauCeti.Manifold.ContMDiffNondegenerateMetric
