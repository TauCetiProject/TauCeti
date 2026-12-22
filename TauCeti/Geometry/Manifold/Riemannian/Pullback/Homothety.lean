/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Euclidean homotheties of immersions

A nonzero homothety `c • f` of a Euclidean immersion scales the induced metric by `c²`.
For `c > 0`, its relative volume density with respect to the original induced metric is
`c ^ Module.finrank ℝ E`. These formulas compute variations of the induced volume density
along the scaling family `t ↦ (1 + t) • f`.
-/

public noncomputable section

open Manifold Filter
open scoped ContDiff InnerProductSpace Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n : ℕ∞ω} {f : M → F}

local notation "gF" => (ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, F)) (F := F)
  (n := n) (V := fun y : F ↦ TangentSpace 𝓘(ℝ, F) y))

/-- Postcomposing a Euclidean immersion by a nonzero homothety rescales its induced
metric by the square of the ratio. -/
theorem pullback_const_smul
    (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : c ≠ 0) :
    (gF).pullback (c • f) ((contDiff_const_smul c).contMDiff.comp hf)
      (fun y ↦ (hf.mdifferentiable (by simp) y).injective_mfderiv_const_smul (hinj y) hc) =
      ((gF).pullback f hf hinj).rescale (fun _ ↦ c ^ 2) contMDiff_const
        (fun _ ↦ sq_pos_of_ne_zero hc) := by
  apply ContMDiffRiemannianMetric.ext
  intro x v w
  simp only [rescale_inner, pullback_ofIsContMDiffRiemannianBundle_inner,
    TauCeti.Manifold.inner_mfderiv_eq_inner_mvfderiv,
    TauCeti.mvfderiv_const_smul_field, smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, ← pow_two]

/-- For a positive ratio `c`, the relative volume density of the metric induced by `c • f`,
with respect to the metric induced by `f`, is `c ^ Module.finrank ℝ E`. -/
theorem relativeVolumeDensity_pullback_const_smul
    (hf : ContMDiff I 𝓘(ℝ, F) (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, F) f x)) {c : ℝ} (hc : 0 < c) (x : M) :
    relativeVolumeDensity ((gF).pullback f hf hinj)
      ((gF).pullback (c • f) ((contDiff_const_smul c).contMDiff.comp hf)
        (fun y ↦ (hf.mdifferentiable (by simp) y).injective_mfderiv_const_smul (hinj y) hc.ne')) x =
      c ^ Module.finrank ℝ E := by
  rw [pullback_const_smul hf hinj hc.ne']
  exact relativeVolumeDensity_homothety _ hc x

end Bundle.ContMDiffRiemannianMetric
