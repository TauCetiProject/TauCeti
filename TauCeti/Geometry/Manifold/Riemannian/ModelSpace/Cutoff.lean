/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Section
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Convex.Basic
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Cutoff extensions of Riemannian metrics on a model space

A bounded symmetric field of bilinear forms on a ball extends to a metric on the whole model
space. The extension preserves the field on a smaller ball and agrees with the flat inner
product outside the outer ball. Any radial identity of the field persists globally.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorem 1.36.
* [Poincaré submission](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private noncomputable def withFlat (f : F → ℝ) (B : F → F →L[ℝ] F →L[ℝ] ℝ)
    (x : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  let flat : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  f x • B x + (1 - f x) • flat

private theorem withFlat_apply (f : F → ℝ) (B : F → F →L[ℝ] F →L[ℝ] ℝ) (x v w : F) :
    withFlat f B x v w = f x * B x v w + (1 - f x) * Inner.inner ℝ v w := by
  rw [← innerSL_apply_apply]
  rfl

private theorem contDiff_withFlat [FiniteDimensional ℝ F] {s : Set F} (hs : IsOpen s)
    {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ s) {B : F → F →L[ℝ] F →L[ℝ] ℝ} (hB : ContDiffOn ℝ ∞ B s) :
    ContDiff ℝ ∞ (withFlat f B) := by
  apply contDiff_clm_apply_iff.2
  intro v
  apply contDiff_clm_apply_iff.2
  intro w
  simp only [withFlat_apply]
  have hBvw := contDiffOn_clm_apply.mp (contDiffOn_clm_apply.mp hB v) w
  have hcutoff : ContDiffOn ℝ ∞ (fun x : F ↦ f x • B x v w) univ :=
    TauCeti.contDiffOn_smul_of_tsupport_subset hf.contDiffOn
      (by simpa only [univ_inter] using hBvw) hs hfs
  simpa only [smul_eq_mul] using
    (contDiffOn_univ.1 hcutoff).add ((contDiff_const.sub hf).mul contDiff_const)

private theorem quadraticBounds_withFlat {s : Set F} {f : F → ℝ}
    (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) (hfs : Function.support f ⊆ s)
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (hB : ∀ x ∈ s, ∀ v, a * ‖v‖ ^ 2 ≤ B x v v ∧ B x v v ≤ b * ‖v‖ ^ 2) (x v : F) :
    a * ‖v‖ ^ 2 ≤ withFlat f B x v v ∧ withFlat f B x v v ≤ b * ‖v‖ ^ 2 := by
  rw [withFlat_apply, real_inner_self_eq_norm_sq]
  have hflat : ‖v‖ ^ 2 ∈ Icc (a * ‖v‖ ^ 2) (b * ‖v‖ ^ 2) := by
    apply mem_Icc.mpr
    simpa only [one_mul] using And.intro (mul_le_mul_of_nonneg_right ha (sq_nonneg ‖v‖))
      (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖))
  by_cases hx : f x = 0
  · simpa only [hx, zero_mul, sub_zero, one_mul, zero_add] using mem_Icc.mp hflat
  · exact mem_Icc.mp ((convex_Icc (𝕜 := ℝ) _ _)
      (mem_Icc.mpr (hB x (hfs (Function.mem_support.mpr hx)) v))
      hflat (hf₀ x) (sub_nonneg.mpr (hf₁ x)) (add_sub_cancel _ _))

private theorem symm_withFlat {s : Set F} {f : F → ℝ} (hfs : Function.support f ⊆ s)
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} (hB : ∀ x ∈ s, ∀ v w, B x v w = B x w v) (x v w : F) :
    withFlat f B x v w = withFlat f B x w v := by
  simp only [withFlat_apply]
  by_cases hx : f x = 0
  · simp [hx, real_inner_comm]
  · rw [hB x (hfs (Function.mem_support.mpr hx)), real_inner_comm v w]

/-- Extend a field of symmetric forms on `ball 0 R` to a smooth metric that agrees with it on
`ball 0 r` and is flat outside `ball 0 R`. If the given quadratic bounds contain the flat norm,
the metric has those same bounds. The radial identity, whenever it holds on `ball 0 R`, also
holds for the extension on the whole space. -/
theorem exists_eqOn_ball_of_quadraticBounds [FiniteDimensional ℝ F] {r R a b : ℝ}
    (hr : 0 < r) (hrR : r < R) (ha : 0 < a) (ha₁ : a ≤ 1) (hb₁ : 1 ≤ b)
    {B : F → F →L[ℝ] F →L[ℝ] ℝ} (hB : ContDiffOn ℝ ∞ B (Metric.ball 0 R))
    (hsymm : ∀ x ∈ Metric.ball 0 R, ∀ v w, B x v w = B x w v)
    (hbound : ∀ x ∈ Metric.ball 0 R, ∀ v, a * ‖v‖ ^ 2 ≤ B x v v ∧ B x v v ≤ b * ‖v‖ ^ 2) :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (TangentSpace 𝓘(ℝ, F) : F → Type _),
      EqOn g.inner B (Metric.ball 0 r) ∧
      (∀ x v : F, a * ‖v‖ ^ 2 ≤ g.inner x v v ∧ g.inner x v v ≤ b * ‖v‖ ^ 2) ∧
      ((∀ x ∈ Metric.ball 0 R, ∀ v, B x x v = Inner.inner ℝ x v) →
        ∀ x v : F, g.inner x x v = Inner.inner ℝ x v) ∧
      ∀ x, R ≤ ‖x‖ → g.inner x = innerSL ℝ := by
  let f : ContDiffBump (0 : F) := ⟨r, (r + R) / 2, hr, by linarith⟩
  -- Read the radii from the definition of the bump.
  have hIn : f.rIn = r := rfl
  have hOut : f.rOut = (r + R) / 2 := rfl
  have hf : tsupport f ⊆ Metric.ball 0 R := by
    rw [f.tsupport_eq, hOut]
    exact Metric.closedBall_subset_ball (by linarith)
  have hfs : Function.support f ⊆ Metric.ball 0 R := (subset_tsupport f).trans hf
  have hquad := quadraticBounds_withFlat (fun _ ↦ f.nonneg) (fun _ ↦ f.le_one) hfs ha₁ hb₁ hbound
  obtain ⟨g, hg⟩ := exists_inner_eq_of_contDiff_symm_pos
    (contDiff_withFlat Metric.isOpen_ball f.contDiff hf hB) (symm_withFlat hfs hsymm)
    (fun x v hv ↦ (mul_pos ha (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hquad x v).1)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Metric.ball (0 : F) f.rIn := by simpa only [hIn] using hx
    rw [hg]
    ext v w
    simp only [withFlat_apply, f.one_of_mem_closedBall (Metric.ball_subset_closedBall hx'),
      one_mul, sub_self, zero_mul, add_zero]
  · rw [hg]
    exact hquad
  · intro hrad x v
    rw [hg]
    -- The left-hand form evaluates on the model-space tangent fiber, whose vectors are in `F`.
    change withFlat f B x x v = Inner.inner ℝ x v
    rw [withFlat_apply]
    by_cases hx : f x = 0
    · simp [hx]
    · rw [hrad x (hfs (Function.mem_support.mpr hx))]
      ring
  · intro x hx
    have hfx : f x = 0 := f.zero_of_le_dist (by
      rw [dist_zero_right, hOut]
      exact (show (r + R) / 2 ≤ R by linarith).trans hx)
    rw [hg]
    ext v w
    simp only [withFlat_apply, hfx, zero_mul, zero_add, sub_zero, one_mul]
    exact (innerSL_apply_apply ℝ (v : F) (w : F)).symm

end Bundle.ContMDiffRiemannianMetric
