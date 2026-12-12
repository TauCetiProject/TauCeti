/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Interpolation with a local pullback metric

A smooth cutoff supported in an open set allows a Riemannian metric to be interpolated
with a pullback defined by an immersion on that set. The cutoff extends the weighted bilinear
form by zero, and its complement supplies the background metric where the immersion is unused.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Function Set
open scoped ContDiff Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N] {n : ℕ∞ω}
  (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
  (h : ContMDiffRiemannianMetric J n F (TangentSpace J : N → Type _))
  (f : M → N) (a : M → ℝ) {U : Set M}

private theorem contMDiff_weightedPullback (ha : ContMDiff I 𝓘(ℝ) n a)
    (hU : IsOpen U) (haU : tsupport a ⊆ U) (hf : ContMDiffOn I J (n + 1) f U) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (a x • ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
          ((h.inner (f x)).comp (mfderiv I J f x))))) := by
  refine ha.contMDiffOn.smul_section_of_tsupport (F := E →L[ℝ] E →L[ℝ] ℝ)
    (s := fun x ↦ (ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((h.inner (f x)).comp (mfderiv I J f x))) hU haU fun x hx ↦ ?_
  exact (h.contMDiffAt_pullback (hf.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt

variable [FiniteDimensional ℝ E]

/-- Interpolate a background metric with the pullback of a second metric along a map that is a
`C^(n+1)` immersion on an open set containing the topological support of the weight. -/
def interpolatePullback (ha : ContMDiff I 𝓘(ℝ) n a) (ha₀ : ∀ x, 0 ≤ a x)
    (ha₁ : ∀ x, a x ≤ 1) (hU : IsOpen U) (haU : tsupport a ⊆ U)
    (hf : ContMDiffOn I J (n + 1) f U) (hinj : ∀ x ∈ U, Injective (mfderiv I J f x)) :
    ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _) := by
  let b : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x ↦
    (1 - a x) • g.inner x + a x • ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((h.inner (f x)).comp (mfderiv I J f x)))
  refine ofPositiveDefiniteSection ⟨b,
    ((contMDiff_const.sub ha).smul_section g.contMDiff).add_section
      (contMDiff_weightedPullback h f a ha hU haU hf)⟩ ?_
  refine (TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2 ⟨?_, ?_⟩
  · refine (TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ ?_
    simp [b, g.symm x v w, h.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)]
  · intro x v hv
    -- Read the diagonal of the interpolated section as a real convex combination.
    change 0 < (1 - a x) * g.inner x v v +
      a x * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v)
    rcases (ha₀ x).eq_or_lt with hzero | hpos
    · simpa [← hzero] using g.pos x v hv
    · have hxU := haU (subset_tsupport a (ne_of_gt hpos))
      have hnonzero := (map_ne_zero_iff (mfderiv I J f x) (hinj x hxU)).2 hv
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (ha₁ x)) (g.pos x v hv).le)
        (mul_pos hpos (h.pos (f x) _ hnonzero))

variable {g h f a} {ha : ContMDiff I 𝓘(ℝ) n a} {ha₀ : ∀ x, 0 ≤ a x}
  {ha₁ : ∀ x, a x ≤ 1} {hU : IsOpen U} {haU : tsupport a ⊆ U}
  {hf : ContMDiffOn I J (n + 1) f U} {hinj : ∀ x ∈ U, Injective (mfderiv I J f x)}

/-- The interpolated inner product is the weighted sum of the background and pullback forms. -/
theorem interpolatePullback_inner (x : M) (v w : TangentSpace I x) :
    (g.interpolatePullback h f a ha ha₀ ha₁ hU haU hf hinj).inner x v w =
      (1 - a x) * g.inner x v w + a x * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp [interpolatePullback]

/-- At zero weight the interpolated metric is the background metric. -/
theorem interpolatePullback_inner_of_eq_zero {x : M} (hx : a x = 0) (v w : TangentSpace I x) :
    (g.interpolatePullback h f a ha ha₀ ha₁ hU haU hf hinj).inner x v w = g.inner x v w := by
  simp [interpolatePullback_inner, hx]

/-- At unit weight the interpolated metric is exactly the pullback metric. -/
theorem interpolatePullback_inner_of_eq_one {x : M} (hx : a x = 1) (v w : TangentSpace I x) :
    (g.interpolatePullback h f a ha ha₀ ha₁ hU haU hf hinj).inner x v w =
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp [interpolatePullback_inner, hx]

end Bundle.ContMDiffRiemannianMetric
