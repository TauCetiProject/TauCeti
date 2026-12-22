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
with a pullback along a smooth map on that set. The cutoff extends the weighted bilinear
form by zero. Injectivity of the derivative is needed only where the cutoff is one, since
elsewhere a positive multiple of the background metric supplies positive definiteness.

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

variable [FiniteDimensional ℝ E]

/-- Interpolate a background metric with the pullback of a second metric along a map that is
`C^(n+1)` on an open set containing the topological support of the `C^n` weight. The map has
injective derivative wherever the weight is one. -/
def interpolatePullback (ha : ContMDiff I 𝓘(ℝ) n a) (ha₀ : ∀ x, 0 ≤ a x)
    (ha₁ : ∀ x, a x ≤ 1) (hU : IsOpen U) (haU : tsupport a ⊆ U)
    (hf : ContMDiffOn I J (n + 1) f U) (hinj : ∀ x, a x = 1 → Injective (mfderiv I J f x)) :
    ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _) := by
  let b : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := fun x ↦
    (1 - a x) • g.inner x + a x • ((ContinuousLinearMap.precomp ℝ (mfderiv I J f x)).comp
      ((h.inner (f x)).comp (mfderiv I J f x)))
  refine ofPositiveDefiniteSection ⟨b,
    ((contMDiff_const.sub ha).smul_section g.contMDiff).add_section
      (h.contMDiff_smul_pullback_of_tsupport ha hU haU hf)⟩ ?_
  refine (TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2 ⟨?_, ?_⟩
  · refine (TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun x v w ↦ ?_
    simp [b, g.symm x v w, h.symm (f x) (mfderiv I J f x v) (mfderiv I J f x w)]
  · intro x v hv
    simp only [ContMDiffSection.coeFn_mk, b, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, smul_eq_mul]
    rcases (ha₁ x).eq_or_lt with hone | hlt
    · have hnonzero := (map_ne_zero_iff (mfderiv I J f x) (hinj x hone)).2 hv
      simpa [hone] using h.pos (f x) _ hnonzero
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) (g.pos x v hv))
        (mul_nonneg (ha₀ x) (h.toRiemannianMetric.inner_self_nonneg (f x) _))

variable {g h f a} {ha : ContMDiff I 𝓘(ℝ) n a} {ha₀ : ∀ x, 0 ≤ a x}
  {ha₁ : ∀ x, a x ≤ 1} {hU : IsOpen U} {haU : tsupport a ⊆ U}
  {hf : ContMDiffOn I J (n + 1) f U} {hinj : ∀ x, a x = 1 → Injective (mfderiv I J f x)}

/-- The interpolated inner product is the weighted sum of the background and pullback forms. -/
@[simp]
theorem interpolatePullback_inner (x : M) (v w : TangentSpace I x) :
    (g.interpolatePullback h f a ha ha₀ ha₁ hU haU hf hinj).inner x v w =
      (1 - a x) * g.inner x v w + a x * h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) := by
  simp [interpolatePullback]

end Bundle.ContMDiffRiemannianMetric
