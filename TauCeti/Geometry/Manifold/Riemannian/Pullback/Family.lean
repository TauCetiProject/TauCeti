/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Pullback of smooth metric families

A jointly smooth family of immersions preserves the joint space-time regularity
of a metric family on an arbitrary time set.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

namespace TauCeti.IsSmoothMetricFamilyOn

variable [FiniteDimensional ℝ E] [IsManifold I 1 M] [IsManifold J 1 N]
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {s : Set ℝ} {f : M → N}

/-- Pulling the metric family back by a jointly smooth family of immersions preserves joint
smoothness on the time set of the metric family. -/
theorem pullback_timeDependent (hg : IsSmoothMetricFamilyOn g s) {Φ : ℝ → M → N}
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J ∞ (Function.uncurry Φ))
    (hi : ∀ t x, Function.Injective (mfderiv I J (Φ t) x)) :
    IsSmoothMetricFamilyOn (fun t ↦ (g t).pullback (Φ t)
      (hΦ.curry_right (x := t)) (hi t)) s := by
  rw [isSmoothMetricFamilyOn_iff]
  intro p hp
  have hc : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞
      (fun q : ℝ × M ↦ (q.1, Φ q.1 q.2)) := contMDiff_fst.prodMk hΦ
  have hb := (hg.contMDiffOn.comp hc.contMDiffOn
    (s := s ×ˢ (univ : Set M)) (fun q hq ↦ ⟨hq.1, mem_univ (Φ q.1 q.2)⟩)) p hp
  have hL := (hΦ p).mfderiv_right (m := ∞) (by simp)
  have hform := contMDiffWithinAt_trivializationAt_bilinearForm_pullback (I := I) (J := J)
    (g := (Prod.snd : ℝ × M → M)) (f := fun q : ℝ × M ↦ Φ q.1 q.2)
    (b := fun q ↦ (g q.1).inner (Φ q.1 q.2))
    (L := fun q ↦ mfderiv I J (Φ q.1) q.2) hp continuousAt_snd.continuousWithinAt
    hb hL.contMDiffWithinAt
  have hinner (q : ℝ × M) :
      ((g q.1).pullback (Φ q.1) (hΦ.curry_right (x := q.1)) (hi q.1)).inner q.2 =
        (ContinuousLinearMap.precomp ℝ (mfderiv I J (Φ q.1) q.2)).comp
          (((g q.1).inner (Φ q.1 q.2)).comp (mfderiv I J (Φ q.1) q.2)) := by
    ext v w
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply] using
      (g q.1).pullback_inner (Φ q.1) (hΦ.curry_right (x := q.1)) (hi q.1) q.2 v w
  refine contMDiffWithinAt_totalSpace_iff.mpr ⟨contMDiffWithinAt_snd, ?_⟩
  simpa only [hinner] using hform

/-- A fixed immersion preserves joint smoothness of the pulled-back metric family. -/
theorem pullback (hg : IsSmoothMetricFamilyOn g s) (hf : ContMDiff I J (∞ + 1) f)
    (hi : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsSmoothMetricFamilyOn (fun t ↦ (g t).pullback f hf hi) s := by
  exact hg.pullback_timeDependent (Φ := fun _ ↦ f)
    ((hf.of_le le_self_add).comp contMDiff_snd) (fun _ ↦ hi)

end TauCeti.IsSmoothMetricFamilyOn
