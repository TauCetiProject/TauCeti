/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family

/-!
# Pullback of smooth metric families

A fixed smooth immersion preserves the joint space-time regularity of a metric
family on an arbitrary time set.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti.IsSmoothMetricFamilyOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J 1 N]
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {s : Set ℝ} {f : M → N}

/-- A fixed immersion preserves joint smoothness of the pulled-back metric family. -/
theorem pullback (hg : IsSmoothMetricFamilyOn g s) (hf : ContMDiff I J (∞ + 1) f)
    (hi : ∀ x, Function.Injective (mfderiv I J f x)) :
    IsSmoothMetricFamilyOn (fun t ↦ (g t).pullback f hf hi) s := by
  rw [isSmoothMetricFamilyOn_iff]
  intro p hp
  have hc : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod J) ∞ (fun q : ℝ × M ↦ (q.1, f q.2)) :=
    contMDiff_fst.prodMk ((hf.of_le le_self_add).comp contMDiff_snd)
  have hmaps : MapsTo (fun q : ℝ × M ↦ (q.1, f q.2))
      (s ×ˢ (univ : Set M)) (s ×ˢ (univ : Set N)) :=
    fun q hq ↦ ⟨hq.1, mem_univ (f q.2)⟩
  have hb := (hg.contMDiffOn.comp hc.contMDiffOn hmaps) p hp
  have hsnd : ContMDiffAt (𝓘(ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) p :=
    contMDiffAt_snd
  have hL := ((hf p.2).mfderiv_const le_rfl).comp p hsnd
  have hform := contMDiffWithinAt_trivializationAt_bilinearForm_pullback (I := I) (J := J)
    (g := (Prod.snd : ℝ × M → M)) (f := fun q : ℝ × M ↦ f q.2)
    (b := fun q ↦ (g q.1).inner (f q.2))
    (L := fun q ↦ mfderiv I J f q.2) hp hsnd.continuousAt.continuousWithinAt
    hb hL.contMDiffWithinAt
  have hinner (q : ℝ × M) : ((g q.1).pullback f hf hi).inner q.2 =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f q.2)).comp
        (((g q.1).inner (f q.2)).comp (mfderiv I J f q.2)) := by
    ext v w
    simp only [ContMDiffRiemannianMetric.pullback_inner, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply]
  refine contMDiffWithinAt_totalSpace_iff.mpr ⟨hsnd.contMDiffWithinAt, ?_⟩
  simpa only [hinner] using hform

end TauCeti.IsSmoothMetricFamilyOn
