/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Localized
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Family
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Family
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Spatial cutoffs for a smooth metric family

A fixed squared cutoff has a uniform bound on its Laplacian and on the squared gradient
relative to the cutoff. The bounds use compact time and compact support in space. The
cutoff provides lower supports for the localized quadratic heat comparison.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Theorems 3.27–3.29.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

section Square

variable [IsManifold I 2 M] {n : ℕ∞ω}
  {g : ℝ → ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)}

/-- The square of a function that is `C²` at the contact point gives a fixed lower barrier
whose heat bound uses its Laplacian and whose gradient bound uses the original function. -/
theorem HasParabolicLowerBarrierAt.sq_of_contMDiffAt (hn : 1 ≤ n)
    {f : M → ℝ} {t κ L D : ℝ} {x : M} (hκ : 0 ≤ κ) (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hgrad : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ‖mgradient I f x‖ ^ 2 ≤ D)
    (hlap : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
        IsContMDiffRiemannianBundle.of_le hn
      (-laplaceBeltrami I (fun y ↦ f y ^ 2) x) ≤ L) :
    HasParabolicLowerBarrierAt I g hn (fun _ y ↦ f y ^ 2) κ (κ * L) (κ * (4 * D)) t x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  refine HasParabolicLowerBarrierAt.mk ⟨fun _ y ↦ f y ^ 2, 0, hf.pow 2, rfl,
    Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall fun _ ↦ le_rfl,
    hasDerivWithinAt_const _ _ _, ?_, ?_⟩
  · rw [(hf.mdifferentiableAt (by simp)).norm_sq_mgradient_sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad (by norm_num)) hκ) (sq_nonneg _)
  · simpa only [zero_sub, mul_neg] using mul_le_mul_of_nonneg_left hlap hκ

end Square

/-- A compact core `F` in the interior of `C` admits a fixed smooth cutoff equal to one on `F`.
Its support is compact and lies in the interior of `C` and in `U`, where the metric coefficients
have joint `C¹` regularity. The lower-barrier bounds are uniform for `t ∈ [0, T]` at every point. -/
theorem _root_.IsCompact.exists_timeIndependent_parabolicCutoff [T2Space M] [IsManifold I ∞ M]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
    {C F U : Set M} (hF : IsCompact F) (hFU : F ⊆ interior C ∩ U) (hU : IsOpen U)
    {T κ : ℝ} (hκ : 0 ≤ κ)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2)) (Icc 0 T ×ˢ U)) :
    ∃ (χ : M → ℝ) (L G : ℝ), CMDiff ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
      HasCompactSupport χ ∧ EqOn χ 1 F ∧ tsupport χ ⊆ interior C ∩ U ∧ 0 ≤ L ∧ 0 ≤ G ∧
      ∀ t ∈ Icc 0 T, ∀ x : M,
        HasParabolicLowerBarrierAt I g (by simp) (fun _ ↦ χ) κ L G t x := by
  obtain ⟨f, hf, hplateau, hcompact, hsupp, hrange⟩ :=
    hF.exists_contMDiff_one_nhds_tsupport_subset I (isOpen_interior.inter hU) hFU
  let χ : M → ℝ := fun x ↦ f x ^ 2
  have hχ : CMDiff ∞ χ := hf.pow 2
  have hsuppU : tsupport f ⊆ U := hsupp.trans inter_subset_right
  have hlcont := continuousOn_laplaceBeltrami_family_Icc
    g hg hU hsuppU
    ((hχ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffOn)
  have hgcont := (continuousOn_norm_sq_mgradient_family
    (fun t ↦ (g t).toContinuousRiemannianMetric) hg.continuousOn
    hU ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn)).mono
    (Set.prod_mono Set.Subset.rfl hsuppU)
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod hcompact).bddAbove_image hgcont
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hcompact).bddAbove_image hlcont.neg
  have hsquared : Function.support χ ⊆ Function.support f :=
    (Function.support_pow f two_ne_zero).le
  have hχsupp : tsupport χ ⊆ tsupport f := closure_mono hsquared
  refine ⟨χ, κ * max 0 A, κ * (4 * max 0 D), hχ, ?_, ?_, ?_, hχsupp.trans hsupp,
    by positivity, by positivity, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (hrange x).1 (hrange x).2 2).trans_eq (one_pow 2)⟩
  · exact hcompact.of_isClosed_subset (isClosed_tsupport _) hχsupp
  · intro x hx
    simp only [χ, hplateau.self_of_nhdsSet x hx, one_pow, Pi.one_apply]
  intro t ht x
  by_cases hx : x ∈ tsupport f
  · refine HasParabolicLowerBarrierAt.sq_of_contMDiffAt
      (by simp) hκ ((hf x).of_le (by simp)) ?_ ?_
    · exact (hD ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 D)
    · exact (hA ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 A)
  · have hχzero : χ x = 0 := by simp [χ, image_eq_zero_of_notMem_tsupport hx]
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
    refine ⟨⟨fun _ _ ↦ 0, 0, contMDiffAt_const, hχzero.symm,
      Eventually.of_forall fun y ↦ sq_nonneg (f y),
      Eventually.of_forall fun _ ↦ sq_nonneg (f x), hasDerivWithinAt_const _ _ _, ?_, ?_⟩⟩
    · simp [mgradient_const, hχzero]
    · simpa only [laplaceBeltrami_const, mul_zero, sub_zero] using
        mul_nonneg hκ (le_max_left 0 A)

end TauCeti.Manifold
