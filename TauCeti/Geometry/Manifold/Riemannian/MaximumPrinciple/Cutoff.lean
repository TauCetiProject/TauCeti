/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple.Localized
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Family
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Spatial cutoffs for a smooth metric family

A fixed squared cutoff has a uniform bound on its Laplacian and on the squared gradient
relative to the cutoff. Both bounds hold on a compact time and space slab. The cutoff
provides lower supports for the localized quadratic heat comparison.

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
  [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}

/-- The square of a twice differentiable function gives a time-independent lower barrier
whose heat bound uses its Laplacian and whose gradient bound uses the original function. -/
theorem HasParabolicLowerBarrierAt.of_timeIndependent
    {f : M → ℝ} {t L D : ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hgrad : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      ‖mgradient I f x‖ ^ 2 ≤ D)
    (hlap : let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
      (-laplaceBeltrami I (fun y ↦ f y ^ 2) x) ≤ L) :
    HasParabolicLowerBarrierAt I g (fun _ y ↦ f y ^ 2) 1 L (4 * D) t x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(g t).toRiemannianMetric⟩
  refine HasParabolicLowerBarrierAt.mk ⟨fun _ y ↦ f y ^ 2, 0, hf.pow 2, rfl,
    Eventually.of_forall fun _ ↦ le_rfl, Eventually.of_forall fun _ ↦ le_rfl,
    hasDerivWithinAt_const _ _ _, ?_, ?_⟩
  · rw [one_mul, norm_sq_mgradient_sq (hf.mdifferentiableAt (by simp))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad (by norm_num)) (sq_nonneg _)
  · simpa only [zero_sub, one_mul] using hlap

/-- A compact spatial region admits a fixed smooth cutoff with compact support, equal to one
on a closed core in its interior and zero outside the interior. The lower-barrier bounds are
uniform for `t ∈ [0, T]` and `x ∈ C`. -/
theorem exists_timeIndependent_parabolicCutoff_of_isCompact [T2Space M]
    {C F : Set M} (hC : IsCompact C) (hF : IsClosed F) (hFC : F ⊆ interior C)
    {T : ℝ} (hT : 0 ≤ T) (hg : IsSmoothMetricFamilyOn g (Icc 0 T)) :
    ∃ (χ : M → ℝ) (L G : ℝ), CMDiff ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
      HasCompactSupport χ ∧ EqOn χ 1 F ∧ tsupport χ ⊆ interior C ∧ 0 ≤ L ∧ 0 ≤ G ∧
      ∀ t ∈ Icc 0 T, ∀ x ∈ C,
        HasParabolicLowerBarrierAt I g (fun _ ↦ χ) 1 L G t x := by
  have hcompactF : IsCompact F := hC.of_isClosed_subset hF (hFC.trans interior_subset)
  obtain ⟨f, hf, hplateau, _, hsupp, hrange⟩ :=
    hcompactF.exists_contMDiff_one_nhds_tsupport_subset I isOpen_interior hFC
  let χ : M → ℝ := fun x ↦ f x ^ 2
  have hχ : CMDiff ∞ χ := hf.pow 2
  obtain ⟨hlcont, hgcont⟩ := continuousOn_laplaceBeltrami_and_norm_sq_mgradient_family_Icc
    hT g (hg.contMDiffOn.of_le (by simp)) isOpen_univ (subset_univ C)
    ((hχ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contMDiffOn)
    ((hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn)
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod hC).bddAbove_image hgcont
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hC).bddAbove_image hlcont.neg
  have hsquared : Function.support χ ⊆ Function.support f := by
    intro x hx h
    exact hx (by simp [χ, h])
  have hχsupp : tsupport χ ⊆ interior C := (closure_mono hsquared).trans hsupp
  refine ⟨χ, max 0 A, 4 * max 0 D, hχ, ?_, ?_, ?_, hχsupp, le_max_left _ _,
    by positivity, ?_⟩
  · rintro y ⟨x, rfl⟩
    exact ⟨sq_nonneg _, (pow_le_pow_left₀ (hrange x).1 (hrange x).2 2).trans_eq (one_pow 2)⟩
  · exact hC.of_isClosed_subset (isClosed_tsupport _) (hχsupp.trans interior_subset)
  · intro x hx
    simp only [χ, hplateau.self_of_nhdsSet x hx, one_pow, Pi.one_apply]
  intro t ht x hx
  refine HasParabolicLowerBarrierAt.of_timeIndependent ((hf x).of_le (by simp)) ?_ ?_
  · exact (hD ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 D)
  · exact (hA ⟨(t, x), ⟨ht, hx⟩, rfl⟩).trans (le_max_right 0 A)

end TauCeti.Manifold
