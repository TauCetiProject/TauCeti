/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Topology.UniformSpace.HeineCantor
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Uniform comparison of continuous metric families

On compact sets, a continuous metric family is uniformly bounded above and below by a reference
metric. Its variation with respect to the parameter has a uniform bound in the same norm.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContinuousRiemannianBundle F V]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ F V} {s : Set ℝ}

/-- On a compact parameter set and a compact subset of the base, the inner products in a continuous
metric family have uniform positive lower and upper bounds in a continuous reference norm. -/
theorem IsContinuousMetricFamilyOn.exists_uniform_inner_bounds
    (hg : IsContinuousMetricFamilyOn g s) (hs : IsCompact s) (hK : IsCompact K) :
    ∃ m > 0, ∃ C > 0, ∀ t ∈ s, ∀ x ∈ K, ∀ v : V x,
      m * ‖v‖ ^ 2 ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ C * ‖v‖ ^ 2 := by
  have hprod := hs.prod hK
  have hφ := (isContinuousMetricFamilyOn_iff.mp hg).mono (prod_mono Subset.rfl (subset_univ K))
  obtain ⟨m, hm, hlo⟩ := hprod.exists_pos_forall_mul_norm_sq_le_bundle (b := Prod.snd)
    (φ := fun q ↦ (g q.1).inner q.2) hφ fun q _ v hv ↦ (g q.1).toRiemannianMetric.pos _ _ hv
  obtain ⟨N, hN⟩ := hprod.exists_bound_of_continuousOn_bilinear_bundle (b := Prod.snd) hφ
  refine ⟨m, hm, max 1 N, one_pos.trans_le (le_max_left _ _), fun t ht x hx v ↦
    ⟨hlo (t, x) ⟨ht, hx⟩ v, ?_⟩⟩
  calc
    (g t).inner x v v ≤ ‖(g t).inner x v v‖ := Real.le_norm_self _
    _ ≤ max 1 N * ‖v‖ * ‖v‖ :=
      ((g t).inner x).le_of_opNorm₂_le_of_le
        ((hN (t, x) ⟨ht, hx⟩).trans (le_max_right _ _)) le_rfl le_rfl
    _ = max 1 N * ‖v‖ ^ 2 := by ring

/-- On compact sets, the variation of a continuous family's inner product in time is uniformly
small relative to the squared reference norm of the fibre vector. -/
theorem IsContinuousMetricFamilyOn.exists_inner_time_modulus
    (hg : IsContinuousMetricFamilyOn g s) (hs : IsCompact s) (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ s, ∀ u ∈ s, |t - u| < δ → ∀ x ∈ K, ∀ v : V x,
        |(g t).inner x v v - (g u).inner x v v| ≤ ε * ‖v‖ ^ 2 := by
  let U := {v : TotalSpace F V | v.proj ∈ K ∧ ‖v.snd‖ ≤ 1} ∩ {v | ‖v.snd‖ = 1}
  have hU : IsCompact U := (hK.norm_le_bundle (F := F) (E := V) 1).inter_right
    (isClosed_eq (TauCeti.continuous_norm_bundle F V) continuous_const)
  have hdiag : ContinuousOn (fun z : ℝ × TotalSpace F V ↦
      (g z.1).inner z.2.proj z.2.snd z.2.snd) (s ×ˢ U) :=
    hg.continuousOn_inner_comp continuous_fst.continuousOn (fun _ hz ↦ hz.1)
      continuous_snd.continuousOn continuous_snd.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := hdiag.exists_dist_lt_uniformOn_right hs hU hε
  refine ⟨δ, hδ, fun t ht u hu htu x hx v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hvnorm := norm_smul_inv_norm (𝕜 := ℝ) hv
  have h := hmod t ht u hu (TotalSpace.mk' F x (‖v‖⁻¹ • v))
    ⟨⟨hx, hvnorm.le⟩, hvnorm⟩ (by simpa only [Real.dist_eq] using htu)
  rw [((g t).inner x).apply_self_eq_norm_sq_mul_apply_inv_norm_smul v,
    ((g u).inner x).apply_self_eq_norm_sq_mul_apply_inv_norm_smul v, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg ‖v‖), mul_comm ε]
  exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using h.le) (sq_nonneg _)

end TauCeti
