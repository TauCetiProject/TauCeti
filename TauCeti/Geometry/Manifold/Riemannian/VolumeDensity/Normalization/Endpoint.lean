/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normalization.Family
import TauCeti.Analysis.Calculus.Deriv.Blowup

/-!
# Endpoint behaviour of the volume-normalized clock

A reciprocal lower bound on the normalization scale forces the clock to diverge.
The inverse then approaches the finite terminal time, so one can transfer limits
between the original and normalized time parameters.
-/

public section

open Bundle Filter Set
open scoped ContDiff Manifold Topology
open Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [Nonempty M]

local notation "Metric" =>
  ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)

namespace TauCeti

variable {s : Set ℝ} {t₀ T c : ℝ}

/-- A reciprocal lower bound on the normalization scale near a finite endpoint
forces infinite normalized time, even if the family does not solve a flow equation. -/
theorem IsSmoothMetricFamilyOn.tendsto_volumeNormalizedTime_atTop
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (hT : s ∈ 𝓝[<] T) (hc : 0 < c)
    (hle : ∀ᶠ t in 𝓝[<] T, c / (T - t) ≤ g₀.volumeNormalizationScale (g t)) :
    Tendsto (g₀.volumeNormalizedTime g t₀) (𝓝[<] T) atTop := by
  refine tendsto_atTop_of_div_sub_le_deriv (f' := fun t ↦ g₀.volumeNormalizationScale (g t))
    hc ?_ hle
  filter_upwards [hT] with t ht
  exact hg.hasDerivAt_volumeNormalizedTime hs (hconv.ordConnected.uIcc_subset ht₀ ht)

/-- When normalized time tends to infinity at a finite endpoint, the inverse
clock approaches that endpoint from below. -/
theorem IsSmoothMetricFamilyOn.tendsto_volumeNormalizedTimeInv
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsSmoothMetricFamilyOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (hT : s ∈ 𝓝[<] T)
    (hτ : Tendsto (g₀.volumeNormalizedTime g t₀) (𝓝[<] T) atTop) :
    Tendsto (g₀.volumeNormalizedTimeInv g t₀ s) atTop (𝓝[<] T) := by
  intro u hu
  obtain ⟨a, ha, hau⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (inter_mem hT hu)
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hcont := hg.contDiffOn_volumeNormalizedTime (g₀ := g₀) (t₀ := t₀) hs
  have him := (convex_Ioo a T).isPreconnected.intermediate_value_Ici
    (show b ∈ Ioo a T from ⟨hab, hb⟩) (le_principal_iff.mpr (Ioo_mem_nhdsLT ha))
    (hcont.continuousOn.mono (hau.trans inter_subset_left)) hτ
  refine mem_map.mpr (mem_of_superset (Ici_mem_atTop _) (him.trans ?_))
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_preimage, hg.volumeNormalizedTimeInv_volumeNormalizedTime hs hconv ht₀ (hau ht).1]
  exact (hau ht).2

end TauCeti
