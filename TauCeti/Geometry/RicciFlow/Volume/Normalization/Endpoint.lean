/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RicciFlow.Volume.Normalization
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Normalization.Endpoint
import Mathlib.Analysis.Calculus.LHopital
import TauCeti.Topology.Algebra.Order.Field

/-!
# Terminal time under volume normalization

The change of time in Topping, *Lectures on the Ricci Flow*, §1.2.3, initially
produces a normalized solution only on the image of the original time interval.
If the scale eventually dominates a positive multiple of the reciprocal remaining
time, that image contains every nonnegative time.

The inverse scale has derivative determined by the mean scalar curvature of the
normalized metric. When the scale diverges and this mean has a limit, we compute
the limiting ratio of the inverse scale to the remaining time. This ratio converts
volume normalization to rescaling by the extinction time. We give the resulting
pointwise metric limit in the convention of Brendle–Schoen, *Sphere theorems in
geometry*, Theorem 4.7.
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
local notation "dim" => (Module.finrank ℝ E : ℝ)

namespace TauCeti

variable {s : Set ℝ} {t₀ T c : ℝ}

/-- Divergence of the clock along any nontrivial filter supported on the time domain
gives a volume-normalized Ricci flow for all forward times. -/
theorem IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_Ici_volumeNormalizedFamily
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsRicciFlowOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) {l : Filter ℝ} [NeBot l] (hl : s ∈ l)
    (hτ : Tendsto (g₀.volumeNormalizedTime g t₀) l atTop) :
    IsVolumeNormalizedRicciFlowOn (g₀.volumeNormalizedFamily g t₀ s) (Ici 0) := by
  have h := hg.isSmoothMetricFamilyOn
  refine (hg.isVolumeNormalizedRicciFlowOn_volumeNormalizedFamily hs hconv ht₀ g₀).mono ?_
  simpa only [volumeNormalizedTime_self] using
    hconv.isPreconnected.intermediate_value_Ici ht₀ (le_principal_iff.mpr hl)
      (h.contDiffOn_volumeNormalizedTime hs).continuousOn hτ

/-- A Ricci flow whose scale has at least reciprocal growth near a finite endpoint
gives a volume-normalized Ricci flow for all forward times. -/
theorem IsRicciFlowOn.isVolumeNormalizedRicciFlowOn_Ici_volumeNormalizedFamily_of_div_sub_le
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsRicciFlowOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (hT : s ∈ 𝓝[<] T) (hc : 0 < c)
    (hle : ∀ᶠ t in 𝓝[<] T, c / (T - t) ≤ g₀.volumeNormalizationScale (g t)) :
    IsVolumeNormalizedRicciFlowOn (g₀.volumeNormalizedFamily g t₀ s) (Ici 0) :=
  hg.isVolumeNormalizedRicciFlowOn_Ici_volumeNormalizedFamily hs hconv ht₀ hT
    (hg.isSmoothMetricFamilyOn.tendsto_volumeNormalizedTime_atTop hs hconv ht₀ hT hc hle)

/-- At a finite endpoint where the scale diverges, a limiting normalized mean
scalar curvature determines the leading coefficient of the inverse scale. -/
theorem IsRicciFlowOn.tendsto_inv_volumeNormalizationScale_div_sub
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsRicciFlowOn g s) (hT : s ∈ 𝓝[<] T)
    (ha : Tendsto (fun t ↦ g₀.volumeNormalizationScale (g t)) (𝓝[<] T) atTop)
    {r : ℝ} (hr : Tendsto (fun t ↦ (g₀.volumeNormalizedMetric (g t)).averageScalarCurvature)
      (𝓝[<] T) (𝓝 r)) :
    Tendsto (fun t ↦ (g₀.volumeNormalizationScale (g t))⁻¹ / (T - t))
      (𝓝[<] T) (𝓝 (2 / dim * r)) := by
  obtain ⟨a, haT, has⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hT
  refine HasDerivAt.lhopital_zero_left_on_Ioo haT
    (fun t ht ↦ hg.hasDerivAt_inv_volumeNormalizationScale g₀
      (interior_maximal has isOpen_Ioo ht))
    (fun t _ ↦ (hasDerivAt_id' t).const_sub T) (by simp) ha.inv_tendsto_atTop ?_ ?_
  · simp only [Tendsto, Filter.map_subLeft_nhdsLT, sub_self]
    exact nhdsWithin_le_nhds
  · simpa only [div_neg, div_one, neg_mul, neg_neg] using hr.const_mul (2 / dim)

omit [Nonempty M] in
/-- In dimension `n > 1`, assume the clock and scale both diverge at `T`.
If the normalized mean tends to `n(n-1)κ` and a normalized metric coefficient
converges to `L`, then rescaling the original metric by `1 / (2(n-1)(T-t))`
gives limiting coefficient `κL`. Both input limits are in normalized time. -/
theorem IsRicciFlowOn.tendsto_inner_div_remainingTime
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsRicciFlowOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (hT : s ∈ 𝓝[<] T)
    (hτ : Tendsto (g₀.volumeNormalizedTime g t₀) (𝓝[<] T) atTop)
    (ha : Tendsto (fun t ↦ g₀.volumeNormalizationScale (g t)) (𝓝[<] T) atTop)
    (hn : 1 < Module.finrank ℝ E) {κ L : ℝ}
    (hr : Tendsto (fun τ ↦ (g₀.volumeNormalizedFamily g t₀ s τ).averageScalarCurvature)
      atTop (𝓝 (dim * (dim - 1) * κ)))
    {x : M} {u v : TangentSpace I x}
    (hL : Tendsto (fun τ ↦ (g₀.volumeNormalizedFamily g t₀ s τ).inner x u v)
      atTop (𝓝 L)) :
    Tendsto (fun t ↦ (g t).inner x u v / (2 * (dim - 1) * (T - t)))
      (𝓝[<] T) (𝓝 (κ * L)) := by
  let : Nonempty M := ⟨x⟩
  have h := hg.isSmoothMetricFamilyOn
  have heq : ∀ᶠ t in 𝓝[<] T,
      g₀.volumeNormalizedFamily g t₀ s (g₀.volumeNormalizedTime g t₀ t) =
        g₀.volumeNormalizedMetric (g t) := by
    filter_upwards [hT] with t ht
    exact h.volumeNormalizedFamily_volumeNormalizedTime hs hconv ht₀ ht
  have hmean := (hr.comp hτ).congr' (heq.mono fun _ he ↦ congrArg averageScalarCurvature he)
  have hb := hg.tendsto_inv_volumeNormalizationScale_div_sub hT ha hmean
  have hd : 1 < dim := by exact_mod_cast hn
  have : 0 < dim := zero_lt_one.trans hd
  have : 0 < dim - 1 := sub_pos.mpr hd
  have hcoef : 2 / dim * (dim * (dim - 1) * κ) / (2 * (dim - 1)) = κ := by
    field_simp
  have hlim := (hb.div_const (2 * (dim - 1))).mul (hL.comp hτ)
  rw [hcoef] at hlim
  refine hlim.congr' ?_
  filter_upwards [heq, self_mem_nhdsWithin] with t he ht
  simp only [Function.comp_apply, he, volumeNormalizedMetric_inner]
  have hpos := g₀.volumeNormalizationScale_pos (g t)
  have ht' : 0 < T - t := sub_pos.mpr ht
  field_simp

omit [Nonempty M] in
/-- In dimension `n > 1`, assume the scale eventually dominates `c / (T - t)` for `c > 0`.
If the normalized mean tends to `n(n-1)κ` and a normalized metric coefficient
converges to `L`, then rescaling the original metric by `1 / (2(n-1)(T-t))`
gives limiting coefficient `κL`. Both input limits are in normalized time. -/
theorem IsRicciFlowOn.tendsto_inner_div_remainingTime_of_div_sub_le
    {g₀ : Metric} {g : ℝ → Metric}
    (hg : IsRicciFlowOn g s) (hs : IsOpen s) (hconv : Convex ℝ s)
    (ht₀ : t₀ ∈ s) (hT : s ∈ 𝓝[<] T) (hc : 0 < c)
    (hle : ∀ᶠ t in 𝓝[<] T, c / (T - t) ≤ g₀.volumeNormalizationScale (g t))
    (hn : 1 < Module.finrank ℝ E) {κ L : ℝ}
    (hr : Tendsto (fun τ ↦ (g₀.volumeNormalizedFamily g t₀ s τ).averageScalarCurvature)
      atTop (𝓝 (dim * (dim - 1) * κ)))
    {x : M} {u v : TangentSpace I x}
    (hL : Tendsto (fun τ ↦ (g₀.volumeNormalizedFamily g t₀ s τ).inner x u v)
      atTop (𝓝 L)) :
    Tendsto (fun t ↦ (g t).inner x u v / (2 * (dim - 1) * (T - t)))
      (𝓝[<] T) (𝓝 (κ * L)) := by
  let : Nonempty M := ⟨x⟩
  have hτ := hg.isSmoothMetricFamilyOn.tendsto_volumeNormalizedTime_atTop hs hconv ht₀ hT hc hle
  have ha : Tendsto (fun t ↦ g₀.volumeNormalizationScale (g t)) (𝓝[<] T) atTop := by
    refine tendsto_atTop_mono' _ hle ?_
    simpa only [pow_one, div_eq_mul_inv] using
      ((tendsto_inv_pow_sub_nhdsLT_iff (a := T)).mpr one_ne_zero).const_mul_atTop hc
  exact hg.tendsto_inner_div_remainingTime hs hconv ht₀ hT hτ ha hn hr hL

end TauCeti
