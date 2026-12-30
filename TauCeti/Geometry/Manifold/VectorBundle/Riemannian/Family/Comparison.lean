/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module


public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Family.Basic
import TauCeti.Topology.VectorBundle.Bilinear
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Uniform comparison of metric families

For a continuous family of Riemannian metrics on a real vector bundle over a compact subset,
the squared norms near a fixed time are within a factor `c ^ 2` of the squared norms at
that time. Applied to the tangent bundle, the bounds control distances and volume densities.
-/

open Bundle Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {P : Type*} [TopologicalSpace P] {t₀ : P}

/-- On the compact subset where a family of metrics is jointly continuous, the squared norms
are uniformly within a factor `c ^ 2` of their values at nearby reference time `t₀`. -/
public theorem _root_.IsCompact.eventually_inner_comparison_nhdsWithin [FiniteDimensional ℝ F]
    {K : Set M} (hK : IsCompact K)
    {g : P → ContinuousRiemannianMetric F V} {s : Set P} (ht₀ : t₀ ∈ s)
    (hg : ContinuousOn (fun q : P × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun x : M ↦ V x →L[ℝ] V x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2)) (s ×ˢ K))
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[s] t₀, ∀ x ∈ K, ∀ v : V x,
      (g t).inner x v v ≤ c ^ 2 * (g t₀).inner x v v ∧
      (g t₀).inner x v v ≤ c ^ 2 * (g t).inner x v v := by
  let e : s := ⟨t₀, ht₀⟩
  have hbase : Continuous (fun q : s × K ↦ (q.2 : M)) :=
    continuous_subtypeVal.comp continuous_snd
  have hval : Continuous (fun q : s × K ↦ ((q.1 : P), (q.2 : M))) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk hbase
  have h := hg.comp_continuous hval (fun q ↦ ⟨q.1.property, q.2.property⟩)
  have h₀ := (g t₀).continuous.comp hbase
  have hs : Continuous (fun _ : s × K ↦ c ^ 2) := continuous_const
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hevent (b : s → ∀ x : K, V x →L[ℝ] V x →L[ℝ] ℝ)
      (hb : Continuous fun q : s × K ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : M ↦ V x →L[ℝ] V x →L[ℝ] ℝ) (q.2 : M) (b q.1 q.2))
      (hpos : ∀ (x : K) (v : V x), v ≠ 0 → 0 < b e x v v) :
      ∀ᶠ t in 𝓝 e, ∀ (x : K) (v : V x), v ≠ 0 → 0 < b t x v v := by
    simpa only [mem_univ, forall_const] using
      (isCompact_univ : IsCompact (univ : Set K)).eventually_forall_of_forall_eventually
        (P := fun t x ↦ ∀ (v : V x), v ≠ 0 → 0 < b t x v v) (x₀ := e)
        (fun x _ ↦ (TauCeti.isOpen_setOf_forall_bilinear_bundle_apply_self_pos.preimage
          hb).mem_nhds (x := (e, x)) (hpos x))
  -- Both differences agree at the reference time.
  have hpos (x : K) (v : V x) (hv : v ≠ 0) :
      0 < (c ^ 2 • (g t₀).inner x - (g t₀).inner x) v v := by
    simp only [sub_apply, smul_apply, smul_eq_mul]
    exact sub_pos.mpr (lt_mul_of_one_lt_left ((g t₀).pos x v hv) (one_lt_pow₀ hc two_ne_zero))
  have hupper := hevent (fun t x ↦ c ^ 2 • (g t₀).inner x - (g t).inner x)
    ((hs.smul_totalSpace h₀).sub_totalSpace ℝ h) hpos
  have hlower := hevent (fun t x ↦ c ^ 2 • (g t).inner x - (g t₀).inner x)
    ((hs.smul_totalSpace h).sub_totalSpace ℝ h₀) hpos
  apply (eventually_nhds_subtype_iff s e _).mp
  filter_upwards [hupper, hlower] with t hu hl
  intro x hx v
  by_cases hv : v = 0
  · simp only [hv, map_zero, mul_zero, le_rfl, and_self]
  specialize hu ⟨x, hx⟩ v hv
  specialize hl ⟨x, hx⟩ v hv
  simp only [sub_apply, smul_apply, smul_eq_mul] at hu hl
  exact ⟨(sub_pos.mp hu).le, (sub_pos.mp hl).le⟩

/-- The uniform comparison for smooth metric slices with jointly continuous coefficients
on the product of the time set and compact subset. -/
public theorem _root_.IsCompact.eventually_inner_comparison_nhdsWithin_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    [FiniteDimensional ℝ F] {g : ℝ → ContMDiffRiemannianMetric I ∞ F V} {t₀ : ℝ}
    {K : Set M} (hK : IsCompact K) {s : Set ℝ} (ht₀ : t₀ ∈ s)
    (hg : ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun x : M ↦ V x →L[ℝ] V x →L[ℝ] ℝ) q.2 ((g q.1).inner q.2)) (s ×ˢ K))
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ t in 𝓝[s] t₀, ∀ x ∈ K, ∀ v : V x,
      (g t).inner x v v ≤ c ^ 2 * (g t₀).inner x v v ∧
      (g t₀).inner x v v ≤ c ^ 2 * (g t).inner x v v :=
  hK.eventually_inner_comparison_nhdsWithin (g := fun t ↦ (g t).toContinuousRiemannianMetric)
    ht₀ hg hc

end TauCeti.Manifold
