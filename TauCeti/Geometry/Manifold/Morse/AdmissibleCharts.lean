/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# Disjoint Morse charts at a critical level

Passing a critical value `c` of a Morse function `f` attaches one handle at each critical point
on the level `f⁻¹(c)`. Milnor's construction (*Morse Theory*, Theorem 3.2) works in normalized
Morse charts around these points, in which

`f = c - Σ_{i < λ} yᵢ² + Σ_{i ≥ λ} yᵢ²`,

modifies `f` inside the ellipsoid `‖u‖² + 2‖v‖² ≤ 2ε` of each chart, and attaches the cell
`{‖u‖² ≤ ε, v = 0}`; here `u` collects the `λ` negative coordinates and `v` the others. Before any
of this can be done, the charts and the width `ε` have to be chosen compatibly:

* the band `f⁻¹[c - ε, c + ε]` contains no critical points except those on the level `f⁻¹(c)`;
* the charts at the distinct critical points on that level have pairwise disjoint sources;
* the image of every chart contains the closed ball of radius `√(2ε)` about its centre, and hence
  both the ellipsoid and the closed negative-coordinate disc of radius `√ε`.

This file proves that such choices exist when the band `f⁻¹[c - δ, c + δ]` is compact, for every
`0 < δ`. Each condition persists when `ε` decreases. The charts can moreover be placed inside
prescribed neighbourhoods of their centres; the disjoint charts themselves come from
`TauCeti.exists_pairwise_disjoint_normalized_morseCharts`.

A critical point lying in the source of a normal-form chart is on the level `f⁻¹(c)`
(`PartialDiffeomorph.eq_of_mem_criticalPoints_of_mem_source`), so a band whose critical points lie
in such charts has no critical value other than `c`.

## Main results

* `TauCeti.eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset`:
  for all small positive widths, every critical point in the smaller band has value `c`
  and the coordinate balls fit uniformly over compact parameter spaces.
* `TauCeti.IsMorse.exists_admissible_morseCharts`: the compatible choice of the width `ε` and of
  disjoint normalized Morse charts at all critical points on the level `f⁻¹(c)`.
* `TauCeti.IsMorse.exists_morseCharts_of_isCompact`: such charts with the compact band
  `f⁻¹[c - ε, c + ε]` and its critical points covered by the chart sources, the hypotheses of
  Milnor's constructions.
* `PartialDiffeomorph.eq_of_mem_criticalPoints_of_mem_source`: a critical point in a normal-form
  chart lies on the critical level.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, proof of Theorem 3.2 and Remark 3.3.
-/

public section

open Function Set Filter Topology Metric
open scoped ContDiff Manifold

namespace TauCeti

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {c δ : ℝ} {ι P : Type*} [Finite ι] [TopologicalSpace P] [CompactSpace P]

-- For the uniform width statement see also sqrt-of-2,
-- Tau Ceti #42977 (statement reference), commit
-- https://github.com/TauCetiProject/TauCeti/commit/39bd6433136d5b0f9abdd15b1f8af90a91a81781.
/-- Suppose a compact band contains finitely many critical values. For all small positive
widths, the smaller band is compact and every critical point in it has value `c`. Balls
of any radius tending to zero fit in the prescribed joint neighbourhoods uniformly
over the compact parameter space and the finite set of labels. -/
theorem eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset
    (hf : Continuous f)
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ)))
    (hfin : (f '' (criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - δ) (c + δ))).Finite)
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0))
    {F : Type*} [PseudoMetricSpace F] {z : F} {U : ι → Set (P × F)}
    (hU : ∀ i p, U i ∈ 𝓝 (p, z)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ δ ∧ IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
      criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
      ∀ i, univ ×ˢ closedBall z (r ε) ⊆ U i := by
  obtain ⟨a, ha, haδ, hcrit⟩ :=
    exists_criticalPoints_inter_preimage_Icc_subset_of_finite_image hδ hfin
  have hfit : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, univ ×ˢ closedBall z (r ε) ⊆ U i :=
    eventually_all.2 fun i ↦ hr.eventually
      (isCompact_univ.eventually_prod_closedBall_subset fun p _ ↦ hU i p)
  filter_upwards [Ioc_mem_nhdsGT ha, hfit] with ε hε hballs
  have hεδ := hε.2.trans haδ
  exact ⟨hε.1, hεδ,
    hcompact.preimage_of_isClosed_subset hf isClosed_Icc
      (Icc_subset_Icc (sub_le_sub_left hεδ c) (add_le_add_right hεδ c)),
    fun x hx ↦ hcrit ⟨hx.1, Icc_subset_Icc (sub_le_sub_left hε.2 c)
      (add_le_add_right hε.2 c) hx.2⟩, hballs⟩

end

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {x : M}

/-- **Admissible Morse charts at a critical level.** Let `f` be a Morse function on a Hausdorff
manifold whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`. Then there are a width
`0 < ε ≤ δ` and normalized Morse charts `ψ p`, indexed by the critical points `p` on the level
`f⁻¹(c)`, such that

* the only critical points in the band `f⁻¹[c - ε, c + ε]` are those on the level `f⁻¹(c)`;
* the chart sources are pairwise disjoint, and each lies in a prescribed neighbourhood `U p`;
* `ψ p p = 0`, and `f = c - Σ_{i < λ} (ψ p)ᵢ² + Σ_{i ≥ λ} (ψ p)ᵢ²` on the source of `ψ p`, where
  `λ` is the Morse index of `f` at `p`;
* the target of each chart contains the closed ball of radius `√(2ε)` about `0`.

The last condition places Milnor's ellipsoid `‖u‖² + 2‖v‖² ≤ 2ε` inside every chart. All of these
conditions persist when `ε` is decreased. -/
theorem IsMorse.exists_admissible_morseCharts [T2Space M] (hf : IsMorse I f) {c δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) {U : M → Set M}
    (hU : ∀ x ∈ criticalPoints I f ∩ f ⁻¹' {c}, U x ∈ 𝓝 x) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ f ⁻¹' {c} ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ ∀ p,
          ↑p ∈ (ψ p).source ∧ (ψ p).source ⊆ U p ∧ ψ p p = 0 ∧
          closedBall 0 √(2 * ε) ⊆ (ψ p).target ∧ ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2 := by
  set S := criticalPoints I f ∩ f ⁻¹' {c}
  have hS : S.Finite := hf.finite_criticalPoints_inter_level hδ.le hcompact
  have : Finite S := hS.to_subtype
  obtain ⟨ψ, hdisj, hψ⟩ := exists_pairwise_disjoint_normalized_morseCharts hS
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ hf.contMDiff.contMDiffAt)
    (fun x hx ↦ hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx.1) hU
  have hr : Tendsto (fun ε : ℝ ↦ √(2 * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const.mul continuous_id).sqrt :
      Continuous (fun ε : ℝ ↦ √(2 * ε))).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨ε, hε, hεδ, -, hband, hballs⟩ :=
    (eventually_criticalPoints_inter_preimage_Icc_subset_and_closedBall_subset
      hf.contMDiff.continuous hδ hcompact ((hf.finite_criticalPoints_inter hcompact).image f)
      hr (P := Unit) (U := fun p ↦ Prod.snd ⁻¹' (ψ p).target) (z := 0)
      fun p _ ↦ continuous_snd.continuousAt.preimage_mem_nhds
        ((ψ p).open_target.mem_nhds ((hψ p).2.2.1 ▸ (ψ p).map_source (hψ p).1))).exists
  exact ⟨ε, hε, hεδ, hband, ψ, hdisj, fun p ↦
    ⟨(hψ p).1, (hψ p).2.1, (hψ p).2.2.1, fun v hv ↦ hballs p (a := ((), v)) ⟨mem_univ _, hv⟩,
      fun y hy ↦ p.property.2 ▸ (hψ p).2.2.2 y hy⟩⟩

/-- **Admissible Morse charts on a compact band.** Let `f` be a Morse function on a Hausdorff
manifold whose band `f⁻¹[c - δ, c + δ]` is compact, for some `0 < δ`. Then the critical points on
the level `f⁻¹(c)` are finite, and there are a width `0 < ε ≤ δ` and normalized Morse charts `ψ p`
at these points, with pairwise disjoint sources, `ψ p p = 0`, the closed ball of radius `√(2ε)` in
their targets, and in which `f = c - Σ_{i < λ} (ψ p)ᵢ² + Σ_{i ≥ λ} (ψ p)ᵢ²`, where `λ` is the Morse
index of `f` at `p`, such that the band `f⁻¹[c - ε, c + ε]` is compact and its critical points lie
in the chart sources. These are the hypotheses of Milnor's constructions for given charts. -/
theorem IsMorse.exists_morseCharts_of_isCompact [T2Space M] (hf : IsMorse I f) {c δ : ℝ}
    (hδ : 0 < δ) (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    Finite ↥(criticalPoints I f ∩ f ⁻¹' {c}) ∧ ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        (∀ p, closedBall 0 √(2 * ε) ⊆ (ψ p).target) ∧
        (∀ p, ∀ y ∈ (ψ p).source,
          f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2) ∧
        IsCompact (f ⁻¹' Icc (c - ε) (c + ε)) ∧
        criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ p, (ψ p).source := by
  obtain ⟨ε, hε, hεδ, hband, ψ, hψ, hψp⟩ :=
    hf.exists_admissible_morseCharts hδ hcompact (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  simp only [forall_and] at hψp
  obtain ⟨hmem, -, hzero, hball, hψf⟩ := hψp
  exact ⟨(hf.finite_criticalPoints_inter_level hδ.le hcompact).to_subtype, ε, hε, hεδ, ψ, hψ,
    fun p ↦ ⟨hmem p, hzero p⟩, hball, hψf,
    hcompact.preimage_of_isClosed_subset hf.contMDiff.continuous isClosed_Icc
      (Icc_subset_Icc (sub_le_sub_left hεδ c) (add_le_add_right hεδ c)),
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx.1, hband hx⟩, hmem _⟩⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- **A critical point in a normal-form chart lies on the critical level.** If
`f = c + Σ_{j < k} -yⱼ² + Σ_{j ≥ k} yⱼ²` on the source of a smooth chart `ψ`, then every critical
point of `f` in that source has value `c`. -/
theorem _root_.PartialDiffeomorph.eq_of_mem_criticalPoints_of_mem_source {c : ℝ} {n k : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
    (hx : x ∈ ψ.source) (hcrit : x ∈ criticalPoints I f) : f x = c := by
  -- Along the curve `γ t = ψ⁻¹(t • ψ x)` the function is `c + t² (f x - c)`, whose derivative
  -- `2 (f x - c)` at `t = 1` vanishes since `x` is a critical point.
  set φ := ψ.toOpenPartialHomeomorph
  set Q : ℝ := ∑ j, (if j.val < k then -1 else 1) * ψ x j ^ 2
  set γ : ℝ → M := fun t ↦ φ.symm (t • ψ x)
  have hγ1 : γ 1 = x := by simp only [γ, one_smul]; exact φ.left_inv hx
  have ht : ψ x ∈ ψ.target := φ.map_source hx
  -- Near `x`, `f` is a polynomial in the smooth coordinates of `ψ`, so it is differentiable at `x`.
  have hfd : MDifferentiableAt I 𝓘(ℝ) f x := by
    have hq : Differentiable ℝ fun v : EuclideanSpace ℝ (Fin n) ↦
        c + ∑ j, (if j.val < k then -1 else 1) * v j ^ 2 := by
      have hj (j : Fin n) : Differentiable ℝ fun v : EuclideanSpace ℝ (Fin n) ↦ v j :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable
      fun_prop
    refine ((hq (ψ x)).comp_mdifferentiableAt (((ψ.contMDiffOn_toFun.contMDiffAt
      (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)))).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy using hf y hy
  -- `f ∘ γ` has derivative `0` at `1`, since `γ 1 = x` is a critical point of `f`.
  have hd : HasFDerivAt (f ∘ γ) (0 : ℝ →L[ℝ] ℝ) 1 := by
    have hγ : MDifferentiableAt 𝓘(ℝ) I γ 1 :=
      ((ψ.contMDiffOn_invFun.contMDiffAt
        (ψ.open_target.mem_nhds (by simpa using ht))).mdifferentiableAt (by simp)).comp 1
          (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.smul_const _))
    have h0 : mfderiv I 𝓘(ℝ) f (γ 1) = 0 := by
      rw [hγ1]
      exact mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit
    have h := (hγ1 ▸ hfd).hasMFDerivAt.comp 1 hγ.hasMFDerivAt
    rwa [h0, ContinuousLinearMap.zero_comp, hasMFDerivAt_iff_hasFDerivAt] at h
  -- Explicitly, `f (γ t) = c + t² Q` near `t = 1`.
  have heq : f ∘ γ =ᶠ[𝓝 1] fun t ↦ c + t ^ 2 * Q := by
    filter_upwards [(continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (ψ.open_target.mem_nhds (by simpa using ht))] with t htt
    have hmem : γ t ∈ ψ.source := φ.map_target htt
    have hγt : ψ (γ t) = t • ψ x := φ.right_inv htt
    rw [Function.comp_apply, hf _ hmem, hγt, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hg := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const Q).const_add c
  have hval := (hg.congr_of_eventuallyEq heq).unique (by simpa using hd.hasDerivAt)
  have hQ : Q = 0 := by simpa using hval
  rw [hf x hx]
  exact add_eq_left.2 hQ

end TauCeti
