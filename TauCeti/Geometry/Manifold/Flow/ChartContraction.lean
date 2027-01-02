/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic

/-!
# Contracting a chart ball by a compactly supported flow

Let `M` be a Hausdorff smooth manifold without boundary, modelled on a finite-dimensional space,
and let `c` be a point of a closed ball `B` in the target of a chart. The radial field `v ↦ c - v`,
cut off outside a slightly larger ball, is transported by the chart to a compactly supported vector
field on `M`. Its flow is a smooth flow of `M` by diffeomorphisms which contracts `B` to `c` by
homotheties: in the chart it is `v ↦ c + e^{-r} (v - c)` on `B`, for `r ≥ 0`
(`TauCeti.exists_flow_extChartAt_symm_eq`).

In particular every point `q` of `M` has a neighbourhood `W` which some global smooth flow contracts
into any given neighbourhood of any given point of `W`
(`TauCeti.exists_isOpen_forall_exists_flow_mapsTo`). Read backwards, arbitrarily small
neighbourhoods of a point of `W` are expanded by a diffeomorphism isotopic to the identity to sets
containing `W`.

## Main results

* `TauCeti.exists_flow_extChartAt_symm_eq`: the flow contracting a chart ball to one of its points.
* `TauCeti.exists_isOpen_forall_exists_flow_mapsTo`: every point has a neighbourhood `W` all of
  whose points are Lyapunov stable and attract `W` uniformly, for suitable smooth flows of `M`.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- **Contracting a chart ball to one of its points.** Let `closedBall (φ q) R` lie in the target of
the extended chart `φ` at `q`, let `ρ < R`, and let `c ∈ closedBall (φ q) ρ`. There is a smooth flow
on `M`, fixing all points outside a compact set, which for `r ≥ 0` is the homothety
`v ↦ c + e^{-r} (v - c)` on `closedBall (φ q) ρ` in the chart. -/
theorem exists_flow_extChartAt_symm_eq {q : M} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hR : closedBall (extChartAt I q q) R ⊆ (extChartAt I q).target) {c : E}
    (hc : c ∈ closedBall (extChartAt I q q) ρ) :
    ∃ ψ : Flow ℝ M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M ↦ ψ z.1 z.2) ∧
      (∃ K, IsCompact K ∧ ∀ r, ∀ m ∉ K, ψ r m = m) ∧
      ∀ v ∈ closedBall (extChartAt I q q) ρ, ∀ r, 0 ≤ r →
        ψ r ((extChartAt I q).symm v) = (extChartAt I q).symm (c + Real.exp (-r) • (v - c)) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  -- The radial field towards `c`, cut off outside the ball of radius `R`.
  let χ : ContDiffBump (extChartAt I q q) := ⟨ρ, R, hρ, hρR⟩
  let w : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ (χ p • (c - p) : E)
  have hwK : ∀ p ∉ closedBall (extChartAt I q q) R, w p = 0 := fun p hp ↦ by
    have : χ p = 0 := χ.zero_of_le_dist (not_le.1 hp).le
    simp only [w, this, zero_smul]
    rfl
  have hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun p ↦ (⟨p, w p⟩ : TangentBundle 𝓘(ℝ, E) E)) :=
    contMDiff_vectorSpace_iff_contDiff.2 (χ.contDiff.smul (contDiff_const.sub contDiff_id))
  have hV : ContMDiff I I.tangent ∞
      (fun z ↦ (⟨z, chartField q w z⟩ : TangentBundle I M)) :=
    contMDiff_chartField (n := ∞) (by simp) hw (isCompact_closedBall _ _) hR hwK
  set K := (extChartAt I q).symm '' closedBall (extChartAt I q q) R
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_extChartAt_symm q).mono hR)
  have hVK : ∀ z ∉ K, chartField (I := I) q w z = 0 := fun z hz ↦ chartField_eq_zero hwK hz
  have hV₁ := hV.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hcomplete := isCompleteVectorField_of_isCompact_of_eq_zero_off hV₁ hK hVK
  refine ⟨globalFlow _ hV₁ hcomplete, contMDiff_globalFlow_uncurry hcomplete (n := ⊤) (by simp) hV,
    ⟨K, hK, fun r m hm ↦ (forall_globalFlow_eq_self_iff hV₁ hcomplete m).2 (hVK m hm) r⟩,
    fun v hv r hr ↦ ?_⟩
  -- The homothety stays in the small ball, where it solves the equation of the radial field.
  have hmem : ∀ t ∈ Ici (0 : ℝ),
      c + Real.exp (-t) • (v - c) ∈ closedBall (extChartAt I q q) ρ := fun t ht ↦
    (convex_closedBall _ _).add_smul_sub_mem hc hv
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ht)⟩
  have hcurve : IsMIntegralCurveOn (fun t : ℝ ↦ c + Real.exp (-t) • (v - c)) w (Ici 0) := by
    intro t ht
    have h1 : χ (c + Real.exp (-t) • (v - c)) = 1 := χ.one_of_mem_closedBall (hmem t ht)
    have hd : HasDerivAt (fun t : ℝ ↦ c + Real.exp (-t) • (v - c))
        (χ (c + Real.exp (-t) • (v - c)) • (c - (c + Real.exp (-t) • (v - c)))) t := by
      rw [h1]
      convert (((hasDerivAt_neg t).exp.smul_const (v - c)).const_add c) using 1
      module
    exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hd.hasDerivWithinAt.hasFDerivWithinAt
  have h := eqOn_globalFlow_of_isMIntegralCurveOn hV₁ hcomplete
    (isMIntegralCurveOn_chartField (fun t ht ↦ hR (closedBall_subset_closedBall hρR.le (hmem t ht)))
      hcurve) isPreconnected_Ici self_mem_Ici hr
  simpa using h.symm

/-- **Every point has a neighbourhood contracted by smooth flows to each of its points.** Every
`q : M` has an open neighbourhood `W` such that every `c ∈ W` is a stable and uniformly attracting
point for some smooth flow of `M`: for every neighbourhood `V` of `c`, the points of some
neighbourhood of `c` stay in `V` at all times `r ≥ 0`, and all points of `W` are in `V` at all large
times. -/
theorem exists_isOpen_forall_exists_flow_mapsTo (q : M) :
    ∃ W : Set M, IsOpen W ∧ q ∈ W ∧ ∀ c ∈ W, ∃ ψ : Flow ℝ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M ↦ ψ z.1 z.2) ∧
      ∀ V ∈ 𝓝 c, (∃ V' ∈ 𝓝 c, ∀ r, 0 ≤ r → MapsTo (ψ r) V' V) ∧
        ∀ᶠ r in atTop, MapsTo (ψ r) W V := by
  set φ := extChartAt I q
  obtain ⟨R, hR, hRφ⟩ := nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := I) q)
  have hρ : 0 < R / 2 := half_pos hR
  have hB : IsOpen (φ.source ∩ φ ⁻¹' ball (φ q) (R / 2)) :=
    (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) isOpen_ball
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ q) (R / 2), hB,
    ⟨mem_extChartAt_source q, mem_ball_self hρ⟩, fun c hc ↦ ?_⟩
  obtain ⟨ψ, hψ, -, hψφ⟩ := exists_flow_extChartAt_symm_eq (I := I) hρ (half_lt_self hR) hRφ
    (ball_subset_closedBall hc.2)
  -- On the chart ball the flow is the homothety with centre `φ c`.
  have hψ' {m : M} (hm : m ∈ φ.source ∩ φ ⁻¹' ball (φ q) (R / 2)) {r : ℝ} (hr : 0 ≤ r) :
      ψ r m = φ.symm (φ c + Real.exp (-r) • (φ m - φ c)) := by
    rw [← hψφ _ (ball_subset_closedBall hm.2) r hr, φ.left_inv hm.1]
  refine ⟨ψ, hψ, fun V hV ↦ ?_⟩
  have hφc : φ.symm ⁻¹' V ∈ 𝓝 (φ c) :=
    (continuousAt_extChartAt_symm'' (φ.map_source hc.1)).preimage_mem_nhds
      (by rwa [φ.left_inv hc.1])
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hφc
  have hsmall {r : ℝ} {m : M} (h : Real.exp (-r) * ‖φ m - φ c‖ < ε) :
      φ.symm (φ c + Real.exp (-r) • (φ m - φ c)) ∈ V :=
    hεV (by simpa [mem_ball_iff_norm, norm_smul] using h)
  constructor
  · refine ⟨_ ∩ φ ⁻¹' ball (φ c) ε, inter_mem (hB.mem_nhds hc)
      ((continuousAt_extChartAt' hc.1).preimage_mem_nhds (ball_mem_nhds _ hε)), fun r hr m hm ↦ ?_⟩
    rw [hψ' hm.1 hr]
    refine hsmall ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt
      (mem_ball_iff_norm.1 hm.2))
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
  · have hlim : Tendsto (fun r : ℝ ↦ Real.exp (-r) * R) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const R
    filter_upwards [eventually_ge_atTop 0, hlim.eventually_lt_const hε] with r hr hrε m hm
    rw [hψ' hm hr]
    refine hsmall ((mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_lt hrε)
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (φ m) (φ c) (φ q), mem_ball.1 hm.2, mem_ball.1 hc.2]

end TauCeti
