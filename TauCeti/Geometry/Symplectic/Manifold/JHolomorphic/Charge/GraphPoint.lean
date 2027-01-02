/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.LipschitzGraph
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LipschitzGraph
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.DiscFamily
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Minimal
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.CenteredDiscFamily
import TauCeti.Topology.MetricSpace.SphereAvoidance

/-!
# The support of a positive cohomology assignment is a Lipschitz graph near a dense set of points

Let `(Y, J)` be an almost complex four-manifold without boundary, and let `Z ⊆ Y` be a closed set of
locally finite two-dimensional Hausdorff measure carrying a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment`). In Taubes's reconstruction of a pseudoholomorphic curve
from the large-parameter limits of Seiberg–Witten solutions, this is all that is known about the
limit `Z` of the zero sets. This file shows that arbitrarily close to each point of `Z` there are
points of `Z` near which `Z` is the graph of a Lipschitz function of one complex variable.

Let `y ∈ Z`, and let `N` be a neighbourhood of `y`.

1. There is a family of `J`-holomorphic discs near `y` with arbitrary centres and varying
   directions, one of them centred at `y` and missing `Z` on a small circle
   (`TauCeti.exists_isCenteredDiscFamily_and_countable`). The discs of the family meet `Z` in finite
   sets, when they miss it near their boundary
   (`TauCeti.PositiveCohomologyAssignment.exists_isCenteredDiscFamily_countable_and_forall_finite`).
2. Near a disc of the family of minimal charge, centred at a point `y₁ ∈ Z ∩ N`, every disc centred
   on `Z` meets `Z` only at its centre within a fixed radius `R`, and every disc meets `Z`
   (`TauCeti.PositiveCohomologyAssignment.exists_forall_eq_zero_and_eventually_exists_mem`).
3. So `Z` is near `y₁` the graph of a Lipschitz function in affine coordinates of the chart at `y`
   (`TauCeti.IsCenteredDiscFamily.exists_lipschitzOnWith_eventually_mem_iff`).
4. The change from the chart at `y` to the chart at `y₁` keeps this property, since its derivative
   is complex linear
   (`TauCeti.SmoothAlmostComplexStructure.exists_lipschitzOnWith_eventually_mem_iff_of_chart`).

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_mem_exists_lipschitzOnWith_eventually_mem_iff`: in
  every neighbourhood of a point of `Z` there is a point `y₁ ∈ Z` near which `Z` is the graph of a
  Lipschitz function, in affine coordinates of the chart at `y₁` which are complex for `J` at `y₁`.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Filter Function MeasureTheory Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold NNReal

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {Z : Set Y} {y : Y}

namespace PositiveCohomologyAssignment

/-- **The support of a positive cohomology assignment is a Lipschitz graph near points close to
every point.** Let `(Y, J)` be an almost complex four-manifold without boundary, let the closed set
`Z ⊆ Y` carry a positive cohomology assignment, and let `y ∈ Z` be a point near which `Z` has finite
two-dimensional Hausdorff measure, in a chart. Then every neighbourhood `N` of `y` contains a point
`y₁ ∈ Z` near which `Z` is the graph `{b = F a}` of a Lipschitz function `F : ℂ → ℂ`, with
`F 0 = 0`, in affine coordinates `(a, b) ↦ x₁ + P (a, b)` of the chart at `y₁`. Here `x₁` is the
image of `y₁` in the chart, and `P` is complex linear for `J` at `y₁`. -/
theorem exists_mem_exists_lipschitzOnWith_eventually_mem_iff [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : finrank ℝ E = 4) (hZc : IsClosed Z)
    (hy : y ∈ Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤)
    {N : Set Y} (hN : N ∈ 𝓝 y) :
    ∃ y₁ ∈ Z ∩ N, ∃ (P : (ℂ × ℂ) ≃L[ℝ] E) (F : ℂ → ℂ) (t : Set ℂ) (L : ℝ≥0),
      (∀ p, J.inChart y₁ (extChartAt I y₁ y₁) (P p) = P (Complex.I • p)) ∧ t ∈ 𝓝 0 ∧
      LipschitzOnWith L F t ∧ F 0 = 0 ∧
      ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
        (extChartAt I y₁).symm (extChartAt I y₁ y₁ + P p) ∈ Z ↔ p.2 = F p.1 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  set φ := extChartAt I y
  set N' : Set E := φ.target ∩ φ.symm ⁻¹' interior N
  obtain ⟨V, O, ε, ξ, hV, hξ, hVN, hcount, hfin⟩ :=
    A.exists_isCenteredDiscFamily_countable_and_forall_finite hE.ge hZc hU hZ (N := N') (inter_mem
      (extChartAt_target_mem_nhds y) (extChartAt_preimage_mem_nhds (interior_mem_nhds.2 hN)))
  obtain ⟨R₀, hR₀, hR₀ε, hR₀Z⟩ := hcount.exists_pos_lt_forall_dist_eq_notMem 0 hV.pos
  have hVφ (q) (hq : q ∈ O) (z) (hz : z ∈ ball (0 : ℂ) ε) : V q z ∈ φ.target := (hVN q hq z hz).1
  -- A disc `q₁` of the family of minimal charge.
  obtain ⟨q₁, hq₁, hq₁Z, R, hR, -, hiso, hmeet⟩ := A.exists_forall_eq_zero_and_eventually_exists_mem
    (D := fun q z ↦ φ.symm (V q z)) hZc hV.isOpen
    (hV.continuousOn_extChartAt_symm_comp hVφ)
    (fun q hq ↦ hV.isPseudoholomorphicOn_extChartAt_symm_comp hq (hVφ q hq))
    hfin hξ (by rw [hV.apply_zero _ hξ, extChartAt_to_inv]; exact hy) hR₀ hR₀ε
    fun z hz hzZ ↦ hR₀Z z (by rwa [dist_zero_right]) ⟨mem_ball_zero_iff.2 (hz.trans_lt hR₀ε), hzZ⟩
  have h0 : V q₁ 0 = q₁.1 := hV.apply_zero q₁ hq₁
  have hq₁N : q₁.1 ∈ N' := h0 ▸ hVN q₁ hq₁ 0 (mem_ball_self hV.pos)
  have hq₁Z' : φ.symm q₁.1 ∈ Z := by rwa [← h0]
  -- Near the centre of this disc, `Z` is a Lipschitz graph in the chart at `y`.
  obtain ⟨P, F, t, L, hP, ht, hF, hF0, hFZ⟩ :=
    hV.exists_lipschitzOnWith_eventually_mem_iff hE hq₁ (J.inChart_inChart y hq₁N.1)
      (Z := φ.symm ⁻¹' Z) hq₁Z' hR hiso hmeet
  rw [← φ.right_inv hq₁N.1] at hP hFZ
  exact ⟨φ.symm q₁.1, ⟨hq₁Z', interior_subset hq₁N.2⟩,
    J.exists_lipschitzOnWith_eventually_mem_iff_of_chart (φ.map_target hq₁N.1)
      (mem_extChartAt_source _) hP ht hF hF0 hFZ⟩

end PositiveCohomologyAssignment

end TauCeti
