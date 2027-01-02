/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.CenteredFamily
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Finite

/-!
# Centered disc families meeting the support of a positive cohomology assignment

A centered disc family (`TauCeti.IsCenteredDiscFamily`) for an almost complex structure `J` on a
manifold `Y`, read in the extended chart `φ` at a point `y`, gives a family of discs
`z ↦ φ⁻¹ (V q z)` in `Y`. In real dimension at least four, for a closed set `Z` of finite
two-dimensional Hausdorff measure near `y` carrying a positive cohomology assignment, this file
shrinks such families so that their members meet `Z` in finite sets.

## Main results

* `TauCeti.PositiveCohomologyAssignment.exists_subset_isCenteredDiscFamily_forall_finite`: in real
  dimension at least four, a centered disc family can be shrunk about one of its discs so that its
  discs meet `Z` in finite sets, when they meet it in compact sets.
* `TauCeti.PositiveCohomologyAssignment.exists_isCenteredDiscFamily_countable_and_forall_finite`:
  in real dimension at least four, near every point there is such a family, one of whose discs
  through the point meets `Z` in a countable set.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex.UnitDisc
open Filter Function MeasureTheory Metric Module Set Topology
open scoped Complex.UnitDisc ContDiff Manifold

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {y : Y}
  {V : E × E → ℂ → E} {O : Set (E × E)} {ε : ℝ}

namespace PositiveCohomologyAssignment

variable {Z : Set Y}

/-- **The discs of a centered disc family meet the support in finite sets.** Let `Y` have real
dimension at least four, and let `Z` be a closed set of finite two-dimensional Hausdorff measure
near `y`, in the chart at `y`, which carries a positive cohomology assignment. A centered disc
family in the chart at `y` can be shrunk about any of its discs through `y` so that its discs take
values in a given neighbourhood `N`, and meet `Z`, on smaller concentric discs, in finite sets
whenever they meet it in compact sets. -/
theorem exists_subset_isCenteredDiscFamily_forall_finite [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {U : Set Y}
    (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {N : Set E}
    (hN : N ∈ 𝓝 (extChartAt I y y)) (hV : IsCenteredDiscFamily (J.inChart y) V O ε) {ξ : E}
    (hξ : (extChartAt I y y, ξ) ∈ O) :
    ∃ O' ⊆ O, ∃ ε' ≤ ε, IsCenteredDiscFamily (J.inChart y) V O' ε' ∧ (extChartAt I y y, ξ) ∈ O' ∧
      (∀ q ∈ O', ∀ z ∈ ball (0 : ℂ) ε', V q z ∈ N) ∧
      ∀ q ∈ O', ∀ R, 0 < R → R < ε' → ∀ σ : C(𝔻, Y),
        (∀ z : 𝔻, σ z = (extChartAt I y).symm (V q (R * z))) → IsCompact (σ ⁻¹' Z) →
          (σ ⁻¹' Z).Finite := by
  obtain ⟨r, hr, κ, hκ, H⟩ := A.exists_pos_forall_finite_preimage_comp_mul hE hZc hU hZ
  set L := fderiv ℝ (V (extChartAt I y y, ξ)) 0
  have hL : L ≠ 0 := hV.fderiv_ne_zero _ hξ
  have hLJ : L 1 + J.inChart y (extChartAt I y y) (L Complex.I) = 0 := by
    have h := hV.cauchyRiemann _ hξ 0 (mem_ball_self hV.pos)
    rwa [hV.apply_zero _ hξ] at h
  obtain ⟨O', hO', ε', hε', hε'r, hξ', hV', hsub⟩ := hV.exists_forall_mem_and_norm_fderiv_sub_lt
    hξ (inter_mem hN (ball_mem_nhds _ hr)) (κ := min 1 (κ * ‖L‖)) (δ := r / (‖L‖ + 1))
    (by positivity) (by positivity)
  refine ⟨O', hO', ε', hε', hV', hξ', fun q hq z hz ↦ (hsub q hq z hz).1.1,
    fun q hq R hR hRε σ hσ hK ↦ ?_⟩
  exact H (V q) L hL hLJ ε' ((le_div_iff₀ (by positivity)).1 hε'r) (hV'.contDiffOn_apply hq)
    (hV'.cauchyRiemann q hq) (fun z hz ↦ ⟨(hsub q hq z hz).1.2, (hsub q hq z hz).2⟩) R hR hRε σ hσ
    hK

/-- Let `Y` have real dimension at least four, and let `Z` be a closed set of finite
two-dimensional Hausdorff measure near `y`, in the chart at `y`, which carries a positive
cohomology assignment. In the chart at `y`, there is a family of small `J`-holomorphic discs with
varying centres and directions, with values in a given neighbourhood `N`, which meet `Z` in finite
sets when they meet it in compact sets, and one of which passes through `y` and meets `Z` in a
countable set. -/
theorem exists_isCenteredDiscFamily_countable_and_forall_finite [MeasurableSpace E] [BorelSpace E]
    (A : PositiveCohomologyAssignment J Z) (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {U : Set Y}
    (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) {N : Set E}
    (hN : N ∈ 𝓝 (extChartAt I y y)) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E),
      IsCenteredDiscFamily (J.inChart y) V O ε ∧ (extChartAt I y y, ξ) ∈ O ∧
      (∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ N) ∧
      {z ∈ ball (0 : ℂ) ε | (extChartAt I y).symm (V (extChartAt I y y, ξ) z) ∈ Z}.Countable ∧
      ∀ q ∈ O, ∀ R, 0 < R → R < ε → ∀ σ : C(𝔻, Y),
        (∀ z : 𝔻, σ z = (extChartAt I y).symm (V q (R * z))) → IsCompact (σ ⁻¹' Z) →
          (σ ⁻¹' Z).Finite := by
  set φ := extChartAt I y
  have hφt : φ.target ∈ 𝓝 (φ y) := extChartAt_target_mem_nhds y
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hφt (extChartAt_preimage_mem_nhds hU))
  have hZ' : μH[2] (φ.symm ⁻¹' Z ∩ ball (φ y) r) ≠ ⊤ :=
    ne_top_of_le_ne_top hZ (measure_mono fun x hx ↦ ⟨φ.symm x, ⟨hx.1, (hball hx.2).2⟩,
      φ.right_inv (hball hx.2).1⟩)
  obtain ⟨V, O, ε, ξ, hV, hξ, hcount⟩ := exists_isCenteredDiscFamily_and_countable hE
    ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
    (by filter_upwards [hφt] with x hx using J.inChart_inChart y hx) hr hZ'
  obtain ⟨O', -, ε', hε', hV', hξ', hVN, hfin⟩ :=
    A.exists_subset_isCenteredDiscFamily_forall_finite hE hZc hU hZ hN hV hξ
  exact ⟨V, O', ε', ξ, hV', hξ', hVN, hcount.mono fun z hz ↦
    And.intro (ball_subset_ball hε' hz.1) hz.2, hfin⟩

end PositiveCohomologyAssignment

end TauCeti
