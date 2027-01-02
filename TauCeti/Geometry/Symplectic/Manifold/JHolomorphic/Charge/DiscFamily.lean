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
`z ↦ φ⁻¹ (V q z)` in `Y`. On a manifold without boundary of real dimension at least four, for a
closed set `Z` of finite two-dimensional Hausdorff measure near `y` carrying a positive cohomology
assignment, this file shrinks such families so that the following holds for every member `V q` and
every radius `R` below the radius of the family: if `σ` is a continuous map on the unit disc
representing `z ↦ φ⁻¹ (V q (R z))`, then the set of points of the unit disc which `σ` maps into `Z`
is finite whenever it is compact.

## Main result

* `TauCeti.PositiveCohomologyAssignment.exists_subset_isCenteredDiscFamily_forall_finite`: on a
  manifold without boundary of real dimension at least four, a centered disc family can be shrunk
  about one of its discs so that, for the continuous representatives on the unit disc of its
  rescaled smaller concentric discs, the preimage of `Z` in the unit disc is finite whenever it is
  compact.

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

/-- **The discs of a centered disc family meet the support in finite sets.** Let `Y` be a manifold
without boundary of real dimension at least four, and let `Z` be a closed set of finite
two-dimensional Hausdorff measure near `y`, in the chart at `y`, which carries a positive cohomology
assignment. A centered disc family in the chart at `y` can be shrunk about any of its discs through
`y` so that its discs take values in a given neighbourhood `N`, and so that the following holds for
each member `V q` and each radius `0 < R < ε'`: if `σ` is a continuous map on the unit disc with
`σ z = φ⁻¹ (V q (R z))`, where `φ` is the chart at `y`, then the set of points of the unit disc
which `σ` maps into `Z` is finite whenever it is compact. -/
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

end PositiveCohomologyAssignment

end TauCeti
