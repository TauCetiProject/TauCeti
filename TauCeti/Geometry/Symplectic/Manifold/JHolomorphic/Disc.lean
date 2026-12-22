/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Pencil
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Pseudoholomorphic discs through the points of a set of finite area

Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional
real normed space `E` of dimension at least `4`, such as an almost complex four-manifold, and let
`Z ⊆ Y` have finite two-dimensional Hausdorff measure near a point `y`, read in the extended
chart at `y`. Then some nonconstant `J`-holomorphic disc `u` through `y` meets `Z` only inside a
compact subdisc of its domain, and stays in any prescribed neighbourhood of `y`
(`TauCeti.exists_isPseudoholomorphicOn_and_norm_le_of_mem`). In the chart, the structure `J`
reads as a smooth field of complex structures on `E`, and
`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank`
gives such a disc in coordinates; a coordinate solution of the Cauchy–Riemann equation is
pseudoholomorphic on `Y` (`TauCeti.isPseudoholomorphicAt_extChartAt_symm_comp`).

When `Z` is closed, the disc restricted to `𝔻` is a continuous disc `σ : 𝔻 → Y` with compact
preimage `σ⁻¹(Z)`, nonconstant, pseudoholomorphic, meeting `Z` at `σ 0 = y` and with image in
the prescribed neighbourhood (`TauCeti.exists_isCompact_preimage_and_isPseudoholomorphicOn`):
exactly the kind of disc on which a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment`) to `Z` must be positive. So a positive cohomology
assignment to a closed set `Z` of locally finite area has a disc of positive charge through every
point of `Z`, inside any neighbourhood of it
(`TauCeti.PositiveCohomologyAssignment.exists_charge_pos_of_mem`), and all its charges vanish
exactly when `Z` is empty (`TauCeti.PositiveCohomologyAssignment.forall_charge_eq_zero_iff`). In
Taubes's analysis of the large-parameter limits of the Seiberg–Witten equations, this is how a
limit whose charges all vanish, as for a label of zero symplectic area, is shown to have empty
support.

## Main results

* `TauCeti.exists_isPseudoholomorphicOn_and_norm_le_of_mem`: a nonconstant `J`-holomorphic disc
  through `y` whose preimage of `Z` lies in a closed disc of radius less than `1`.
* `TauCeti.exists_isCompact_preimage_and_isPseudoholomorphicOn`: for closed `Z`, a
  nonconstant pseudoholomorphic disc `σ : 𝔻 → Y` through `y`, with image in a prescribed
  neighbourhood of `y` and compact preimage of `Z`.
* `TauCeti.PositiveCohomologyAssignment.exists_charge_pos_of_mem`: a disc of positive charge
  through every point of the support.
* `TauCeti.PositiveCohomologyAssignment.forall_charge_eq_zero_iff`: the charges of a positive
  cohomology assignment to a closed set of locally finite area all vanish exactly when the set is
  empty.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

noncomputable section

open Complex Filter Metric Set MeasureTheory Module
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

/-- **A pseudoholomorphic disc through a point meeting a set of finite area in a compact set.**
Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional
space `E` of dimension at least `4`, let `U` be a neighbourhood of `y` and let the image of
`Z ∩ U` in the extended chart at `y` have finite two-dimensional Hausdorff measure. Then there is
a map `u : ℂ → Y` with `u 0 = y`, pseudoholomorphic on the unit disc for multiplication by `i`,
not constant on it and mapping it into `U`, together with `ρ < 1` such that every `z` in the unit
disc with `u z ∈ Z` has `‖z‖ ≤ ρ`. -/
theorem exists_isPseudoholomorphicOn_and_norm_le_of_mem (hE : 4 ≤ finrank ℝ E)
    (J : SmoothAlmostComplexStructure I Y) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ u : ℂ → Y, u 0 = y ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      (∃ z ∈ ball (0 : ℂ) 1, u z ≠ y) ∧ MapsTo u (ball 0 1) U ∧
      ∃ ρ < 1, ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Z → ‖z‖ ≤ ρ := by
  set φ := extChartAt I y
  -- A ball about `φ y` in the chart target whose points come from `U`, and a disc in it.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := I) y) (extChartAt_preimage_mem_nhds hU))
  obtain ⟨R, hR, v, hvC, hv0, hv1, hCR, hmaps, ρ, hρ, hT⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank hE
      ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
      (by filter_upwards [extChartAt_target_mem_nhds (I := I) y] with z hz w
          using J.inChart_inChart y hz w) hr
      (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have hv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : v z ∈ φ.target ∧ φ.symm (v z) ∈ U :=
    hball (hmaps (h1R hz))
  refine ⟨φ.symm ∘ v, by simp [hv0, φ], isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_, ?_,
    fun z hz ↦ (hv hz).2, ρ, hρ, fun z hz hzZ ↦ hT z hz
      ⟨φ.symm (v z), ⟨hzZ, (hv hz).2⟩, φ.right_inv (hv hz).1⟩⟩
  · exact (isPseudoholomorphicAt_extChartAt_symm_comp J y
      ((hvC.differentiableOn one_ne_zero z (h1R hz)).differentiableAt
        (isOpen_ball.mem_nhds (h1R hz))) (hv hz).1
      (hCR z (h1R hz))).isPseudoholomorphicWithinAt
  · -- A disc constant on the unit disc would have first jet `0`.
    by_contra! h
    refine hv1 ?_
    have hconst : v =ᶠ[𝓝 0] fun _ ↦ φ y := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
      rw [← φ.right_inv (hv hz).1, ← h z hz, Function.comp_apply]
    rw [hconst.fderiv_eq]
    simp

/-- **A pseudoholomorphic disc through a point of a closed set of finite area.** Let `(Y, J)` be
an almost complex manifold without boundary, modelled on a finite-dimensional space of dimension
at least `4`, and let `Z ⊆ Y` be closed, with image of `Z ∩ U` in the extended chart at `y ∈ Y`
of finite two-dimensional Hausdorff measure for some neighbourhood `U` of `y`. Then some
continuous disc `σ : 𝔻 → Y` with `σ 0 = y` has compact preimage `σ⁻¹(Z)`, is not constant, and
is the restriction of a map `u : ℂ → Y` pseudoholomorphic on the unit disc for multiplication by
`i`, and its image lies in `U`. These are the discs on which a positive cohomology assignment to
`Z` is positive when `y ∈ Z`. -/
theorem exists_isCompact_preimage_and_isPseudoholomorphicOn (hE : 4 ≤ finrank ℝ E)
    (J : SmoothAlmostComplexStructure I Y) (hZc : IsClosed Z) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ σ : C(𝔻, Y), IsCompact (σ ⁻¹' Z) ∧ σ 0 = y ∧ range σ ⊆ U ∧ (∃ z w, σ z ≠ σ w) ∧
      ∃ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
          (ball 0 1) := by
  obtain ⟨u, hu0, hhol, ⟨w, hw, hwy⟩, hmaps, ρ, hρ, hT⟩ :=
    exists_isPseudoholomorphicOn_and_norm_le_of_mem hE J hU hZ
  have hball (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  let σ : C(𝔻, Y) := ⟨fun z ↦ u z,
    hhol.continuousOn.comp_continuous Complex.UnitDisc.continuous_coe hball⟩
  refine ⟨σ, (Complex.UnitDisc.isCompact_setOf_norm_le hρ).of_isClosed_subset
    (hZc.preimage σ.continuous) fun z hz ↦ hT z (hball z) hz, ?_,
    range_subset_iff.2 fun z ↦ hmaps (hball z),
    ⟨0, .mk w (mem_ball_zero_iff.1 hw), ?_⟩, u, fun _ ↦ rfl, hhol⟩
  · simp [σ, hu0]
  · simpa [σ, hu0] using hwy.symm

namespace PositiveCohomologyAssignment

variable (A : PositiveCohomologyAssignment J Z)

/-- **A disc of positive charge through every point of the support.** Let `A` be a positive
cohomology assignment to a closed subset `Z` of an almost complex manifold without boundary,
modelled on a finite-dimensional space of dimension at least `4`, and let `y ∈ Z`, with image of
`Z ∩ U` in the extended chart at `y` of finite two-dimensional Hausdorff measure for some
neighbourhood `U` of `y`. Then some disc `σ` through `y` with image in `U` and compact preimage of
`Z` has positive charge. -/
theorem exists_charge_pos_of_mem (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {y : Y} (hy : y ∈ Z)
    {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), σ 0 = y ∧ range σ ⊆ U ∧ 0 < A.charge σ h := by
  obtain ⟨σ, hσ, hσ0, hσU, hnc, u, hu, hhol⟩ :=
    exists_isCompact_preimage_and_isPseudoholomorphicOn hE J hZc hU hZ
  exact ⟨σ, hσ, hσ0, hσU, A.charge_pos σ hσ u hu hhol hnc ⟨0, hσ0 ▸ hy⟩⟩

/-- **The charges vanish exactly on the empty set.** The charges of a positive cohomology
assignment to a closed subset `Z` of an almost complex manifold without boundary, modelled on a
finite-dimensional space of dimension at least `4`, all vanish if and only if `Z` is empty,
provided that every point `y ∈ Z` has a neighbourhood `U` such that the image of `Z ∩ U` in the
extended chart at `y` has finite two-dimensional Hausdorff measure. -/
theorem forall_charge_eq_zero_iff (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z)
    (hZ : ∀ y ∈ Z, ∃ U ∈ 𝓝 y, μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    (∀ σ h, A.charge σ h = 0) ↔ Z = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun y hy ↦ ?_, fun h σ hσ ↦
    A.charge_eq_zero σ hσ fun z ↦ by simp [h]⟩
  obtain ⟨U, hU, hZU⟩ := hZ y hy
  obtain ⟨σ, hσ, -, -, hpos⟩ := A.exists_charge_pos_of_mem hE hZc hy hU hZU
  exact (h σ hσ).not_gt hpos

end PositiveCohomologyAssignment

end TauCeti
