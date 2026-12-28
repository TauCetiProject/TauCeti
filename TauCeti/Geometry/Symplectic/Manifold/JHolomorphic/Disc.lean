/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.Pencil
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity
import TauCeti.Topology.Maps.DomRestrict

/-!
# Pseudoholomorphic discs through the points of a set of finite area

Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional
real normed space `E` of dimension at least `4`, such as an almost complex four-manifold, and let
`Z ⊆ Y` have finite two-dimensional Hausdorff measure near a point `y`, read in the extended
chart at `y`. Then some `J`-holomorphic disc `u` through `y`, immersed at its centre, meets `Z` in
countably many points, all inside a compact subdisc of its domain, and stays in any prescribed
neighbourhood of `y`
(`TauCeti.exists_isPseudoholomorphicOn_and_norm_le_of_mem`). In the chart, the structure `J`
reads as a smooth field of complex structures on `E`, and
`TauCeti.exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank`
gives such a disc in coordinates; a coordinate solution of the Cauchy–Riemann equation is
pseudoholomorphic on `Y` (`TauCeti.isPseudoholomorphicAt_extChartAt_symm_comp`).

In the same way an embedded coordinate disc `u` in the chart at `y`, immersive and with derivative
intertwining multiplication by `i` with `J` read in the chart, is an embedded, immersive
`J`-holomorphic disc in `Y`, smooth by elliptic regularity
(`TauCeti.isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp`).

When `Z` is closed, the disc restricted to `𝔻` is a continuous disc `σ : 𝔻 → Y` with compact and
countable preimage `σ⁻¹(Z)`, nonconstant, pseudoholomorphic, meeting `Z` at `σ 0 = y` and with image
in the prescribed neighbourhood (`TauCeti.exists_isCompact_preimage_and_isPseudoholomorphicOn`):
exactly the kind of disc on which a positive cohomology assignment
(`TauCeti.PositiveCohomologyAssignment`) to `Z` must be positive.

A positive cohomology assignment to `Z` improves this: by the integrality of its charges the
countable set `σ⁻¹(Z)` is finite
(`TauCeti.PositiveCohomologyAssignment.finite_preimage_of_countable`), so a smaller disc about the
centre meets `Z` only at `y`. Hence through every point `y` of a closed set `Z` of locally finite
area carrying a positive cohomology assignment, and inside any neighbourhood of `y`, there is a
`J`-holomorphic disc, immersed at its centre, that meets `Z` only at its centre, with positive local
charge there (`TauCeti.PositiveCohomologyAssignment.exists_preimage_eq_singleton_of_mem`). Such a
disc is the central leaf from which Taubes reads the curve near `y`: a leaf with finite preimage of
`Z` is what the continuity of the charge divisors along a family of discs starts from
(`TauCeti.PositiveCohomologyAssignment.tendsto_chargeSum`).

In particular a positive cohomology assignment to a closed set `Z` of locally finite area has a disc
of positive charge through every point of `Z`, inside any neighbourhood of it
(`TauCeti.PositiveCohomologyAssignment.exists_charge_pos_of_mem`), and all its charges vanish
exactly when `Z` is empty (`TauCeti.PositiveCohomologyAssignment.forall_charge_eq_zero_iff`). In
Taubes's analysis of the large-parameter limits of the Seiberg–Witten equations, this is how a
limit whose charges all vanish, as for a label of zero symplectic area, is shown to have empty
support.

## Main results

* `TauCeti.isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp`: an embedded, immersive
  `J`-holomorphic disc in a chart is a smooth embedded, immersive `J`-holomorphic disc in `Y`.
* `TauCeti.exists_isPseudoholomorphicOn_and_norm_le_of_mem`: a `J`-holomorphic disc through `y`,
  immersed at its centre, whose preimage of `Z` is countable and lies in a closed disc of radius
  less than `1`.
* `TauCeti.exists_isCompact_preimage_and_isPseudoholomorphicOn`: for closed `Z`, a
  nonconstant pseudoholomorphic disc `σ : 𝔻 → Y` through `y`, with image in a prescribed
  neighbourhood of `y` and compact and countable preimage of `Z`.
* `TauCeti.PositiveCohomologyAssignment.exists_preimage_eq_singleton_of_mem`: a pseudoholomorphic
  disc through a given point of the support, immersed there, that meets the support nowhere else.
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

open Complex.UnitDisc
open Complex Filter Metric Set MeasureTheory Module
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc ContDiff Manifold Topology

namespace TauCeti

section Embedded

open Function Topology

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {y : Y}

/-- **An embedded `J`-holomorphic disc in a chart is one in the manifold.** Let `u : ℂ → E` be a
`C¹` map from the unit disc into the target of the extended chart at `y`, restricting to an
embedding of the unit disc, with injective derivative intertwining multiplication by `i` with the
structure `J` read in the chart at `y`. Then `(extChartAt I y).symm ∘ u` is a `J`-holomorphic,
smooth (by elliptic regularity, `TauCeti.IsPseudoholomorphicOn.contMDiffOn`) and immersive map
on the unit disc, restricting to an embedding of it. -/
theorem isPseudoholomorphicOn_and_isEmbedding_extChartAt_symm_comp {u : ℂ → E}
    (hut : MapsTo u (ball 0 1) (extChartAt I y).target) (hu : ContDiffOn ℝ 1 u (ball 0 1))
    (huemb : IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z))
    (huJ : ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ u z) ∧
      ∀ v, fderiv ℝ u z (Complex.I * v) = J.inChart y (u z) (fderiv ℝ u z v)) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
        ((extChartAt I y).symm ∘ u) (ball 0 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ ((extChartAt I y).symm ∘ u) (ball 0 1) ∧
      IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ (extChartAt I y).symm (u z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) I ((extChartAt I y).symm ∘ u) z) := by
  set φ := extChartAt I y
  have hud (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ u z :=
    (hu.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) I 1 (φ.symm ∘ u) (ball 0 1) :=
    (contMDiffOn_extChartAt_symm y).comp hu.contMDiffOn hut
  have hhol : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (φ.symm ∘ u) (ball 0 1) := isPseudoholomorphicOn_iff.2 fun z hz ↦ by
    refine (isPseudoholomorphicAt_extChartAt_symm_comp J y (hud z hz) (hut hz)
      ?_).isPseudoholomorphicWithinAt
    have h := (huJ z hz).2 1
    rw [mul_one] at h
    rw [h, J.inChart_inChart y (hut hz), add_neg_cancel]
  refine ⟨hhol, hhol.contMDiffOn isOpen_ball hsm, ?_, fun z hz ↦ ?_⟩
  · -- The chart is a continuous left inverse on its source.
    refine isEmbedding_domRestrict_of_comp hsm.continuousOn (fun z hz ↦ φ.map_target (hut hz))
      (continuousOn_extChartAt y) ?_
    have hval : (ball (0 : ℂ) 1).domRestrict (φ ∘ φ.symm ∘ u) = fun z : ball (0 : ℂ) 1 ↦ u z :=
      funext fun z ↦ φ.right_inv (hut z.property)
    exact hval ▸ huemb
  · have hs : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (u z) :=
      (mdifferentiableWithinAt_extChartAt_symm (hut hz)).mdifferentiableAt
        (by simp [I.range_eq_univ])
    have hinv := isInvertible_mfderiv_extChartAt_symm (I := I) (x := y) (hut hz)
    rw [(hs.hasMFDerivAt.comp z (hasMFDerivAt_iff_hasFDerivAt.2 (hud z hz).hasFDerivAt)).mfderiv]
    exact hinv.injective.comp (huJ z hz).1

end Embedded

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {J : SmoothAlmostComplexStructure I Y} {Z : Set Y}

/-- **A pseudoholomorphic disc through a point meeting a set of finite area in a compact set.**
Let `(Y, J)` be an almost complex manifold without boundary, modelled on a finite-dimensional
space `E` of dimension at least `4`, let `U` be a neighbourhood of `y` and let the image of
`Z ∩ U` in the extended chart at `y` have finite two-dimensional Hausdorff measure. Then there is
a map `u : ℂ → Y` with `u 0 = y` and nonzero derivative at `0`, pseudoholomorphic on the unit disc
for multiplication by `i` and mapping it into `U`, together with `ρ < 1` such that every `z` in the
unit disc with `u z ∈ Z` has `‖z‖ ≤ ρ`; moreover there are only countably many such `z`. -/
theorem exists_isPseudoholomorphicOn_and_norm_le_of_mem (hE : 4 ≤ finrank ℝ E)
    (J : SmoothAlmostComplexStructure I Y) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ u : ℂ → Y, u 0 = y ∧
      IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
        (ball 0 1) ∧
      mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0 ∧ MapsTo u (ball 0 1) U ∧ (ball 0 1 ∩ u ⁻¹' Z).Countable ∧
      ∃ ρ < 1, ∀ z ∈ ball (0 : ℂ) 1, u z ∈ Z → ‖z‖ ≤ ρ := by
  set φ := extChartAt I y
  -- A ball about `φ y` in the chart target whose points come from `U`, and a disc in it.
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (extChartAt_target_mem_nhds (I := I) y) (extChartAt_preimage_mem_nhds hU))
  obtain ⟨R, hR, v, hvC, hv0, hv1, hCR, hmaps, hcount, ρ, hρ, hT⟩ :=
    exists_fderiv_one_add_apply_fderiv_I_eq_zero_and_norm_le_of_mem_of_four_le_finrank hE
      ((J.contDiffAt_inChart y (mem_extChartAt_target y)).of_le (by simp))
      (by filter_upwards [extChartAt_target_mem_nhds (I := I) y] with z hz w
          using J.inChart_inChart y hz w) hr
      (ne_top_of_le_ne_top hZ (measure_mono inter_subset_left))
  have h1R : ball (0 : ℂ) 1 ⊆ ball 0 R := ball_subset_ball hR.le
  have hv {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : v z ∈ φ.target ∧ φ.symm (v z) ∈ U :=
    hball (hmaps (h1R hz))
  have hvZ {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hzZ : φ.symm (v z) ∈ Z) : v z ∈ φ '' (Z ∩ U) :=
    ⟨φ.symm (v z), ⟨hzZ, (hv hz).2⟩, φ.right_inv (hv hz).1⟩
  have hvd {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : DifferentiableAt ℝ v z :=
    (hvC.differentiableOn one_ne_zero z (h1R hz)).differentiableAt (isOpen_ball.mem_nhds (h1R hz))
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  refine ⟨φ.symm ∘ v, by simp [hv0, φ], isPseudoholomorphicOn_iff.2 fun z hz ↦ ?_, ?_,
    fun z hz ↦ (hv hz).2, hcount.mono fun z hz ↦ mem_inter hz.1 (hvZ hz.1 hz.2), ρ, hρ,
    fun z hz hzZ ↦ hT z hz (hvZ hz hzZ)⟩
  · exact (isPseudoholomorphicAt_extChartAt_symm_comp J y (hvd hz) (hv hz).1
      (hCR z (h1R hz))).isPseudoholomorphicWithinAt
  · -- The derivative of the inverse chart is invertible, and the first jet of `v` is not `0`.
    have hinv := isInvertible_mfderiv_extChartAt_symm (I := I) (x := y) (hv h0).1
    have hvm := (hvd h0).mdifferentiableAt
    intro h
    have hvm0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) v 0 = 0 :=
      (mfderiv_comp_eq_zero_iff_of_injective hinv.injective hvm).1 h
    have hvm' := hvm.hasMFDerivAt
    rw [hvm0] at hvm'
    -- `HasMFDerivAt.hasFDerivAt` identifies the tangent spaces of `ℂ` and `E` with `ℂ` and `E`.
    have hv' : HasFDerivAt v (0 : ℂ →L[ℝ] E) 0 := hvm'.hasFDerivAt
    exact hv1 (by rw [hv'.fderiv, zero_apply])

/-- **A pseudoholomorphic disc through a point of a closed set of finite area.** Let `(Y, J)` be
an almost complex manifold without boundary, modelled on a finite-dimensional space of dimension
at least `4`, and let `Z ⊆ Y` be closed, with image of `Z ∩ U` in the extended chart at `y ∈ Y`
of finite two-dimensional Hausdorff measure for some neighbourhood `U` of `y`. Then some
continuous disc `σ : 𝔻 → Y` with `σ 0 = y` has compact and countable preimage `σ⁻¹(Z)`, is not
constant, and is the restriction of a map `u : ℂ → Y` pseudoholomorphic on the unit disc for
multiplication by `i`, with nonzero derivative at `0`, and its image lies in `U`. These are the
discs on which a positive cohomology assignment to `Z` is positive when `y ∈ Z`. -/
theorem exists_isCompact_preimage_and_isPseudoholomorphicOn (hE : 4 ≤ finrank ℝ E)
    (J : SmoothAlmostComplexStructure I Y) (hZc : IsClosed Z) {y : Y} {U : Set Y} (hU : U ∈ 𝓝 y)
    (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ σ : C(𝔻, Y), IsCompact (σ ⁻¹' Z) ∧ (σ ⁻¹' Z).Countable ∧ σ 0 = y ∧ range σ ⊆ U ∧
      (∃ z w, σ z ≠ σ w) ∧ ∃ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
          (ball 0 1) ∧ mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0 := by
  obtain ⟨u, hu0, hhol, hu1, hmaps, hcount, ρ, hρ, hT⟩ :=
    exists_isPseudoholomorphicOn_and_norm_le_of_mem hE J hU hZ
  have hball (z : 𝔻) : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  let σ : C(𝔻, Y) := ⟨fun z ↦ u z,
    hhol.continuousOn.comp_continuous Complex.UnitDisc.continuous_coe hball⟩
  refine ⟨σ, (Complex.UnitDisc.isCompact_setOf_norm_le hρ).of_isClosed_subset
    (hZc.preimage σ.continuous) fun z hz ↦ hT z (hball z) hz,
    (hcount.preimage Complex.UnitDisc.coe_injective).mono fun z (hz : u z ∈ Z) ↦
      mem_preimage.2 (mem_inter (hball z) hz), by simp [σ, hu0],
    range_subset_iff.2 fun z ↦ hmaps (hball z), ?_, u, fun _ ↦ rfl, hhol, hu1⟩
  -- A map constant on the unit disc has derivative `0`.
  by_contra! h
  refine hu1 ?_
  have hconst : u =ᶠ[𝓝 0] fun _ ↦ u 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    simpa [σ] using h (.mk z (mem_ball_zero_iff.1 hz)) 0
  rw [hconst.mfderiv_eq]
  exact mfderiv_const

namespace PositiveCohomologyAssignment

variable (A : PositiveCohomologyAssignment J Z)

/-- **A disc meeting the support only at a given point.** Let `A` be a positive cohomology
assignment to a closed subset `Z` of an almost complex manifold without boundary, modelled on a
finite-dimensional space of dimension at least `4`, and let `y ∈ Z`, with image of `Z ∩ U` in the
extended chart at `y` of finite two-dimensional Hausdorff measure for some neighbourhood `U` of `y`.
Then some disc `σ` with `σ 0 = y` and image in `U` meets `Z` only at its centre, with positive local
charge there, and is the restriction of a map `u : ℂ → Y` pseudoholomorphic on the unit disc for
multiplication by `i`, with nonzero derivative at `0`. -/
theorem exists_preimage_eq_singleton_of_mem (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {y : Y}
    (hy : y ∈ Z) {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ σ : C(𝔻, Y), σ 0 = y ∧ range σ ⊆ U ∧ σ ⁻¹' Z = {0} ∧ 0 < A.localCharge σ 0 ∧
      ∃ u : ℂ → Y, (∀ z : 𝔻, u z = σ z) ∧
        IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
          (ball 0 1) ∧ mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0 := by
  obtain ⟨σ, hσ, hσc, hσ0, hσU, -, u, hu, hhol, hu1⟩ :=
    exists_isCompact_preimage_and_isPseudoholomorphicOn hE J hZc hU hZ
  -- The preimage of `Z` is finite, so a small disc `B(0, r)` contains no point of it but `0`.
  have hfin := A.finite_preimage_of_countable hσ hσc u hu hhol
  obtain ⟨R, hR, hiso⟩ := (0 : 𝔻).exists_pos_forall_mem_ball_eq hfin.toFinset
  obtain ⟨r, hr, hrR, hr1⟩ := exists_pos_lt_and_norm_add_le_one 0 hR
  set e := subdisc ((0 : 𝔻) : ℂ) r hr1 hr
  have he0 : e 0 = 0 := subdisc_zero
  have hpre : (σ.comp e) ⁻¹' Z = {0} := by
    ext w
    refine ⟨fun hw ↦ eq_zero_of_comp_subdisc_mem_of_isolated hr1 hr hrR
      (fun z hz ↦ hiso z (hfin.mem_toFinset.2 hz)) hw, ?_⟩
    rintro rfl
    simpa [he0, hσ0] using hy
  have hv (w : 𝔻) : u ((0 : 𝔻) + r * w) = (σ.comp e) w := by
    rw [ContinuousMap.comp_apply, ← hu, coe_subdisc_apply]
  have hhol' := hhol.comp_add_mul (c := ((0 : 𝔻) : ℂ)) hr
    (ball_subset_ball' (by simpa [add_comm] using hr1))
  refine ⟨σ.comp e, by simp [he0, hσ0], (range_comp_subset_range e σ).trans hσU, hpre,
    A.localCharge_pos_of_finite {0} (fun z ↦ by simpa using Set.ext_iff.1 hpre z) _ hv
      hhol' (by simpa [he0, hσ0] using hy), _, hv, hhol', fun h ↦ hu1 ?_⟩
  -- The derivative of `w ↦ u (r w)` at `0` is `r` times that of `u`, and `r ≠ 0`.
  have hbase : ((0 : 𝔻) : ℂ) + r • (0 : ℂ) = 0 := by simp
  simp only [← Complex.real_smul] at h
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hd := mfderiv_comp_const_add_smul_apply (I := I) u ((0 : 𝔻) : ℂ) 0 r v
  rw [h, zero_apply, hbase] at hd
  exact (smul_eq_zero_iff_right hr.ne').1 hd.symm

/-- **A disc of positive charge through every point of the support.** Let `A` be a positive
cohomology assignment to a closed subset `Z` of an almost complex manifold without boundary,
modelled on a finite-dimensional space of dimension at least `4`, and let `y ∈ Z`, with image of
`Z ∩ U` in the extended chart at `y` of finite two-dimensional Hausdorff measure for some
neighbourhood `U` of `y`. Then some disc `σ` through `y` with image in `U` and compact preimage of
`Z` has positive charge. -/
theorem exists_charge_pos_of_mem (hE : 4 ≤ finrank ℝ E) (hZc : IsClosed Z) {y : Y} (hy : y ∈ Z)
    {U : Set Y} (hU : U ∈ 𝓝 y) (hZ : μH[2] (extChartAt I y '' (Z ∩ U)) ≠ ⊤) :
    ∃ (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' Z)), σ 0 = y ∧ range σ ⊆ U ∧ 0 < A.charge σ h := by
  obtain ⟨σ, hσ0, hσU, hσ, -, u, hu, hhol, -⟩ :=
    A.exists_preimage_eq_singleton_of_mem hE hZc hy hU hZ
  have h : IsCompact (σ ⁻¹' Z) := hσ ▸ isCompact_singleton
  exact ⟨σ, h, hσ0, hσU, A.charge_pos_of_mem h u hu hhol (z := 0) (hσ0 ▸ hy)⟩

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
