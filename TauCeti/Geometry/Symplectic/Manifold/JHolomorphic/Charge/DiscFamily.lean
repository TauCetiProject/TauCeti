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
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Charge.Finite
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity

/-!
# Centered families of pseudoholomorphic discs in an almost complex manifold

A centered disc family (`TauCeti.IsCenteredDiscFamily`) for an almost complex structure `J` on a
manifold `Y`, read in the extended chart `φ` at a point `y`, gives a family of discs
`z ↦ φ⁻¹ (V q z)` in `Y`. This file records that these discs are `J`-holomorphic, of class `C¹`,
immersed at their centres and jointly continuous; that the family can be found through any given
immersed `J`-holomorphic disc; and that its members meet the support `Z` of a positive cohomology
assignment in finite sets.

## Main results

* `TauCeti.IsCenteredDiscFamily.isPseudoholomorphicOn_extChartAt_symm`,
  `TauCeti.IsCenteredDiscFamily.contMDiffOn_extChartAt_symm`,
  `TauCeti.IsCenteredDiscFamily.mfderiv_extChartAt_symm_ne_zero`,
  `TauCeti.IsCenteredDiscFamily.continuousOn_extChartAt_symm`: the discs in the manifold.
* `TauCeti.IsPseudoholomorphicOn.exists_isCenteredDiscFamily`: a `C¹` pseudoholomorphic disc,
  immersed at its centre, belongs, up to a rescaling of the disc, to a centered disc family.
* `TauCeti.PositiveCohomologyAssignment.exists_subset_isCenteredDiscFamily_forall_finite`: a
  centered disc family can be shrunk about one of its discs so that its discs meet `Z` in finite
  sets, when they meet it in compact sets.
* `TauCeti.PositiveCohomologyAssignment.exists_isCenteredDiscFamily_countable_and_forall_finite`:
  near every point there is such a family, one of whose discs through the point meets `Z` in a
  countable set.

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

namespace IsCenteredDiscFamily

/-- Each disc of a centered disc family is of class `C¹`. -/
theorem contDiffOn_apply {J' : E → E →L[ℝ] E} (h : IsCenteredDiscFamily J' V O ε) {q : E × E}
    (hq : q ∈ O) : ContDiffOn ℝ 1 (V q) (ball 0 ε) :=
  h.contDiffOn.comp (f := fun z ↦ (q, z)) (by fun_prop) fun _ hz ↦ ⟨hq, hz⟩

omit [I.Boundaryless] in
/-- The discs of a centered disc family in a chart depend continuously on the parameter and the
point, as discs in the manifold. -/
theorem continuousOn_extChartAt_symm (h : IsCenteredDiscFamily (J.inChart y) V O ε)
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) :
    ContinuousOn (uncurry fun q z ↦ (extChartAt I y).symm (V q z)) (O ×ˢ ball 0 ε) :=
  (_root_.continuousOn_extChartAt_symm y).comp h.contDiffOn.continuousOn
    fun q hq ↦ hV q.1 hq.1 q.2 hq.2

/-- The discs of a centered disc family in a chart are pseudoholomorphic discs in the manifold. -/
theorem isPseudoholomorphicOn_extChartAt_symm (h : IsCenteredDiscFamily (J.inChart y) V O ε)
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) {q : E × E}
    (hq : q ∈ O) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ (extChartAt I y).symm (V q z)) (ball 0 ε) :=
  isPseudoholomorphicOn_iff.2 fun z hz ↦ (isPseudoholomorphicAt_extChartAt_symm_comp J y
    (((h.contDiffOn_apply hq).differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hz)) (hV q hq z hz)
    (h.cauchyRiemann q hq z hz)).isPseudoholomorphicWithinAt

omit [I.Boundaryless] in
/-- The discs of a centered disc family in a chart are of class `C¹` in the manifold. -/
theorem contMDiffOn_extChartAt_symm (h : IsCenteredDiscFamily (J.inChart y) V O ε)
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) {q : E × E}
    (hq : q ∈ O) :
    ContMDiffOn 𝓘(ℝ, ℂ) I 1 (fun z ↦ (extChartAt I y).symm (V q z)) (ball 0 ε) :=
  ((_root_.contMDiffOn_extChartAt_symm (n := ∞) y).of_le (by simp)).comp
    (h.contDiffOn_apply hq).contMDiffOn (hV q hq)

/-- The discs of a centered disc family in a chart are immersed at their centres, as discs in the
manifold. -/
theorem mfderiv_extChartAt_symm_ne_zero (h : IsCenteredDiscFamily (J.inChart y) V O ε)
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) {q : E × E}
    (hq : q ∈ O) : mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (extChartAt I y).symm (V q z)) 0 ≠ 0 := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  have h0 := mem_ball_self (x := (0 : ℂ)) h.pos
  have hd : DifferentiableAt ℝ (V q) 0 :=
    ((h.contDiffOn_apply hq).differentiableOn one_ne_zero).differentiableAt (ball_mem_nhds 0 h.pos)
  have hinv := isInvertible_mfderiv_extChartAt_symm (hV q hq 0 h0)
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I y).symm (V q 0) :=
    (mdifferentiableWithinAt_extChartAt_symm (hV q hq 0 h0)).mdifferentiableAt
      (by simp [I.range_eq_univ])
  have hc := (hs.hasMFDerivAt.comp (0 : ℂ) (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt)).mfderiv
  exact fun hzero ↦ h.fderiv_ne_zero q hq (ContinuousLinearMap.ext fun v ↦ hinv.injective
    (congr($(hc.symm.trans hzero) v).trans (map_zero _).symm))

end IsCenteredDiscFamily

/-- **Every immersed pseudoholomorphic disc belongs to a centered disc family.** Let `u` be a disc
of class `C¹` in an almost complex manifold without boundary, pseudoholomorphic near `0` and
immersed at `0`. In the chart at `u 0` there is a centered disc family, one of whose discs is
`z ↦ u (r z)`, for some `r > 0`. -/
theorem IsPseudoholomorphicOn.exists_isCenteredDiscFamily [FiniteDimensional ℝ E] {u : ℂ → Y}
    {R : ℝ} (hR : 0 < R)
    (hu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 R)) (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 R))
    (hu0 : mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E),
      IsCenteredDiscFamily (J.inChart (u 0)) V O ε ∧ (extChartAt I (u 0) (u 0), ξ) ∈ O ∧
      ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℂ),
        (extChartAt I (u 0)).symm (V (extChartAt I (u 0) (u 0), ξ) z) = u (r * z) := by
  have : IsManifold I 1 Y := .of_le (n := ∞) (by simp)
  set φ := extChartAt I (u 0)
  have hball := ball_mem_nhds (0 : ℂ) hR
  have huS : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ u 0 := (hu.contMDiffOn isOpen_ball huC).contMDiffAt hball
  have huc : ContinuousAt u 0 := huS.continuousAt
  have hw : ContDiffAt ℝ ∞ (φ ∘ u) 0 :=
    ((contMDiffAt_extChartAt (I := I) (n := ∞) (x := u 0)).comp (0 : ℂ) huS).contDiffAt
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ φ.source :=
    huc.eventually_mem (extChartAt_source_mem_nhds (u 0))
  have hCR : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ (φ ∘ u) z 1 +
      J.inChart (u 0) ((φ ∘ u) z) (fderiv ℝ (φ ∘ u) z Complex.I) = 0 := by
    filter_upwards [hsrc, hball] with z hz hzR
    have hhol := (hu.isPseudoholomorphicWithinAt hzR).isPseudoholomorphicAt_of_mem_nhds
      (isOpen_ball.mem_nhds hzR)
    have h := hhol.mfderiv_apply_commute (1 : ℂ)
    rw [J.fderiv_extChartAt_comp_apply_eq_inChart (u 0) (a := Complex.I) (b := (1 : ℂ))
      hhol.continuousAt hz (by simpa using h), J.inChart_inChart (u 0) (z := (φ ∘ u) z)
      (φ.map_source hz), add_neg_cancel]
  have hd0 : fderiv ℝ (φ ∘ u) 0 ≠ 0 := by
    intro h0
    refine hu0 (ContinuousLinearMap.ext fun v ↦
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := I) (u 0))).injective ?_)
    have h := huc.fderiv_extChartAt_comp_apply (mem_extChartAt_source (I := I) (u 0)) v
    rw [h0] at h
    exact h.symm.trans (map_zero _).symm
  obtain ⟨V, O, ε, ξ, hV, hξ, r, hr, hVu⟩ := exists_isCenteredDiscFamily_and_apply_eq
    (J := J.inChart (u 0)) (u := φ ∘ u)
    ((J.contDiffAt_inChart (u 0) (mem_extChartAt_target (u 0))).of_le (by simp))
    (by
      filter_upwards [extChartAt_target_mem_nhds (I := I) (u 0)] with x hx
      exact J.inChart_inChart (u 0) hx) (hw.of_le (by simp)) hCR hd0
  refine ⟨V, O, ε, ξ, hV, hξ, r, hr, ?_⟩
  have hrz : Tendsto (fun z : ℂ ↦ (r : ℂ) * z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ball_mem_nhds (0 : ℂ) hV.pos, hrz.eventually hsrc] with z hz hzs
  rw [show V (φ (u 0), ξ) z = φ (u (r * z)) from hVu z hz, φ.left_inv hzs]

namespace PositiveCohomologyAssignment

variable {Z : Set Y}

/-- **The discs of a centered disc family meet the support in finite sets.** Let `Z` be a closed
set of finite two-dimensional Hausdorff measure near `y`, in the chart at `y`, which carries a
positive cohomology assignment. A centered disc family in the chart at `y` can be shrunk about any
of its discs through `y` so that its discs take values in a given neighbourhood `N`, and meet `Z`,
on smaller concentric discs, in finite sets whenever they meet it in compact sets. -/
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

/-- In the chart at `y`, there is a family of small `J`-holomorphic discs with varying centres and
directions, with values in a given neighbourhood `N`, which meet `Z` in finite sets when they meet
it in compact sets, and one of which passes through `y` and meets `Z` in a countable set. -/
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
