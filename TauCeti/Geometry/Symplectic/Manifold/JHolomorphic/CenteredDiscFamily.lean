/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Disc.CenteredFamily
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Vanishing
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann

/-!
# Centered families of pseudoholomorphic discs in an almost complex manifold

A centered disc family (`TauCeti.IsCenteredDiscFamily`) for an almost complex structure `J` on a
manifold `Y`, read in the extended chart `φ` at a point `y`, gives a family of discs
`z ↦ φ⁻¹ (V q z)` in `Y`. This file records that, where the discs `V q` lie in the target of `φ`,
these discs are jointly continuous, of class `C¹` and `J`-holomorphic, and, if `Y` has no boundary,
that their differentials at their centres do not vanish; being complex linear, these differentials
are then injective. It also shows that, on a manifold without boundary modelled on a
finite-dimensional space, the family can be found through any given `J`-holomorphic disc whose
differential at its centre does not vanish.

## Main results

* `TauCeti.IsCenteredDiscFamily.isPseudoholomorphicOn_extChartAt_symm_comp`,
  `TauCeti.IsCenteredDiscFamily.contMDiffOn_extChartAt_symm_comp`,
  `TauCeti.IsCenteredDiscFamily.mfderiv_extChartAt_symm_comp_ne_zero`,
  `TauCeti.IsCenteredDiscFamily.continuousOn_extChartAt_symm_comp`: the discs in the manifold, where
  they lie in the chart target.
* `TauCeti.IsPseudoholomorphicOn.exists_isCenteredDiscFamily`: on a manifold without boundary
  modelled on a finite-dimensional space, a `C¹` pseudoholomorphic disc with nonzero differential at
  its centre agrees near its centre, up to a rescaling of the disc, with a disc of a centered disc
  family.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {y : Y}
  {J' : E → E →L[ℝ] E} {V : E × E → ℂ → E} {O : Set (E × E)} {ε : ℝ}

namespace IsCenteredDiscFamily

omit [IsManifold I ∞ Y] in
/-- The discs of a centered disc family in a chart, if they lie in the target of the chart, depend
continuously on the parameter and the point, as discs in the manifold. -/
theorem continuousOn_extChartAt_symm_comp (h : IsCenteredDiscFamily J' V O ε)
    (hV : ∀ q ∈ O, ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) :
    ContinuousOn (uncurry fun q z ↦ (extChartAt I y).symm (V q z)) (O ×ˢ ball 0 ε) :=
  (continuousOn_extChartAt_symm y).comp h.contDiffOn.continuousOn
    fun q hq ↦ hV q.1 hq.1 q.2 hq.2

/-- A disc of a centered disc family in a chart, if it lies in the target of the chart, is a
pseudoholomorphic disc in the manifold. -/
theorem isPseudoholomorphicOn_extChartAt_symm_comp (h : IsCenteredDiscFamily (J.inChart y) V O ε)
    {q : E × E} (hq : q ∈ O) (hV : ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) :
    IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J
      (fun z ↦ (extChartAt I y).symm (V q z)) (ball 0 ε) :=
  isPseudoholomorphicOn_iff.2 fun z hz ↦
    (isPseudoholomorphicAt_extChartAt_symm_comp_of_eventually_mem J y
      (((h.contDiffOn_apply hq).differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hz)) (eventually_of_mem (isOpen_ball.mem_nhds hz) hV)
      (h.cauchyRiemann q hq z hz)).isPseudoholomorphicWithinAt

omit [IsManifold I ∞ Y] in
/-- A disc of a centered disc family in a chart, if it lies in the target of the chart, is of class
`C¹` in the manifold. -/
theorem contMDiffOn_extChartAt_symm_comp [IsManifold I 1 Y] (h : IsCenteredDiscFamily J' V O ε)
    {q : E × E} (hq : q ∈ O) (hV : ∀ z ∈ ball (0 : ℂ) ε, V q z ∈ (extChartAt I y).target) :
    ContMDiffOn 𝓘(ℝ, ℂ) I 1 (fun z ↦ (extChartAt I y).symm (V q z)) (ball 0 ε) :=
  (contMDiffOn_extChartAt_symm y).comp (h.contDiffOn_apply hq).contMDiffOn hV

omit [IsManifold I ∞ Y] in
/-- On a manifold without boundary, the differential at its centre of a disc of a centered disc
family in a chart, whose centre lies in the target of the chart, does not vanish, as a disc in the
manifold. -/
theorem mfderiv_extChartAt_symm_comp_ne_zero [I.Boundaryless] [IsManifold I 1 Y]
    (h : IsCenteredDiscFamily J' V O ε) {q : E × E} (hq : q ∈ O)
    (hqt : q.1 ∈ (extChartAt I y).target) :
    mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (extChartAt I y).symm (V q z)) 0 ≠ 0 := by
  rw [← h.apply_zero q hq] at hqt
  have hd : DifferentiableAt ℝ (V q) 0 :=
    ((h.contDiffOn_apply hq).differentiableOn one_ne_zero).differentiableAt (ball_mem_nhds 0 h.pos)
  intro h0
  have hV0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (V q) 0 = 0 :=
    (mfderiv_comp_eq_zero_iff_of_injective (isInvertible_mfderiv_extChartAt_symm hqt).injective
      hd.mdifferentiableAt).1 h0
  -- Between normed spaces, `mfderiv` is `fderiv`.
  exact h.fderiv_ne_zero q hq (by rwa [mfderiv_eq_fderiv] at hV0)

end IsCenteredDiscFamily

/-- **Every immersed pseudoholomorphic disc belongs to a centered disc family.** Let `u` be a disc
of class `C¹` in an almost complex manifold without boundary, modelled on a finite-dimensional
space, pseudoholomorphic near `0` and with nonzero differential at `0`. In the chart at `u 0` there
is a centered disc family, one of whose discs agrees near `0` with `z ↦ u (r z)`, for some
`r > 0`. -/
theorem IsPseudoholomorphicOn.exists_isCenteredDiscFamily [I.Boundaryless] [FiniteDimensional ℝ E]
    {u : ℂ → Y} {R : ℝ} (hR : 0 < R)
    (hu : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth J u
      (ball 0 R)) (huC : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 R))
    (hu0 : mfderiv 𝓘(ℝ, ℂ) I u 0 ≠ 0) :
    ∃ (V : E × E → ℂ → E) (O : Set (E × E)) (ε : ℝ) (ξ : E),
      IsCenteredDiscFamily (J.inChart (u 0)) V O ε ∧ (extChartAt I (u 0) (u 0), ξ) ∈ O ∧
      ∃ r > (0 : ℝ), ∀ᶠ z in 𝓝 (0 : ℂ),
        (extChartAt I (u 0)).symm (V (extChartAt I (u 0) (u 0), ξ) z) = u (r * z) := by
  set φ := extChartAt I (u 0)
  have hball := ball_mem_nhds (0 : ℂ) hR
  have huS : ContMDiffAt 𝓘(ℝ, ℂ) I 1 u 0 := huC.contMDiffAt hball
  have huc : ContinuousAt u 0 := huS.continuousAt
  have hw : ContDiffAt ℝ 1 (φ ∘ u) 0 :=
    ((contMDiffAt_extChartAt (I := I) (n := 1) (x := u 0)).comp (0 : ℂ) huS).contDiffAt
  have hsrc : ∀ᶠ z in 𝓝 (0 : ℂ), u z ∈ φ.source :=
    huc.eventually_mem (extChartAt_source_mem_nhds (u 0))
  have hCR : ∀ᶠ z in 𝓝 (0 : ℂ), fderiv ℝ (φ ∘ u) z 1 +
      J.inChart (u 0) ((φ ∘ u) z) (fderiv ℝ (φ ∘ u) z Complex.I) = 0 := by
    filter_upwards [hsrc, hball] with z hz hzR
    have hhol := (hu.isPseudoholomorphicWithinAt hzR).isPseudoholomorphicAt_of_mem_nhds
      (isOpen_ball.mem_nhds hzR)
    rw [← SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth] at hhol
    have heq : extChartAt I (u 0) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ)).symm = φ ∘ u := by
      ext z
      simp [φ]
    have h := IsPseudoholomorphicAt.fderiv_extChartAt_comp_add_eq_zero_of_mem
      (c := (0 : ℂ)) (u 0) (z := z) (by simp) (by simpa using hhol) (by simpa [φ] using hz)
    rw [heq] at h
    exact h
  have hd0 : fderiv ℝ (φ ∘ u) 0 ≠ 0 := fun h0 ↦ hu0 (ContinuousLinearMap.ext fun (v : ℂ) ↦
    (huc.fderiv_extChartAt_comp_apply_eq_zero_iff (mem_extChartAt_source (I := I) (u 0)) v).1
      (by rw [h0, zero_apply]))
  obtain ⟨V, O, ε, ξ, hV, hξ, r, hr, hVu⟩ := exists_isCenteredDiscFamily_and_apply_eq
    (J := J.inChart (u 0)) (u := φ ∘ u)
    ((J.contDiffAt_inChart (u 0) (mem_extChartAt_target (u 0))).of_le (by simp))
    (by
      filter_upwards [extChartAt_target_mem_nhds (I := I) (u 0)] with x hx
      exact J.inChart_inChart (u 0) hx) hw hCR hd0
  simp only [Function.comp_apply] at hξ hVu
  refine ⟨V, O, ε, ξ, hV, hξ, r, hr, ?_⟩
  have hrz : Tendsto (fun z : ℂ ↦ (r : ℂ) * z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [ball_mem_nhds (0 : ℂ) hV.pos, hrz.eventually hsrc] with z hz hzs
  rw [hVu z hz, φ.left_inv hzs]

end TauCeti
