/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart

/-!
# The capped surface and its ends

The input-exchange family capped at `0` lives on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`): the input end at `1` is read in the positive end chart `φ'_1` of
the pair of pants, the output end in the chart `c + φ'_∞` recentred at a point `c ∈ [0, 1]`, and
the capped puncture `0` is an interior point. The capped surface is open
(`TauCeti.Floer.isOpen_cappedDomain`) and is the plane minus one point
(`TauCeti.Floer.finite_compl_cappedDomain`). This file sets up that geometry, in the namespace
`TauCeti.Floer`: the charts `TauCeti.Floer.cappedEndChart c e` of the ends, with longitudinal
coordinates `TauCeti.Floer.cappedEndCoord c e`, indexed by `e : Bool` with `true` the input end,
and the cores `TauCeti.Floer.cappedCore c T`, the annuli
`Σ_T = {exp (-2πT) / 2 ≤ |w - 1|, |w - c| ≤ 2 exp (2πT)}` bounded by the circles `s = T` of the two
ends.

Both end charts are real charts of holomorphic maps
(`TauCeti.Floer.cappedEndChart_true_eq_realChart`,
`TauCeti.Floer.cappedEndChart_false_eq_realChart`,
`TauCeti.Floer.isComplexLinearMap_fderiv_cappedEndChart`) injective on the band `ℝ × [0, 1)`
(`TauCeti.Floer.injOn_cappedEndChart`). Beyond the height `0` they land in the capped surface
(`TauCeti.Floer.cappedEndChart_mem_cappedDomain`), and the core together with the images of the
bands `(T, ∞) × [0, 1)` covers the capped surface
(`TauCeti.Floer.cappedDomain_subset_cappedCore_union_iUnion_image`). For `T ≥ 0` the core `Σ_T`
is the set of points of the capped surface whose coordinate on each end is at most `T`
(`TauCeti.Floer.mem_cappedCore_iff_forall_cappedEndCoord_le`), and beyond the height `0` the two
ends are disjoint (`TauCeti.Floer.cappedEndCoord_nonpos_of_ne`). The coordinate of each end is
bounded above on a compact subset of the capped surface
(`TauCeti.Floer.exists_forall_cappedEndCoord_le`), so a `C¹` covector field with compact support
there has integrable energy density in the chart of each end
(`TauCeti.Floer.integrableOn_sobolevDensity_covectorPullback_cappedEndChart`).

A cutoff along the output end, `TauCeti.Floer.recenteredCutoff c a b`, rises from `0` to `1` with
the longitudinal coordinate of the end recentred at `c` on a neck `[a, b]`: it is smooth
(`TauCeti.Floer.contDiff_recenteredCutoff`), constant off the neck
(`TauCeti.Floer.recenteredCutoff_eventuallyEq_zero`,
`TauCeti.Floer.recenteredCutoff_eventuallyEq_one`,
`TauCeti.Floer.fderiv_recenteredCutoff_eq_zero`), and a function of `s` alone in the chart
`c + φ'_∞` (`TauCeti.Floer.recenteredCutoff_comp_cappedEndChart`). The two pieces `f η` and
`(1 - f) η` of a field `η` are supported beyond the height `a` and up to the height `b`
(`TauCeti.Floer.tsupport_recenteredCutoff_smul_subset`,
`TauCeti.Floer.tsupport_one_sub_recenteredCutoff_smul_subset`). It cuts covector fields at a long
neck of the recentred output end, both of the capped family and of the input-exchange family.
The cutoff of the end `e` of the capped surface, `TauCeti.Floer.cappedEndCutoff c e a b`, is the
cutoff `TauCeti.Floer.gluingCutoff 1 a b` of the pair of pants on the input end and the recentred
cutoff on the output end; it is `ψ((σ - a) / (b - a))` for the longitudinal coordinate `σ` of its
end (`TauCeti.Floer.cappedEndCutoff_apply`), so `0` up to the height `a` and `1` from the height
`b` on (`TauCeti.Floer.cappedEndCutoff_eq_zero`, `TauCeti.Floer.cappedEndCutoff_eq_one`). The
capped surface avoids the centre of the input end
(`TauCeti.Floer.ne_endCenter_one_of_mem_cappedDomain`). On the capped surface the cutoff is smooth
(`TauCeti.Floer.contDiffOn_cappedEndCutoff`), `0` near points below the height `a` and `1` near
points beyond the height `b` of its end (`TauCeti.Floer.cappedEndCutoff_eventuallyEq_zero`,
`TauCeti.Floer.cappedEndCutoff_eventuallyEq_one`), has derivative zero off the image of the neck
(`TauCeti.Floer.fderiv_cappedEndCutoff_eq_zero_of_notMem_image`), is a function of `s` alone in the
chart of its end (`TauCeti.Floer.cappedEndCutoff_comp_cappedEndChart`), and cuts a field into
pieces beyond the height `a` and up to the height `b` of that end
(`TauCeti.Floer.tsupport_cappedEndCutoff_smul_subset`,
`TauCeti.Floer.tsupport_one_sub_cappedEndCutoff_smul_subset`).

This geometry is shared by the semi-Fredholm estimate of the formal adjoint
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Patching`) and the Fredholm property
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm`) of the linearized operator
along the family.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology NNReal Manifold Real

namespace TauCeti.Floer

variable {c : ℝ}

/-! ### The ends of the capped surface -/

/-- The capped surface `ℂ ∖ {1}`, in real coordinates. -/
@[expose] def cappedDomain : Set (ℝ × ℝ) := {z | Complex.equivRealProdCLM.symm z ≠ 1}

@[simp]
theorem mem_cappedDomain {z : ℝ × ℝ} :
    z ∈ cappedDomain ↔ Complex.equivRealProdCLM.symm z ≠ 1 :=
  Iff.rfl

/-- The defining equation of the capped surface in real coordinates, for rewriting between it and
the set of points that are not `1` as complex numbers. -/
theorem cappedDomain_def : cappedDomain = {z | Complex.equivRealProdCLM.symm z ≠ 1} := (rfl)

/-- The capped surface is open. -/
theorem isOpen_cappedDomain : IsOpen cappedDomain :=
  isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous continuous_const

/-- The capped surface `ℂ ∖ {1}` is the plane minus one point. -/
theorem finite_compl_cappedDomain : cappedDomainᶜ.Finite :=
  finite_compl_setOf_equivRealProdCLM_symm_ne 1

/-- The pair of pants lies in the capped surface. -/
theorem thricePuncturedSphereReal_subset_cappedDomain :
    thricePuncturedSphereReal ⊆ cappedDomain :=
  fun _ hz ↦ (mem_thricePuncturedSphereReal_iff.1 hz).2

/-- The longitudinal coordinate of the end `e` of the capped surface: on the input end at `1`
(`true`) the first positive end coordinate of the pair of pants, on the output end (`false`) the
first positive end coordinate of the output end recentred at `c`. -/
noncomputable def cappedEndCoord (c : ℝ) : Bool → ℝ × ℝ → ℝ
  | true, z => (positiveEndCoord one z).1
  | false, z => (positiveEndCoord inf (z - (c, 0))).1

/-- The chart of the end `e` of the capped surface: the positive end chart `φ'_1` on the input
end, and `c + φ'_∞` on the output end. -/
noncomputable def cappedEndChart (c : ℝ) : Bool → ℝ × ℝ → ℝ × ℝ
  | true => positiveEndChart one
  | false => fun ζ ↦ positiveEndChart inf ζ + (c, 0)

/-- The coordinate of the input end of the capped surface is the first positive end coordinate
of the pair of pants at `1`. -/
@[simp]
theorem cappedEndCoord_true (z : ℝ × ℝ) : cappedEndCoord c true z = (positiveEndCoord one z).1 := by
  rfl

/-- The coordinate of the output end of the capped surface is the first positive end coordinate
of the output end, recentred at `c`. -/
@[simp]
theorem cappedEndCoord_false (z : ℝ × ℝ) :
    cappedEndCoord c false z = (positiveEndCoord inf (z - (c, 0))).1 := by
  rfl

/-- The chart of the input end of the capped surface is the positive end chart `φ'_1`. -/
@[simp]
theorem cappedEndChart_true : cappedEndChart c true = positiveEndChart one := by
  rfl

/-- The chart of the output end of the capped surface is the end chart `c + φ'_∞`. -/
@[simp]
theorem cappedEndChart_false :
    cappedEndChart c false = fun ζ ↦ positiveEndChart inf ζ + (c, 0) := by
  rfl

/-- The chart of the input end of the capped surface is the real chart of `w ↦ φ_1(w)`. -/
theorem cappedEndChart_true_eq_realChart :
    cappedEndChart c true =
      TauCeti.Complex.realChart fun w ↦ one.cylindricalEndLift ((one.endSign : ℂ) * w) := by
  rw [cappedEndChart_true, positiveEndChart_eq_realChart]

/-- The chart `c + φ'_∞` of the output end of the capped surface is the real chart of
`w ↦ c + φ_∞(-w)`. -/
theorem cappedEndChart_false_eq_realChart (c : ℝ) :
    cappedEndChart c false =
      TauCeti.Complex.realChart fun w ↦ c + inf.cylindricalEndLift ((inf.endSign : ℂ) * w) := by
  funext ζ
  -- Compare the two sides in `ℂ`, where adding `(c, 0)` is adding `c`.
  apply Complex.equivRealProdCLM.symm.injective
  rw [cappedEndChart_false, TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero,
    positiveEndChart_eq_realChart, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    TauCeti.Complex.equivRealProdCLM_symm_realChart]
  exact add_comm _ _

/-- The chart of each end of the capped surface is injective on the band `ℝ × [0, 1)`. -/
theorem injOn_cappedEndChart (e : Bool) : InjOn (cappedEndChart c e) (univ ×ˢ Ico 0 1) := by
  cases e
  · rw [cappedEndChart_false]
    exact fun a ha b hb hab ↦ (injOn_positiveEndChart inf 0).mono
      (prod_mono subset_rfl (by norm_num)) ha hb (add_right_cancel hab)
  · rw [cappedEndChart_true]
    exact (injOn_positiveEndChart one 0).mono (prod_mono subset_rfl (by norm_num))

/-- The longitudinal coordinate recovers the first coordinate of a point of the end chart. -/
theorem cappedEndCoord_cappedEndChart (e : Bool) (ζ : ℝ × ℝ) :
    cappedEndCoord c e (cappedEndChart c e ζ) = ζ.1 := by
  cases e <;> simp

/-- The charts of the ends of the capped surface are smooth. -/
theorem contDiff_cappedEndChart (e : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cappedEndChart c e) := by
  cases e
  · exact (contDiff_positiveEndChart inf n).add contDiff_const
  · exact contDiff_positiveEndChart one n

/-- Beyond the height `0`, the chart of each end lands in the capped surface, for `c ∈ [0, 1]`. -/
theorem cappedEndChart_mem_cappedDomain (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (e : Bool) {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) : cappedEndChart c e ζ ∈ cappedDomain := by
  cases e
  · rw [cappedEndChart_false, mem_cappedDomain]
    exact equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ hζ
  · rw [cappedEndChart_true, mem_cappedDomain]
    simpa [endCenter_one] using equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ

/-- The chart of each end of the capped surface is holomorphic. -/
theorem isComplexLinearMap_fderiv_cappedEndChart (c : ℝ) (e : Bool) (ζ : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (AlmostComplexStructure.product ℝ)
      (fderiv ℝ (cappedEndChart c e) ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
  cases e
  · rw [cappedEndChart_false, fderiv_add_const]
    exact isComplexLinearMap_fderiv_positiveEndChart inf ζ
  · rw [cappedEndChart_true]
    exact isComplexLinearMap_fderiv_positiveEndChart one ζ

/-- Away from `c`, the coordinate of the output end exceeds `r` exactly off the closed disc
`‖w - c‖ ≤ 2 exp (2πr)`. -/
private theorem lt_cappedEndCoord_false_iff {r : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) :
    r < cappedEndCoord c false z ↔
      2 * Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z - c‖ := by
  rw [cappedEndCoord_false, lt_fst_positiveEndCoord_inf_iff,
    TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
  rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]
  exact sub_ne_zero.2 hz

/-- On the closed disc `‖w - c‖ ≤ 2 exp (2πr)` with `r ≥ 0`, the coordinate of the output end is at
most `r`. -/
theorem cappedEndCoord_false_le {r : ℝ} (hr : 0 ≤ r) {z : ℝ × ℝ}
    (hz : ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π * r)) :
    cappedEndCoord c false z ≤ r := by
  rw [cappedEndCoord_false, fst_positiveEndCoord, endSign_inf, neg_one_mul]
  refine neg_re_endCoord_inf_le hr ?_
  rwa [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero]

/-- Away from `1`, the coordinate of the input end is at most `r` exactly off the open disc
`‖w - 1‖ < exp (-2πr) / 2`. -/
private theorem cappedEndCoord_true_le_iff {r : ℝ} {z : ℝ × ℝ} (hz : z ∈ cappedDomain) :
    cappedEndCoord c true z ≤ r ↔
      Real.exp (-(2 * π * r)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - 1‖ := by
  rw [cappedEndCoord_true, fst_positiveEndCoord, endSign_one, one_mul,
    re_endCoord_le_iff (by decide) (by rw [endCenter_one]; exact hz), endCenter_one]

/-- A point lies beyond the height `0` on at most one end of the capped surface. -/
theorem cappedEndCoord_nonpos_of_ne (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {e e' : Bool}
    (hee' : e ≠ e') {z : ℝ × ℝ} (h : 0 < cappedEndCoord c e z) : cappedEndCoord c e' z ≤ 0 := by
  have h₂ := Complex.norm_sub_ofReal_le_norm_sub_one_add_one hc₀ (by linarith)
    (Complex.equivRealProdCLM.symm z)
  cases e <;> cases e' <;> simp only [ne_eq, not_true_eq_false] at hee'
  · -- Beyond `0` on the output end, `‖w - c‖ > 2`, so `‖w - 1‖ > 1`.
    have h₁ := two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub h
    rw [cappedEndCoord_true, fst_positiveEndCoord, endSign_one, one_mul]
    exact re_endCoord_nonpos_of_le_norm_sub_endCenter (by decide) (by rw [endCenter_one]; linarith)
  · -- Beyond `0` on the input end, `‖w - 1‖ < 1/2`, so `‖w - c‖ < 3/2`.
    have h₁ := norm_sub_one_lt_of_pos_fst_positiveEndCoord_one h
    refine cappedEndCoord_false_le le_rfl ?_
    simp only [mul_zero, Real.exp_zero, mul_one]
    linarith

/-- The coordinate of the input end is smooth on the capped surface. -/
theorem contDiffAt_cappedEndCoord_true {z : ℝ × ℝ} (hz : z ∈ cappedDomain)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (cappedEndCoord c true) z :=
  contDiffAt_fst_positiveEndCoord one (by rw [endCenter_one]; exact hz)

/-- The coordinate of the output end is smooth away from `c`. -/
theorem contDiffAt_cappedEndCoord_false {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (cappedEndCoord c false) z := by
  have h : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero, endCenter_inf]
    exact sub_ne_zero.2 hz
  exact (contDiffAt_fst_positiveEndCoord inf h).comp z (contDiffAt_id.sub contDiffAt_const)

/-! ### A cutoff along the output end -/

/-- The cutoff `ψ((σ - a) / (b - a))` along the output end recentred at `c`, for the smooth
transition function `ψ` and the longitudinal coordinate `σ` of the recentred end
(`TauCeti.Floer.cappedEndCoord c false`): it is `0` where `σ ≤ a` and `1` where `σ ≥ b`. Read in
the chart `c + φ'_∞` of the output end it is a function of `s` alone, rising on the neck `[a, b]`
(`TauCeti.Floer.recenteredCutoff_comp_cappedEndChart`). -/
noncomputable def recenteredCutoff (c a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((positiveEndCoord inf (z - (c, 0))).1 - a) / (b - a))

theorem recenteredCutoff_apply (c a b : ℝ) (z : ℝ × ℝ) :
    recenteredCutoff c a b z =
      Real.smoothTransition (((positiveEndCoord inf (z - (c, 0))).1 - a) / (b - a)) :=
  (rfl)

theorem recenteredCutoff_mem_Icc (c a b : ℝ) (z : ℝ × ℝ) :
    recenteredCutoff c a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff vanishes near the recentred centre `c`, `a ≥ 0`: there the longitudinal coordinate
of the recentred end is at most `0`. -/
theorem recenteredCutoff_eventuallyEq_zero_of_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {z : ℝ × ℝ} (hzc : Complex.equivRealProdCLM.symm z = c) :
    recenteredCutoff c a b =ᶠ[𝓝 z] 0 := by
  have hn : ‖Complex.equivRealProdCLM.symm z - c‖ < 2 := by
    rw [hzc, sub_self, norm_zero]
    norm_num
  filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℝ × ℝ ↦
    ‖Complex.equivRealProdCLM.symm w - c‖) continuous_const).mem_nhds hn] with w hw
  have := cappedEndCoord_false_le (c := c) le_rfl (z := w) (by simpa using hw.le)
  rw [cappedEndCoord_false] at this
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

/-- The cutoff vanishes near every point below the height `a ≥ 0` of the recentred end, including
the recentred centre, near which the longitudinal coordinate is at most `0`. -/
theorem recenteredCutoff_eventuallyEq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℝ × ℝ}
    (hz : (positiveEndCoord inf (z - (c, 0))).1 < a) :
    recenteredCutoff c a b =ᶠ[𝓝 z] 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · exact recenteredCutoff_eventuallyEq_zero_of_eq ha hab.le hzc
  filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
    (Iio_mem_nhds (by rw [cappedEndCoord_false]; exact hz : cappedEndCoord c false z < a))]
    with w hw
  rw [cappedEndCoord_false] at hw
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith))

/-- The cutoff is `1` near every point beyond the height `b ≥ 0` of the recentred end. -/
theorem recenteredCutoff_eventuallyEq_one {a b : ℝ} (hb : 0 ≤ b) (hab : a < b) {z : ℝ × ℝ}
    (hz : b < (positiveEndCoord inf (z - (c, 0))).1) :
    recenteredCutoff c a b =ᶠ[𝓝 z] 1 := by
  have hzc : Complex.equivRealProdCLM.symm z ≠ c := sub_ne_zero.1 (norm_pos_iff.1
    (zero_lt_two.trans (two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub (by linarith))))
  filter_upwards [(contDiffAt_cappedEndCoord_false (n := 0) hzc).continuousAt.eventually
    (Ioi_mem_nhds (by rw [cappedEndCoord_false]; exact hz : b < cappedEndCoord c false z))]
    with w hw
  rw [cappedEndCoord_false] at hw
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

private theorem hasFDerivAt_recenteredCutoff (c a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ c) :
    HasFDerivAt (recenteredCutoff c a b)
      (deriv Real.smoothTransition (((positiveEndCoord inf (z - (c, 0))).1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (cappedEndCoord c false) z) z := by
  have hs := ((contDiffAt_cappedEndCoord_false (n := 1) hz).differentiableAt
    one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [recenteredCutoff, div_eq_mul_inv, cappedEndCoord_false]
  · simp only [div_eq_mul_inv, cappedEndCoord_false]

/-- The cutoff is smooth, for a neck `[a, b]` with `a ≥ 0`. -/
theorem contDiff_recenteredCutoff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {n : ℕ∞} :
    ContDiff ℝ n (recenteredCutoff c a b) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · exact contDiffAt_const.congr_of_eventuallyEq
      (recenteredCutoff_eventuallyEq_zero_of_eq ha hab.le hzc)
  · have hs := contDiffAt_cappedEndCoord_false (n := n) hzc
    rw [funext (cappedEndCoord_false (c := c))] at hs
    exact Real.smoothTransition.contDiff.contDiffAt.comp z
      ((hs.sub contDiffAt_const).div_const _)

/-- Off the neck `a < σ < b` of the recentred end, `a ≥ 0`, the cutoff has derivative zero. -/
theorem fderiv_recenteredCutoff_eq_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {z : ℝ × ℝ}
    (h : (positiveEndCoord inf (z - (c, 0))).1 ∉ Ioo a b) :
    fderiv ℝ (recenteredCutoff c a b) z = 0 := by
  by_cases hzc : Complex.equivRealProdCLM.symm z = c
  · rw [(recenteredCutoff_eventuallyEq_zero_of_eq ha hab.le hzc).fderiv_eq]
    exact fderiv_const_apply 0
  rw [(hasFDerivAt_recenteredCutoff c a b hzc).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (by linarith)), zero_smul]

/-- Off the image under the chart `c + φ'_∞` of the output end of the neck `[a, b] × [0, 1)`,
`a ≥ 0`, the cutoff has derivative zero. -/
theorem fderiv_recenteredCutoff_eq_zero_of_notMem_image {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∉ cappedEndChart c false '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (recenteredCutoff c a b) z = 0 := by
  refine fderiv_recenteredCutoff_eq_zero ha hab fun h ↦ ?_
  have hc := inf.ne_endCenter_of_endSign_mul_re_endCoord_pos
    (w := Complex.equivRealProdCLM.symm (z - (c, 0)))
    (by rw [← fst_positiveEndCoord]; linarith [h.1])
  refine hz ⟨endBandCoord inf (z - (c, 0)), ⟨?_, (endBandCoord_mem inf (z - (c, 0))).2⟩, ?_⟩
  · simp only [endBandCoord_apply, mem_Icc]
    exact ⟨h.1.le, h.2.le⟩
  · rw [cappedEndChart_false]
    simp only [positiveEndChart_endBandCoord inf hc, sub_add_cancel]

/-- The piece `f η` of a field `η` supported in `S`, cut by the cutoff `f`, is supported in `S`
beyond the height `a ≥ 0` of the recentred end. -/
theorem tsupport_recenteredCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M] {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {S : Set (ℝ × ℝ)} {η : ℝ × ℝ → M} (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ recenteredCutoff c a b z • η z) ⊆
      {z | z ∈ S ∧ a ≤ (positiveEndCoord inf (z - (c, 0))).1} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [recenteredCutoff_eventuallyEq_zero ha hab h] with y hy
  simp [hy]

/-- The piece `(1 - f) η` of a field `η` supported in `S`, cut by the cutoff `f`, is supported in
`S` up to the height `b ≥ 0` of the recentred end. -/
theorem tsupport_one_sub_recenteredCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M]
    {a b : ℝ} (hb : 0 ≤ b) (hab : a < b) {S : Set (ℝ × ℝ)} {η : ℝ × ℝ → M} (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ (1 - recenteredCutoff c a b z) • η z) ⊆
      {z | z ∈ S ∧ (positiveEndCoord inf (z - (c, 0))).1 ≤ b} := by
  intro z hz
  refine ⟨hηS (tsupport_smul_subset_right _ _ hz), le_of_not_gt fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [recenteredCutoff_eventuallyEq_one hb hab h] with y hy
  simp [hy]

/-- The cutoff read in the chart `c + φ'_∞` of the output end is a function of `s` alone. -/
theorem recenteredCutoff_comp_cappedEndChart (c a b : ℝ) :
    recenteredCutoff c a b ∘ cappedEndChart c false =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  rw [comp_apply, recenteredCutoff_apply, ← cappedEndCoord_false, cappedEndCoord_cappedEndChart]

/-! ### The cutoffs of the two ends -/

/-- The cutoff of the end `e` of the capped surface rising on the neck `[a, b]` of its longitudinal
coordinate `TauCeti.Floer.cappedEndCoord c e`: the cutoff `TauCeti.Floer.gluingCutoff 1 a b` of
the pair of pants on the input end (`true`), and `TauCeti.Floer.recenteredCutoff c a b` on the
output end recentred at `c` (`false`). -/
noncomputable def cappedEndCutoff (c : ℝ) : Bool → ℝ → ℝ → ℝ × ℝ → ℝ
  | true => gluingCutoff one
  | false => recenteredCutoff c

@[simp]
theorem cappedEndCutoff_true : cappedEndCutoff c true = gluingCutoff one := (rfl)

@[simp]
theorem cappedEndCutoff_false : cappedEndCutoff c false = recenteredCutoff c := (rfl)

/-- The cutoff of the end `e` is `ψ((σ - a) / (b - a))` for the smooth transition function `ψ`
and the longitudinal coordinate `σ = TauCeti.Floer.cappedEndCoord c e` of that end. -/
theorem cappedEndCutoff_apply (c : ℝ) (e : Bool) (a b : ℝ) (z : ℝ × ℝ) :
    cappedEndCutoff c e a b z =
      Real.smoothTransition ((cappedEndCoord c e z - a) / (b - a)) := by
  cases e
  · rw [cappedEndCutoff_false, recenteredCutoff_apply, cappedEndCoord_false]
  · rw [cappedEndCutoff_true, gluingCutoff_apply, cappedEndCoord_true]

theorem cappedEndCutoff_mem_Icc (c : ℝ) (e : Bool) (a b : ℝ) (z : ℝ × ℝ) :
    cappedEndCutoff c e a b z ∈ Icc 0 1 := by
  rw [cappedEndCutoff_apply]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cutoff of the end `e` is `0` up to the height `a` of that end. -/
theorem cappedEndCutoff_eq_zero (e : Bool) {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : cappedEndCoord c e z ≤ a) : cappedEndCutoff c e a b z = 0 := by
  rw [cappedEndCutoff_apply]
  exact Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The cutoff of the end `e` is `1` from the height `b` of that end on. -/
theorem cappedEndCutoff_eq_one (e : Bool) {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : b ≤ cappedEndCoord c e z) : cappedEndCutoff c e a b z = 1 := by
  rw [cappedEndCutoff_apply]
  exact Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The capped surface avoids the centre `1` of the input end. -/
theorem ne_endCenter_one_of_mem_cappedDomain {z : ℝ × ℝ} (hz : z ∈ cappedDomain) :
    Complex.equivRealProdCLM.symm z ≠ one.endCenter := by
  rw [endCenter_one]
  exact mem_cappedDomain.1 hz

/-- The cutoff of each end vanishes near every point of the capped surface below the height
`a ≥ 0` of that end. -/
theorem cappedEndCutoff_eventuallyEq_zero (e : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∈ cappedDomain) (hza : cappedEndCoord c e z < a) :
    cappedEndCutoff c e a b =ᶠ[𝓝 z] 0 := by
  cases e
  · rw [cappedEndCutoff_false]
    exact recenteredCutoff_eventuallyEq_zero ha hab (by rwa [cappedEndCoord_false] at hza)
  · filter_upwards [(contDiffAt_cappedEndCoord_true (c := c) hz (n := 0)).continuousAt.eventually
      (Iio_mem_nhds hza)] with y hy
    exact cappedEndCutoff_eq_zero true hab hy.le

/-- The cutoff of each end is `1` near every point of the capped surface beyond the height `b ≥ 0`
of that end. -/
theorem cappedEndCutoff_eventuallyEq_one (e : Bool) {a b : ℝ} (hb : 0 ≤ b) (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∈ cappedDomain) (hzb : b < cappedEndCoord c e z) :
    cappedEndCutoff c e a b =ᶠ[𝓝 z] 1 := by
  cases e
  · rw [cappedEndCutoff_false]
    exact recenteredCutoff_eventuallyEq_one hb hab (by rwa [cappedEndCoord_false] at hzb)
  · filter_upwards [(contDiffAt_cappedEndCoord_true (c := c) hz (n := 0)).continuousAt.eventually
      (Ioi_mem_nhds hzb)] with y hy
    exact cappedEndCutoff_eq_one true hab hy.le

/-- The cutoff of each end is smooth on the capped surface, for a neck `[a, b]` with `a ≥ 0`. -/
theorem contDiffOn_cappedEndCutoff (e : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {n : ℕ∞} :
    ContDiffOn ℝ n (cappedEndCutoff c e a b) cappedDomain := by
  cases e
  · rw [cappedEndCutoff_false]
    exact (contDiff_recenteredCutoff ha hab).contDiffOn
  · rw [cappedEndCutoff_true]
    exact contDiffOn_gluingCutoff one a b fun _ ↦ ne_endCenter_one_of_mem_cappedDomain

/-- The cutoff of each end read in the chart of that end is a function of `s` alone. -/
theorem cappedEndCutoff_comp_cappedEndChart (c : ℝ) (e : Bool) (a b : ℝ) :
    cappedEndCutoff c e a b ∘ cappedEndChart c e =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  cases e
  · rw [cappedEndCutoff_false]
    exact recenteredCutoff_comp_cappedEndChart c a b
  · rw [cappedEndCutoff_true, cappedEndChart_true]
    exact gluingCutoff_comp_positiveEndChart one a b

/-- Off the image of the neck `[a, b] × [0, 1)`, `a ≥ 0`, under the chart of its end, the cutoff
of each end has derivative zero on the capped surface. -/
theorem fderiv_cappedEndCutoff_eq_zero_of_notMem_image (e : Bool) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) {z : ℝ × ℝ} (hz : z ∈ cappedDomain)
    (hz' : z ∉ cappedEndChart c e '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (cappedEndCutoff c e a b) z = 0 := by
  cases e
  · rw [cappedEndCutoff_false]
    exact fderiv_recenteredCutoff_eq_zero_of_notMem_image ha hab hz'
  · rw [cappedEndChart_true] at hz'
    rw [cappedEndCutoff_true]
    exact fderiv_gluingCutoff_eq_zero_of_notMem_image hab
      (ne_endCenter_one_of_mem_cappedDomain hz) hz'

/-- The piece `f η` of a field `η` supported in the capped surface, cut by the cutoff `f` of the
end `e`, is supported there beyond the height `a ≥ 0` of that end. -/
theorem tsupport_cappedEndCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M] (e : Bool)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {η : ℝ × ℝ → M} (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ cappedEndCutoff c e a b z • η z) ⊆
      {z | z ∈ cappedDomain ∧ a ≤ cappedEndCoord c e z} := by
  cases e
  · simp only [cappedEndCutoff_false, cappedEndCoord_false]
    exact tsupport_recenteredCutoff_smul_subset ha hab hηS
  · simp only [cappedEndCutoff_true, cappedEndCoord_true]
    exact tsupport_gluingCutoff_smul_subset hab
      (fun _ ↦ ne_endCenter_one_of_mem_cappedDomain) hηS

/-- The piece `(1 - f) η` of a field `η` supported in the capped surface, cut by the cutoff `f` of
the end `e`, is supported there up to the height `b ≥ 0` of that end. -/
theorem tsupport_one_sub_cappedEndCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M]
    (e : Bool) {a b : ℝ} (hb : 0 ≤ b) (hab : a < b) {η : ℝ × ℝ → M}
    (hηS : tsupport η ⊆ cappedDomain) :
    tsupport (fun z ↦ (1 - cappedEndCutoff c e a b z) • η z) ⊆
      {z | z ∈ cappedDomain ∧ cappedEndCoord c e z ≤ b} := by
  cases e
  · simp only [cappedEndCutoff_false, cappedEndCoord_false]
    exact tsupport_one_sub_recenteredCutoff_smul_subset hb hab hηS
  · simp only [cappedEndCutoff_true, cappedEndCoord_true]
    exact tsupport_one_sub_gluingCutoff_smul_subset hab
      (fun _ ↦ ne_endCenter_one_of_mem_cappedDomain) hηS

/-! ### The core of the capped surface -/

/-- The core `Σ_T` of the capped surface: the annulus `exp (-2πT) / 2 ≤ |w - 1|`,
`|w - c| ≤ 2 exp (2πT)` bounded by the circles `s = T` of the two ends. -/
def cappedCore (c T : ℝ) : Set (ℝ × ℝ) :=
  {z | Real.exp (-(2 * π * T)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - 1‖ ∧
    ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π * T)}

@[simp]
theorem mem_cappedCore {T : ℝ} {z : ℝ × ℝ} :
    z ∈ cappedCore c T ↔ Real.exp (-(2 * π * T)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - 1‖ ∧
      ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π * T) :=
  Iff.rfl

/-- The core `Σ_T` of the capped surface as a set: the annulus `exp (-2πT) / 2 ≤ |w - 1|`,
`|w - c| ≤ 2 exp (2πT)`. -/
theorem cappedCore_eq_setOf (c T : ℝ) :
    cappedCore c T = {z | Real.exp (-(2 * π * T)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - 1‖ ∧
      ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π * T)} :=
  Set.ext fun _ ↦ mem_cappedCore

/-- The core `Σ_T` of the capped surface is compact. -/
theorem isCompact_cappedCore (c T : ℝ) : IsCompact (cappedCore c T) := by
  have hball : IsCompact (Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (c : ℂ) (2 * Real.exp (2 * π * T))) :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall _ _)
  refine hball.of_isClosed_subset ?_ fun z hz ↦ ?_
  · exact (isClosed_le continuous_const (continuous_norm.comp
      (Complex.equivRealProdCLM.symm.continuous.sub continuous_const))).inter
      (isClosed_le (continuous_norm.comp
        (Complex.equivRealProdCLM.symm.continuous.sub continuous_const)) continuous_const)
  · simpa [dist_eq_norm] using hz.2

/-- The core `Σ_T` of the capped surface grows with `T`. -/
theorem cappedCore_mono (c : ℝ) : Monotone (cappedCore c) := fun T T' h z hz ↦
  ⟨le_trans (by gcongr) hz.1, hz.2.trans (by gcongr)⟩

/-- The core `Σ_T` lies in the capped surface. -/
theorem cappedCore_subset (c T : ℝ) : cappedCore c T ⊆ cappedDomain := fun z hz h1 ↦ by
  have := hz.1
  rw [h1, sub_self, norm_zero] at this
  linarith [Real.exp_pos (-(2 * π * T))]

/-- For `T ≥ 0`, a point lies in the core `Σ_T` exactly when it lies in the capped surface and its
coordinate on each end is at most `T`. -/
theorem mem_cappedCore_iff_forall_cappedEndCoord_le {T : ℝ} (hT : 0 ≤ T) {z : ℝ × ℝ} :
    z ∈ cappedCore c T ↔ z ∈ cappedDomain ∧ ∀ e, cappedEndCoord c e z ≤ T := by
  constructor
  · intro hz
    refine ⟨cappedCore_subset c T hz, fun e ↦ ?_⟩
    cases e
    · exact cappedEndCoord_false_le hT hz.2
    · exact (cappedEndCoord_true_le_iff (cappedCore_subset c T hz)).2 hz.1
  rintro ⟨hzU, hle⟩
  refine ⟨(cappedEndCoord_true_le_iff hzU).1 (hle true), ?_⟩
  · rcases eq_or_ne (Complex.equivRealProdCLM.symm z) c with hzc | hzc
    · rw [hzc, sub_self, norm_zero]
      positivity
    · exact not_lt.1 fun h ↦ (not_le.2 ((lt_cappedEndCoord_false_iff hzc).2 h)) (hle false)

/-- The capped surface is covered by the core `Σ_T` and the images of the bands
`(T, ∞) × [0, 1)` under the charts of its two ends. -/
theorem cappedDomain_subset_cappedCore_union_iUnion_image (c T : ℝ) :
    cappedDomain ⊆ cappedCore c T ∪ ⋃ e, cappedEndChart c e '' (Ioi T ×ˢ Ico 0 1) := by
  intro z hz
  by_cases h1 : Real.exp (-(2 * π * T)) / 2 ≤ ‖Complex.equivRealProdCLM.symm z - 1‖
  · by_cases h2 : ‖Complex.equivRealProdCLM.symm z - c‖ ≤ 2 * Real.exp (2 * π * T)
    · exact Or.inl (mem_cappedCore.2 ⟨h1, h2⟩)
    -- Far from `c`, the point lies on the output end.
    refine Or.inr (mem_iUnion.2 ⟨false, ?_⟩)
    set v := z - (c, 0)
    have hv : Complex.equivRealProdCLM.symm v = Complex.equivRealProdCLM.symm z - c :=
      TauCeti.Complex.equivRealProdCLM_symm_sub_prodMk_zero z c
    have hv0 : Complex.equivRealProdCLM.symm v ≠ 0 := by
      rw [hv]
      exact norm_pos_iff.1 ((by positivity : 0 < 2 * Real.exp (2 * π * T)).trans (not_le.1 h2))
    refine ⟨endBandCoord inf v, ⟨?_, (endBandCoord_mem inf v).2⟩, ?_⟩
    · rw [endBandCoord_apply, mem_Ioi, lt_fst_positiveEndCoord_inf_iff hv0, hv]
      exact not_le.1 h2
    · rw [cappedEndChart_false]
      beta_reduce
      rw [positiveEndChart_endBandCoord inf (by rwa [endCenter_inf]), sub_add_cancel]
  -- Close to `1`, the point lies on the input end.
  refine Or.inr (mem_iUnion.2 ⟨true, endBandCoord one z, ⟨?_, (endBandCoord_mem one z).2⟩, ?_⟩)
  · rw [endBandCoord_apply, mem_Ioi, fst_positiveEndCoord, endSign_one, one_mul]
    exact not_le.1 fun h ↦ h1 (by
      rwa [re_endCoord_le_iff (by decide) (by rwa [endCenter_one]), endCenter_one] at h)
  · rw [cappedEndChart_true]
    exact positiveEndChart_endBandCoord one (by rwa [endCenter_one])

/-! ### Covector fields read on the ends -/

/-- The coordinate of each end is bounded above on a compact subset of the capped surface. -/
theorem exists_forall_cappedEndCoord_le {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ cappedDomain) (e : Bool) : ∃ N, ∀ z ∈ K, cappedEndCoord c e z ≤ N := by
  cases e
  · simpa only [cappedEndCoord_false] using exists_forall_fst_positiveEndCoord_inf_sub_le hK
  · obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := cappedEndCoord c true)
      fun z hz ↦ (contDiffAt_cappedEndCoord_true (hKU hz) (n := 0)).continuousAt.continuousWithinAt
    exact ⟨N, fun z hz ↦ (Real.le_norm_self _).trans (hN z hz)⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If `J` is `C¹` along `u` and `u` is `C¹` on the capped surface, a `C¹` covector field with
compact support in the capped surface has integrable `W^{1,2}` energy density in the chart of each
end, read as the pulled-back form, over every half-cylinder `(a, ∞) × [0, 1]`: it vanishes far out
on the end. -/
theorem integrableOn_sobolevDensity_covectorPullback_cappedEndChart
    {J : ℝ × ℝ → V → V →L[ℝ] V} {u : ℝ × ℝ → V}
    (hJ : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 (Function.uncurry J) (z, u z))
    (hu : ∀ z ∈ cappedDomain, ContDiffAt ℝ 1 u z) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ cappedDomain)
    (e : Bool) (a : ℝ) :
    IntegrableOn (sobolevDensity (covectorPullback (cappedEndChart c e) J u η))
      (Ioi a ×ˢ Icc 0 1) := by
  obtain ⟨N, hN⟩ := exists_forall_cappedEndCoord_le (c := c) hηc.isCompact hηU e
  refine integrableOn_sobolevDensity_of_eventuallyEq_zero
    (continuous_sobolevDensity
      (contDiff_covectorPullback (contDiff_cappedEndChart e) hJ hu hη hηU)) (N := N)
    (fun ζ hζN ↦ ?_) a
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hζN] with ζ' hζ'
  have h₀ : η (cappedEndChart c e ζ') = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have := hN _ h
    rw [cappedEndCoord_cappedEndChart] at this
    linarith
  simp [covectorPullback_apply, h₀]

end TauCeti.Floer
