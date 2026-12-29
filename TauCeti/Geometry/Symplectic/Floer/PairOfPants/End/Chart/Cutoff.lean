/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smooth truncation and neck cutoffs on the pair of pants

The energy identity on the pair of pants `S = ℂ ∖ {0, 1}`, for both symplectic vector space
targets (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity`) and manifold targets
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold`), avoids Stokes' theorem
on the non-rectangular core of `S` by testing the exterior derivative identity against the smooth
cutoff

`χ_T(z) = ∏_q (1 - β(±s_q(z) - T))`,

extended by `0` at the punctures `0` and `1` (`TauCeti.Floer.truncationCutoff`). Here `β` is the
smooth transition function `Real.smoothTransition` and `±s_q(z)` is the signed longitudinal
coordinate of `z` on the end `q`. For each `T : ℝ`, `χ_T` is smooth and compactly supported inside
`S`. It vanishes off the compact truncation `S_{T + 1}` and takes values in `[0, 1]`.
It increases with `T` and tends pointwise to `1` on `S` as `T → ∞`.

Testing a directional derivative `fderiv ℝ F z v` of a `C¹` function `F` on `S` against `χ_T`
integrates by parts on the plane to `-∫ dχ_T(v) F`
(`TauCeti.Floer.integral_truncationCutoff_mul_fderiv`). For `T ≥ 1/2`, the derivative `dχ_T` is
zero outside the union of the three end-strip images `endChart q '' endStrip q`
(`TauCeti.Floer.fderiv_truncationCutoff_eq_zero`), and on each end `q` (for `T ≥ 0` and `±s ≥ 0`)
the two-form `dχ_T ∧ (a ds + b dt)` pulled back along the end chart with its Jacobian becomes
`-±β'(±s - T)` times `(a ds + b dt)(dφ_q(∂_t))`
(`TauCeti.Floer.abs_det_mul_fderiv_truncationCutoff_wedge_endChart`). Letting `T → ∞`, integrals
against `χ_T` converge by dominated convergence for integrable functions
(`TauCeti.Floer.tendsto_integral_truncationCutoff_mul`), and along heights `n + c` (`n : ℕ`) by
monotone convergence for almost-everywhere nonnegative functions `e` such that each truncated
product `truncationCutoff (n + c) * e` is integrable
(`TauCeti.Floer.tendsto_ofReal_integral_truncationCutoff_mul`).

Pre-gluing at an end `q` cuts covector fields along a neck `[a, b]` of that end with the cutoff
`ψ((±s_q - a) / (b - a))` (`TauCeti.Floer.gluingCutoff`). Away from the center of the end it is
smooth, has derivative zero off the image of the neck under the positive end chart, and is a
function of `s` alone in that chart; the two pieces `f η` and `(1 - f) η` of a field `η` supported
in a set avoiding the center are supported beyond the height `a` and up to the height `b`.

## Main definitions

* `TauCeti.Floer.truncationCutoffFactor`: the single-end factor used in plumbing and truncation.
* `TauCeti.Floer.truncationCutoff`: the smooth cutoff `χ_T` truncating the pair of pants at height
  `T` on each end.
* `TauCeti.Floer.gluingCutoff`: the cutoff of one end rising on a neck `[a, b]`.

## Main results

* `TauCeti.Floer.truncationCutoffFactor_eq_one_of_le`,
  `TauCeti.Floer.truncationCutoffFactor_eq_zero_of_le`: evaluate a single factor on either
  side of its transition interval. On the strict sides it is locally constant away from the
  end center (`TauCeti.Floer.truncationCutoffFactor_eventuallyEq_one`,
  `TauCeti.Floer.truncationCutoffFactor_eventuallyEq_zero`).
* `TauCeti.Floer.truncationCutoffFactor_smul_eventuallyEq`,
  `TauCeti.Floer.contDiffOn_truncationCutoffFactor_smul`: a map cut off along one end is unchanged
  below the cutoff, and is `C^n` on the whole pair of pants if the map is so below a height beyond
  the cutoff.
* `TauCeti.Floer.hasCompactSupport_truncationCutoff`, `TauCeti.Floer.contDiff_truncationCutoff`,
  `TauCeti.Floer.mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff`,
  `TauCeti.Floer.truncationCutoff_mem_Icc`,
  `TauCeti.Floer.tendsto_truncationCutoff`: regularity, support, bounds, and pointwise limit of
  `χ_T`.
* `TauCeti.Floer.truncationCutoff_eq_prod`, `TauCeti.Floer.truncationCutoff_eq_one_of_forall_le`,
  and `TauCeti.Floer.truncationCutoff_endChart`: evaluation inside the sphere, on its compact
  core, and in cylindrical coordinates; near a point below the height `T` on every end it is `1`
  (`TauCeti.Floer.truncationCutoff_eventuallyEq_one_of_forall_lt`), and near a point of an end
  beyond the height `0` it is `1 - β(s - T)` in the positive end chart
  (`TauCeti.Floer.truncationCutoff_comp_positiveEndChart_eventuallyEq`).
* `TauCeti.Floer.integrable_truncationCutoff_mul`,
  `TauCeti.Floer.integrable_truncationCutoff_mul_fderiv`,
  `TauCeti.Floer.integrable_fderiv_truncationCutoff_mul`,
  `TauCeti.Floer.integral_truncationCutoff_mul_fderiv`: integrability and integration by parts
  against `χ_T`.
* `TauCeti.Floer.abs_det_mul_fderiv_truncationCutoff_wedge_endChart`,
  `TauCeti.Floer.fderiv_truncationCutoff_eq_zero`: end-chart pullback of
  boundary terms.
* `TauCeti.Floer.tendsto_integral_truncationCutoff_mul`,
  `TauCeti.Floer.norm_integral_truncationCutoff_mul_le`,
  `TauCeti.Floer.tendsto_ofReal_integral_truncationCutoff_mul`: dominated convergence, `L¹` bound,
  and monotone convergence for integrals weighted by `χ_T`.
* `TauCeti.Floer.contDiffAt_gluingCutoff`,
  `TauCeti.Floer.fderiv_gluingCutoff_eq_zero_of_notMem_image`,
  `TauCeti.Floer.gluingCutoff_comp_positiveEndChart`,
  `TauCeti.Floer.tsupport_gluingCutoff_smul_subset`,
  `TauCeti.Floer.tsupport_one_sub_gluingCutoff_smul_subset`: regularity, derivative, end-chart
  reading and support of the pieces for the cutoff along a neck.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.Floer

/-- The cutoff `1 - β(±s_r - R)` along the end `r`, in real coordinates: it is `1` where the signed
longitudinal coordinate `±s_r` is at most `R` and `0` where it is at least `R + 1`. -/
noncomputable def truncationCutoffFactor (r : Puncture) (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  1 - smoothTransition ((positiveEndCoord r z).1 - R)

/-- Evaluate the truncation factor at the signed longitudinal coordinate of an end. -/
theorem truncationCutoffFactor_apply (r : Puncture) (R : ℝ) (z : ℝ × ℝ) :
    truncationCutoffFactor r R z = 1 - smoothTransition ((positiveEndCoord r z).1 - R) := (rfl)

/-- The factor is one up to height `R`, including the boundary. -/
theorem truncationCutoffFactor_eq_one_of_le {r : Puncture} {R : ℝ} {z : ℝ × ℝ}
    (h : (positiveEndCoord r z).1 ≤ R) : truncationCutoffFactor r R z = 1 := by
  rw [truncationCutoffFactor_apply, smoothTransition.zero_of_nonpos (sub_nonpos.2 h), sub_zero]

/-- The factor is zero from height `R + 1` onward, including the boundary. -/
theorem truncationCutoffFactor_eq_zero_of_le {r : Puncture} {R : ℝ} {z : ℝ × ℝ}
    (h : R + 1 ≤ (positiveEndCoord r z).1) : truncationCutoffFactor r R z = 0 := by
  rw [truncationCutoffFactor_apply, smoothTransition.one_of_one_le (by linarith), sub_self]

/-- Near a point at which `±s_r < R`, the cutoff is `1`. -/
theorem truncationCutoffFactor_eventuallyEq_one {r : Puncture} {R : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ r.endCenter)
    (h : (positiveEndCoord r z).1 < R) :
    truncationCutoffFactor r R =ᶠ[𝓝 z] fun _ ↦ 1 := by
  filter_upwards [(contDiffAt_fst_positiveEndCoord r hz (n := 0)).continuousAt.eventually
    (gt_mem_nhds h)] with z' hz'
  exact truncationCutoffFactor_eq_one_of_le hz'.le

/-- Near a point at which `±s_r > R + 1`, the cutoff is `0`. -/
theorem truncationCutoffFactor_eventuallyEq_zero {r : Puncture} {R : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ r.endCenter)
    (h : R + 1 < (positiveEndCoord r z).1) :
    truncationCutoffFactor r R =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [(contDiffAt_fst_positiveEndCoord r hz (n := 0)).continuousAt.eventually
    (lt_mem_nhds h)] with z' hz'
  exact truncationCutoffFactor_eq_zero_of_le hz'.le

/-- The single-end cutoff is smooth away from the center of the end. -/
theorem contDiffAt_truncationCutoffFactor {r : Puncture} {R : ℝ} {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ r.endCenter) {n : ℕ∞} :
    ContDiffAt ℝ n (truncationCutoffFactor r R) z :=
  contDiffAt_const.sub (smoothTransition.contDiffAt.comp z
    ((contDiffAt_fst_positiveEndCoord r hz).sub contDiffAt_const))

/-- Below the height `R` of the end `r`, multiplying by the cutoff at the height `R` does not change
a map near the point. -/
theorem truncationCutoffFactor_smul_eventuallyEq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {r : Puncture} {R : ℝ} (f : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ r.endCenter) (h : (positiveEndCoord r z).1 < R) :
    (fun z ↦ truncationCutoffFactor r R z • f z) =ᶠ[𝓝 z] f := by
  filter_upwards [truncationCutoffFactor_eventuallyEq_one hz h] with z' hz'
  rw [hz', one_smul]

/-- A map which is `C^n` on the part of the pair of pants below a height `b > R + 1` of the end `r`
is `C^n` on the whole pair of pants once it is multiplied by the cutoff at the height `R`. -/
theorem contDiffOn_truncationCutoffFactor_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : Puncture} {R b : ℝ} (hRb : R + 1 < b) {n : ℕ∞} {f : ℝ × ℝ → V}
    (hf : ContDiffOn ℝ n f
      (thricePuncturedSphereReal ∩ (fun z ↦ (positiveEndCoord r z).1) ⁻¹' Iio b)) :
    ContDiffOn ℝ n (fun z ↦ truncationCutoffFactor r R z • f z) thricePuncturedSphereReal :=
  contDiffOn_smul_of_eventuallyEq_zero (isOpen_fst_positiveEndCoord_lt r b)
    (fun _ hz ↦ contDiffAt_truncationCutoffFactor
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)) hf fun _ hz hzb ↦
    truncationCutoffFactor_eventuallyEq_zero
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) r)
      (hRb.trans_le (not_lt.1 fun h ↦ hzb ⟨hz, h⟩))

/-- The cutoff truncating the pair of pants at height `T` on each end: the product over the three
ends of `1 - β(±s_q - T)`, and `0` at the punctures `0` and `1`. -/
noncomputable def truncationCutoff (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  if Complex.equivRealProdCLM.symm z = 0 ∨ Complex.equivRealProdCLM.symm z = 1 then 0
  else ∏ q, truncationCutoffFactor q T z

/-- On the punctured sphere the truncation cutoff is the product of the three end cutoffs. -/
theorem truncationCutoff_eq_prod {T : ℝ} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    truncationCutoff T z = ∏ q, truncationCutoffFactor q T z :=
  ite_eq_right (not_or.2 (mem_thricePuncturedSphereReal_iff.1 hz))

/-- The cutoff vanishes at the puncture at the origin. -/
@[simp] theorem truncationCutoff_zero (T : ℝ) : truncationCutoff T 0 = 0 := by
  simp [truncationCutoff]

/-- The cutoff vanishes at the puncture corresponding to the complex number one. -/
@[simp] theorem truncationCutoff_one_zero (T : ℝ) : truncationCutoff T (1, 0) = 0 := by
  simp [truncationCutoff, Complex.equivRealProdCLM_symm_apply]

/-- Where every end height is at most `T`, the cutoff on the punctured sphere is one. -/
theorem truncationCutoff_eq_one_of_forall_le {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hT : ∀ q, (positiveEndCoord q z).1 ≤ T) :
    truncationCutoff T z = 1 := by
  rw [truncationCutoff_eq_prod hz]
  exact Finset.prod_eq_one fun q _ ↦ truncationCutoffFactor_eq_one_of_le (hT q)

/-- The cutoff at height `T` vanishes off the compact truncation `S_{T + 1}`. -/
theorem truncationCutoff_eq_zero_of_notMem {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' ThricePuncturedSphere.truncation (T + 1)) :
    truncationCutoff T z = 0 := by
  rw [truncationCutoff]
  split_ifs with h
  · rfl
  · obtain ⟨q, hq⟩ : ∃ q, T + 1 < (positiveEndCoord q z).1 := by
      by_contra! h'
      exact hz (mem_preimage_truncation_iff.2
        ⟨mem_thricePuncturedSphereReal_iff.2 (not_or.1 h), h'⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (truncationCutoffFactor_eq_zero_of_le hq.le)

/-- The cutoff vanishes near the punctures `0` and `1`. -/
private theorem truncationCutoff_eventuallyEq_zero (T : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z = 0 ∨ Complex.equivRealProdCLM.symm z = 1) :
    truncationCutoff T =ᶠ[𝓝 z] 0 := by
  have hz' : z ∉ Complex.equivRealProdCLM.symm ⁻¹' ThricePuncturedSphere.truncation (T + 1) :=
    ThricePuncturedSphere.notMem_truncation_of_eq_zero_or_eq_one hz _
  filter_upwards [(isCompact_preimage_truncation (T + 1)).isClosed.isOpen_compl.mem_nhds hz']
    with z' hz' using truncationCutoff_eq_zero_of_notMem hz'

/-- The cutoff at height `T` has compact support. -/
theorem hasCompactSupport_truncationCutoff (T : ℝ) : HasCompactSupport (truncationCutoff T) :=
  HasCompactSupport.intro (isCompact_preimage_truncation (T + 1))
    fun _ hz ↦ truncationCutoff_eq_zero_of_notMem hz

/-- On the thrice-punctured sphere the cutoff is given by its product formula nearby. -/
private theorem truncationCutoff_eventuallyEq_prod (T : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    truncationCutoff T =ᶠ[𝓝 z]
      fun z' ↦ ∏ q, truncationCutoffFactor q T z' := by
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz] with z' hz'
  exact truncationCutoff_eq_prod hz'

/-- The cutoff at height `T` is smooth on the plane. -/
theorem contDiff_truncationCutoff (T : ℝ) {n : ℕ∞} : ContDiff ℝ n (truncationCutoff T) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : Complex.equivRealProdCLM.symm z = 0 ∨ Complex.equivRealProdCLM.symm z = 1
  · exact contDiffAt_const.congr_of_eventuallyEq (truncationCutoff_eventuallyEq_zero T hz)
  · have hz' := not_or.1 hz
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (truncationCutoff_eventuallyEq_prod T (mem_thricePuncturedSphereReal_iff.2 hz'))
    exact contDiffAt_prod fun q _ ↦ contDiffAt_truncationCutoffFactor (ne_endCenter hz' q)

/-- The support of the cutoff stays away from the punctures. -/
theorem mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ tsupport (truncationCutoff T)) : z ∈ thricePuncturedSphereReal := by
  by_contra h
  rw [mem_thricePuncturedSphereReal_iff, not_and_or, not_not, not_not] at h
  exact (notMem_tsupport_iff_eventuallyEq.2 (truncationCutoff_eventuallyEq_zero T h)) hz

/-- The cutoff takes values in `[0, 1]`. -/
theorem truncationCutoff_mem_Icc (T : ℝ) (z : ℝ × ℝ) : truncationCutoff T z ∈ Icc 0 1 := by
  rw [truncationCutoff]
  split_ifs
  · simp
  · exact ⟨Finset.prod_nonneg fun q _ ↦ sub_nonneg.2 (smoothTransition.le_one _),
      Finset.prod_le_one₀ (fun q _ ↦ sub_nonneg.2 (smoothTransition.le_one _))
        fun q _ ↦ sub_le_self _ (smoothTransition.nonneg _)⟩

/-- As the height tends to infinity, the cutoff tends to `1` on the thrice-punctured sphere. -/
theorem tendsto_truncationCutoff {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    Tendsto (fun T ↦ truncationCutoff T z) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_all.2 fun q ↦ eventually_ge_atTop ((positiveEndCoord q z).1)] with T hT
  exact (truncationCutoff_eq_one_of_forall_le hz hT).symm

/-- Along the end `q`, where `±s ≥ 0`, the cutoff at height `T ≥ 0` is `1 - β(±s - T)`. -/
theorem truncationCutoff_endChart {T : ℝ} (hT : 0 ≤ T) {q : Puncture} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ q.endSign * ζ.1) :
    truncationCutoff T (endChart q ζ) = 1 - smoothTransition (q.endSign * ζ.1 - T) := by
  rw [truncationCutoff_eq_prod (endChart_mem_thricePuncturedSphereReal hζ), Finset.prod_eq_single q]
  · rw [truncationCutoffFactor_apply, fst_positiveEndCoord_endChart]
  · intro r _ hr
    exact truncationCutoffFactor_eq_one_of_le
      ((fst_positiveEndCoord_endChart_nonpos_of_ne hr hζ).trans hT)
  · simp

/-- Below the height `T` on every end, the truncation cutoff is `1` near the point. -/
theorem truncationCutoff_eventuallyEq_one_of_forall_lt {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (h : ∀ q, (positiveEndCoord q z).1 < T) :
    truncationCutoff T =ᶠ[𝓝 z] fun _ ↦ 1 := by
  have hz' := mem_thricePuncturedSphereReal_iff.1 hz
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz, eventually_all.2 fun q ↦
    (contDiffAt_fst_positiveEndCoord q (ne_endCenter hz' q) (n := 0)).continuousAt.eventually
      (gt_mem_nhds (h q))] with w hw hwT
  exact truncationCutoff_eq_one_of_forall_le hw fun q ↦ (hwT q).le

/-- Near a point of the end `q` beyond the height `0`, the truncation cutoff at a height `T ≥ 0`
read in the positive end chart of `q` is `1 - β(s - T)`. -/
theorem truncationCutoff_comp_positiveEndChart_eventuallyEq {q : Puncture} {ζ : ℝ × ℝ}
    (hζ : 0 < ζ.1) {T : ℝ} (hT : 0 ≤ T) :
    truncationCutoff T ∘ positiveEndChart q =ᶠ[𝓝 ζ]
      fun ζ' ↦ 1 - smoothTransition (ζ'.1 - T) := by
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hζ)] with ζ' hζ'
  rw [Function.comp_apply, positiveEndChart_apply, truncationCutoff_endChart hT
    (by simpa using hζ'.le)]
  simp

/-- The cutoff increases with the height. -/
theorem truncationCutoff_le_truncationCutoff {T T' : ℝ} (h : T ≤ T') (z : ℝ × ℝ) :
    truncationCutoff T z ≤ truncationCutoff T' z := by
  rw [truncationCutoff, truncationCutoff]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_le_prod₀ (fun q _ ↦ sub_nonneg.2 (smoothTransition.le_one _))
      fun q _ ↦ sub_le_sub_left (smoothTransition.monotone (by linarith)) 1

/-- A locally integrable density on the punctured sphere becomes integrable when cut off. -/
theorem integrable_truncationCutoff_mul (T : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : LocallyIntegrableOn F thricePuncturedSphereReal volume) :
    Integrable fun z ↦ truncationCutoff T z * F z :=
  hF.integrable_smul_left_of_hasCompactSupport
    (contDiff_truncationCutoff T (n := 0)).continuous.continuousOn
    (hasCompactSupport_truncationCutoff T) fun _ hz ↦
      mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff hz

/-- Cutting off a density continuous on the punctured sphere gives an integrable product. -/
theorem integrable_truncationCutoff_mul_of_continuousOn (T : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F thricePuncturedSphereReal) :
    Integrable fun z ↦ truncationCutoff T z * F z :=
  integrable_truncationCutoff_mul T (hF.locallyIntegrableOn
    isOpen_thricePuncturedSphereReal.measurableSet)

/-- The directional derivative of the cutoff times a locally integrable density is integrable. -/
theorem integrable_fderiv_truncationCutoff_mul (T : ℝ) (v : ℝ × ℝ) {F : ℝ × ℝ → ℝ}
    (hF : LocallyIntegrableOn F thricePuncturedSphereReal volume) :
    Integrable fun z ↦ fderiv ℝ (truncationCutoff T) z v * F z :=
  hF.integrable_smul_left_of_hasCompactSupport
    (((contDiff_truncationCutoff T (n := 1)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn
    ((hasCompactSupport_truncationCutoff T).fderiv_apply (𝕜 := ℝ) v) fun _ hz ↦
      mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff
        (tsupport_fderiv_apply_subset ℝ v hz)

/-- A cutoff derivative times a density continuous on the punctured sphere is integrable. -/
theorem integrable_fderiv_truncationCutoff_mul_of_continuousOn (T : ℝ) (v : ℝ × ℝ)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F thricePuncturedSphereReal) :
    Integrable fun z ↦ fderiv ℝ (truncationCutoff T) z v * F z :=
  integrable_fderiv_truncationCutoff_mul T v (hF.locallyIntegrableOn
    isOpen_thricePuncturedSphereReal.measurableSet)

/-- The cutoff times a directional derivative of a `C¹` function on the sphere is integrable. -/
theorem integrable_truncationCutoff_mul_fderiv (T : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F thricePuncturedSphereReal) (v : ℝ × ℝ) :
    Integrable fun z ↦ truncationCutoff T z * fderiv ℝ F z v :=
  integrable_truncationCutoff_mul_of_continuousOn T ((hF.continuousOn_fderiv_of_isOpen
    isOpen_thricePuncturedSphereReal le_rfl).clm_apply continuousOn_const)

/-- **Integration by parts against the cutoff.** For a function `F` which is `C¹` on the
thrice-punctured sphere, the derivative of `F` in a direction `v`, weighted by the cutoff at
height `T`, integrates to minus the integral of `F` against the derivative of the cutoff. -/
theorem integral_truncationCutoff_mul_fderiv (T : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F thricePuncturedSphereReal) (v : ℝ × ℝ) :
    ∫ z, truncationCutoff T z * fderiv ℝ F z v =
      -∫ z, fderiv ℝ (truncationCutoff T) z v * F z := by
  -- Lebesgue measure on `ℝ × ℝ` is the product measure, an additive Haar measure.
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hχS : tsupport (truncationCutoff T) ⊆ thricePuncturedSphereReal := fun z hz ↦
    mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff hz
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_fderiv_truncationCutoff_mul_of_continuousOn T v hF.continuousOn)
    (integrable_truncationCutoff_mul_fderiv T hF v)
    (integrable_truncationCutoff_mul_of_continuousOn T hF.continuousOn)
    (fun z _ ↦ (contDiff_truncationCutoff T (n := 1)).differentiable one_ne_zero z)
    (fun z hz ↦ (hF.differentiableOn one_ne_zero z (hχS hz)).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hχS hz)))

/-- The derivative vanishes at the punctures and where every end height is at most `T`. -/
private theorem fderiv_truncationCutoff_eq_zero_of_forall_le {T : ℝ} {z : ℝ × ℝ}
    (hT : z ∈ thricePuncturedSphereReal → ∀ q, (positiveEndCoord q z).1 ≤ T) :
    fderiv ℝ (truncationCutoff T) z = 0 := by
  by_cases hz : z ∈ thricePuncturedSphereReal
  · apply IsLocalMax.fderiv_eq_zero
    exact Eventually.of_forall fun y ↦ (truncationCutoff_mem_Icc T y).2.trans_eq
      (truncationCutoff_eq_one_of_forall_le hz (hT hz)).symm
  · simp only [mem_thricePuncturedSphereReal_iff, not_and_or, not_not] at hz
    rw [(truncationCutoff_eventuallyEq_zero T hz).fderiv_eq]
    simp

/-- Along the end `q`, where `±s ≥ 0`, the derivative of the cutoff at height `T ≥ 0`, composed with
the Jacobian of the end chart, is `-β'(±s - T) (±1)` times the longitudinal coordinate. -/
private theorem fderiv_truncationCutoff_endChart_apply {T : ℝ} (hT : 0 ≤ T) {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 0 ≤ q.endSign * ζ.1) (v : ℝ × ℝ) :
    fderiv ℝ (truncationCutoff T) (endChart q ζ) (fderiv ℝ (endChart q) ζ v) =
      -(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign) * v.1 := by
  rcases hζ.eq_or_lt with hζ₀ | hζ'
  · have hle (r : Puncture) : (positiveEndCoord r (endChart q ζ)).1 ≤ T := by
      by_cases hr : r = q
      · subst hr; rw [fst_positiveEndCoord_endChart]; linarith
      · linarith [fst_positiveEndCoord_endChart_nonpos_of_ne hr hζ]
    rw [fderiv_truncationCutoff_eq_zero_of_forall_le (fun _ ↦ hle),
      smoothTransition.deriv_of_nonpos (by linarith)]
    simp
  · have hφ : DifferentiableAt ℝ (endChart q) ζ := (hasFDerivAt_endChart q ζ).differentiableAt
    -- In end coordinates the cutoff is `1 - β(±s - T)`, a function of `s` alone.
    set g : ℝ → ℝ := fun s ↦ 1 - smoothTransition (q.endSign * s - T)
    have hg : HasDerivAt g (-(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign)) ζ.1 := by
      have h := (((hasDerivAt_id ζ.1).const_mul q.endSign).sub_const T).smoothTransition
      simpa using h.const_sub 1
    have hloc : truncationCutoff T ∘ endChart q =ᶠ[𝓝 ζ] g ∘ Prod.fst := by
      have hopen : IsOpen {ζ' : ℝ × ℝ | 0 < q.endSign * ζ'.1} :=
        isOpen_lt continuous_const (continuous_const.mul continuous_fst)
      filter_upwards [hopen.mem_nhds hζ'] with ζ' hζ'
      exact truncationCutoff_endChart hT hζ'.le
    have hcomp := fderiv_comp ζ
      ((contDiff_truncationCutoff T (n := 1)).differentiable one_ne_zero _) hφ
    have h₁ := congrArg (· v) hcomp
    rw [hloc.fderiv_eq, ((hg.hasFDerivAt.comp ζ (hasFDerivAt_fst)).fderiv)] at h₁
    simpa [mul_comm] using h₁.symm

/-- **A wedge with the derivative of the cutoff in end coordinates.** On the end `q`, where
`±s ≥ 0`, the two-form `dχ ∧ (a ds + b dt)` for the cutoff `χ` at height `T ≥ 0` and constants
`a`, `b`, transported to the coordinates of the end with its Jacobian, is `-±β'(±s - T)` times the
value of `a ds + b dt` on the image `dφ_q(∂_t)` of the angular direction. -/
theorem abs_det_mul_fderiv_truncationCutoff_wedge_endChart {T : ℝ} (hT : 0 ≤ T) {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 0 ≤ q.endSign * ζ.1) (a b : ℝ) :
    |(fderiv ℝ (endChart q) ζ).det| *
        (fderiv ℝ (truncationCutoff T) (endChart q ζ) stdComplexLineReal * b -
          fderiv ℝ (truncationCutoff T) (endChart q ζ) stdComplexLineImag * a) =
      -(q.endSign * deriv smoothTransition (q.endSign * ζ.1 - T) *
        ((fderiv ℝ (endChart q) ζ stdComplexLineImag).1 * a +
          (fderiv ℝ (endChart q) ζ stdComplexLineImag).2 * b)) := by
  set L := fderiv ℝ (endChart q) ζ
  set κ := fderiv ℝ (truncationCutoff T) (endChart q ζ)
  have hκ (v : ℝ × ℝ) :
      κ (L v) = -(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign) * v.1 :=
    fderiv_truncationCutoff_endChart_apply hT hζ v
  -- The Jacobian times `dχ ∧ α` is the wedge of the pullbacks of `dχ` and `α` along `dφ`.
  have hwedge : L.det * (κ stdComplexLineReal * b - κ stdComplexLineImag * a) =
      κ (L stdComplexLineReal) * ((L stdComplexLineImag).1 * a + (L stdComplexLineImag).2 * b) -
        κ (L stdComplexLineImag) *
          ((L stdComplexLineReal).1 * a + (L stdComplexLineReal).2 * b) := by
    have h := LinearMap.det_mul_wedge_finTwoProd (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (κ : ℝ × ℝ →ₗ[ℝ] ℝ)
      (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, smul_eq_mul, ContinuousLinearMap.coe_coe] at h
    rw [ContinuousLinearMap.det, stdComplexLineReal_eq, stdComplexLineImag_eq]
    linear_combination h
  rw [abs_of_nonneg (det_fderiv_endChart_nonneg q ζ), hwedge, hκ, hκ]
  simp only [stdComplexLineReal_fst, stdComplexLineImag_fst, mul_zero, zero_mul, sub_zero,
    mul_one]
  ring

/-- Away from the three end strips, the derivative of the cutoff at height `T ≥ 1/2` vanishes. -/
theorem fderiv_truncationCutoff_eq_zero {T : ℝ} (hT : 1 / 2 ≤ T) {z : ℝ × ℝ}
    (hz : z ∉ ⋃ q, endChart q '' endStrip q) : fderiv ℝ (truncationCutoff T) z = 0 := by
  refine fderiv_truncationCutoff_eq_zero_of_forall_le fun hzS q ↦ ?_
  by_contra h
  rw [not_le] at h
  exact hz (mem_iUnion.2 ⟨q, mem_image_endChart hzS (by linarith)⟩)

/-- As the height tends to infinity, the integrals of an integrable function against the cutoffs
tend to its integral, by dominated convergence. -/
theorem tendsto_integral_truncationCutoff_mul {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun T ↦ ∫ z, truncationCutoff T z * f z) atTop (𝓝 (∫ z, f z)) := by
  -- On the full-measure punctured sphere, the cutoff tends to one at every point.
  have hS := isOpen_thricePuncturedSphereReal.measurableSet
  have hlim := tendsto_integral_mul_of_bounded_cutoff
    ((integrableOn_iff_comap_subtypeVal hS).1 hf.integrableOn)
    (χ := fun T (z : thricePuncturedSphereReal) ↦ truncationCutoff T z)
    (fun T ↦ ((contDiff_truncationCutoff T (n := 0)).continuous.comp
      continuous_subtypeVal).aestronglyMeasurable)
    (fun T z ↦ (abs_of_nonneg (truncationCutoff_mem_Icc T z).1).trans_le
      (truncationCutoff_mem_Icc T z).2)
    (fun z ↦ tendsto_truncationCutoff z.property)
  have hIntegral (g : ℝ × ℝ → ℝ) :
      ∫ z : thricePuncturedSphereReal, g z ∂volume.comap Subtype.val = ∫ z, g z := by
    rw [integral_subtype_comap hS,
      Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal]
  rw [← hIntegral f]
  exact hlim.congr fun T ↦ hIntegral (fun z ↦ truncationCutoff T z * f z)

/-- The integral of an integrable function against a cutoff is bounded in norm by its `L¹` norm. -/
theorem norm_integral_truncationCutoff_mul_le {f : ℝ × ℝ → ℝ} (hf : Integrable f) (T : ℝ) :
    ‖∫ z, truncationCutoff T z * f z‖ ≤ ∫ z, ‖f z‖ :=
  norm_integral_le_of_norm_le hf.norm <| Eventually.of_forall fun z ↦ by
    rw [norm_mul, Real.norm_of_nonneg (truncationCutoff_mem_Icc T z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (truncationCutoff_mem_Icc T z).2

/-- Monotone convergence of the truncated integrals at heights `n + c` of an almost-everywhere
nonnegative function `e`, assuming each truncated product
`fun z ↦ truncationCutoff (n + c) z * e z` is integrable. -/
theorem tendsto_ofReal_integral_truncationCutoff_mul {e : ℝ × ℝ → ℝ} (c : ℝ)
    (he : ∀ᵐ z ∂volume, 0 ≤ e z)
    (hχe : ∀ n : ℕ, Integrable fun z ↦ truncationCutoff (n + c) z * e z) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ z, truncationCutoff (n + c) z * e z)) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (e z))) := by
  have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hχe₀ (n : ℕ) : ∀ᵐ z ∂volume, 0 ≤ truncationCutoff (n + c) z * e z :=
    he.mono fun z hz ↦ mul_nonneg (truncationCutoff_mem_Icc _ z).1 hz
  simp only [fun n ↦ ofReal_integral_eq_lintegral_ofReal (hχe n) (hχe₀ n)]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hχe n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_ ?_
  · filter_upwards [he] with z hz m n hmn
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (truncationCutoff_le_truncationCutoff (by gcongr) z) hz)
  · filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
    have h := (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_truncationCutoff hz).comp hT).mul_const (e z))
    rwa [one_mul] at h

/-! ### The cutoff along a neck of one end -/

/-- The cutoff `ψ((±s - a) / (b - a))` of the end `q` along the neck `[a, b]`, for the smooth
transition function `ψ` and the signed longitudinal coordinate `±s` of the end: it is `0` where
`±s ≤ a` and `1` where `±s ≥ b`. -/
noncomputable def gluingCutoff (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  smoothTransition (((positiveEndCoord q z).1 - a) / (b - a))

theorem gluingCutoff_apply (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) :
    gluingCutoff q a b z = smoothTransition (((positiveEndCoord q z).1 - a) / (b - a)) := (rfl)

/-- Away from the center of the end, the derivative of the cutoff is that of the smooth transition
function times the derivative of `±s / (b - a)`. -/
theorem hasFDerivAt_gluingCutoff (q : Puncture) (a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    HasFDerivAt (gluingCutoff q a b)
      (deriv smoothTransition (((positiveEndCoord q z).1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z := by
  have hs : HasFDerivAt (fun w ↦ (positiveEndCoord q w).1)
      (fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z :=
    ((contDiffAt_fst_positiveEndCoord q hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [gluingCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

/-- The cutoff is smooth away from the center of the end. -/
theorem contDiffAt_gluingCutoff (q : Puncture) (a b : ℝ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) {n : ℕ∞} :
    ContDiffAt ℝ n (gluingCutoff q a b) z :=
  smoothTransition.contDiff.contDiffAt.comp z
    (((contDiffAt_fst_positiveEndCoord q hz).sub contDiffAt_const).div_const _)

/-- The cutoff is smooth on every set avoiding the center of the end. -/
theorem contDiffOn_gluingCutoff (q : Puncture) (a b : ℝ) {S : Set (ℝ × ℝ)}
    (hS : ∀ z ∈ S, Complex.equivRealProdCLM.symm z ≠ q.endCenter) {n : ℕ∞} :
    ContDiffOn ℝ n (gluingCutoff q a b) S := fun z hz ↦
  (contDiffAt_gluingCutoff q a b (hS z hz)).contDiffWithinAt

theorem gluingCutoff_mem_Icc (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) :
    gluingCutoff q a b z ∈ Icc 0 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : (positiveEndCoord q z).1 ≤ a) : gluingCutoff q a b z = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem gluingCutoff_eq_one {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : b ≤ (positiveEndCoord q z).1) : gluingCutoff q a b z = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- Off the neck `a < ±s < b` of the end `q`, away from its center, the cutoff has derivative
zero. -/
theorem fderiv_gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : (positiveEndCoord q z).1 ∉ Ioo a b) : fderiv ℝ (gluingCutoff q a b) z = 0 := by
  rw [(hasFDerivAt_gluingCutoff q a b hz).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a)), zero_smul]

/-- Off the image of the neck `[a, b] × [0, 1)` under the positive end chart of `q`, away from the
center of the end, the cutoff has derivative zero. -/
theorem fderiv_gluingCutoff_eq_zero_of_notMem_image {q : Puncture} {a b : ℝ} (hab : a < b)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (hz' : z ∉ positiveEndChart q '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (gluingCutoff q a b) z = 0 :=
  fderiv_gluingCutoff_eq_zero hab hz fun h ↦ hz'
    ⟨endBandCoord q z, ⟨by rw [endBandCoord_apply]; exact ⟨h.1.le, h.2.le⟩,
      (endBandCoord_mem q z).2⟩, positiveEndChart_endBandCoord q hz⟩

/-- The cutoff read in the positive end chart of `q` is a function of `s` alone. -/
theorem gluingCutoff_comp_positiveEndChart (q : Puncture) (a b : ℝ) :
    gluingCutoff q a b ∘ positiveEndChart q =
      fun ζ ↦ smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  simp [gluingCutoff, fst_positiveEndCoord_positiveEndChart]

/-- The piece `f η` of a field `η` supported in a set `S` avoiding the center of the end `q`, cut
by the cutoff `f`, is supported in `S` beyond the height `a` of the end. -/
theorem tsupport_gluingCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M] {q : Puncture}
    {a b : ℝ} (hab : a < b) {S : Set (ℝ × ℝ)}
    (hS : ∀ z ∈ S, Complex.equivRealProdCLM.symm z ≠ q.endCenter) {η : ℝ × ℝ → M}
    (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ gluingCutoff q a b z • η z) ⊆ {z | z ∈ S ∧ a ≤ (positiveEndCoord q z).1} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord q (hS z hzS) (n := 0)).continuousAt.eventually
    (Iio_mem_nhds h)] with y hy
  simp [gluingCutoff_eq_zero hab (le_of_lt hy)]

/-- The piece `(1 - f) η` of a field `η` supported in a set `S` avoiding the center of the end `q`,
cut by the cutoff `f`, is supported in `S` up to the height `b` of the end. -/
theorem tsupport_one_sub_gluingCutoff_smul_subset {M : Type*} [Zero M] [SMulWithZero ℝ M]
    {q : Puncture} {a b : ℝ} (hab : a < b) {S : Set (ℝ × ℝ)}
    (hS : ∀ z ∈ S, Complex.equivRealProdCLM.symm z ≠ q.endCenter) {η : ℝ × ℝ → M}
    (hηS : tsupport η ⊆ S) :
    tsupport (fun z ↦ (1 - gluingCutoff q a b z) • η z) ⊆
      {z | z ∈ S ∧ (positiveEndCoord q z).1 ≤ b} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord q (hS z hzS) (n := 0)).continuousAt.eventually
    (Ioi_mem_nhds h)] with y hy
  simp [gluingCutoff_eq_one hab (le_of_lt hy)]

end TauCeti.Floer
