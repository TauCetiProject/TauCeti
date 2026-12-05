/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Smooth truncation cutoffs on the pair of pants

The energy identity on the pair of pants `S = ℂ ∖ {0, 1}`, for both symplectic vector space
targets (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity`) and manifold targets
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity.Manifold`), avoids Stokes' theorem
on the non-rectangular core of `S` by testing the exterior derivative identity against the smooth
cutoff

`χ_T(z) = ∏_q (1 - β(±s_q(z) - T))`,

extended by `0` at the punctures `0` and `1` (`TauCeti.Floer.truncationCutoff`). Here `β` is the
smooth transition function `Real.smoothTransition` and `±s_q(z)` is the signed longitudinal
coordinate of `z` on the end `q`. For each `T : ℝ`, `χ_T` is `C¹`, compactly supported inside `S`
(vanishing off the compact truncation `S_{T + 1}`), takes values in `[0, 1]`, increases with `T`,
and tends pointwise to `1` on `S` as `T → ∞`.

Testing a directional derivative `fderiv ℝ F z v` of a `C¹` function `F` on `S` against `χ_T`
integrates by parts on the plane to `-∫ dχ_T(v) F`
(`TauCeti.Floer.integral_truncationCutoff_mul_fderiv`). For `T ≥ 1/2`, the derivative `dχ_T` is
supported in the three end strips `endChart q '' endStrip q`
(`TauCeti.Floer.fderiv_truncationCutoff_eq_zero`), and on each end `q` (for `T ≥ 0` and `±s ≥ 0`)
the two-form `dχ_T ∧ (a ds + b dt)` pulled back along the end chart with its Jacobian becomes
`-±β'(±s - T)` times `(a ds + b dt)(dφ_q(∂_t))`
(`TauCeti.Floer.abs_det_mul_fderiv_truncationCutoff_wedge_endChart`). Letting `T → ∞`, integrals
against `χ_T` converge by dominated convergence for integrable functions
(`TauCeti.Floer.tendsto_integral_truncationCutoff_mul`), and along heights `n + c` (`n : ℕ`) by
monotone convergence for functions `e` nonnegative on `S` such that each truncated product
`truncationCutoff (n + c) * e` is integrable
(`TauCeti.Floer.tendsto_ofReal_integral_truncationCutoff_mul`).

## Main definitions

* `TauCeti.Floer.truncationCutoff`: the smooth cutoff `χ_T` truncating the pair of pants at height
  `T` on each end.

## Main results

* `TauCeti.Floer.hasCompactSupport_truncationCutoff`, `TauCeti.Floer.contDiff_truncationCutoff`,
  `TauCeti.Floer.mem_tsupport_truncationCutoff`, `TauCeti.Floer.truncationCutoff_mem_Icc`,
  `TauCeti.Floer.tendsto_truncationCutoff`: regularity, support, bounds, and pointwise limit of
  `χ_T`.
* `TauCeti.Floer.integrable_truncationCutoff_mul`,
  `TauCeti.Floer.integrable_fderiv_truncationCutoff_mul`,
  `TauCeti.Floer.integral_truncationCutoff_mul_fderiv`: integrability and integration by parts
  against `χ_T`.
* `TauCeti.Floer.abs_det_mul_fderiv_truncationCutoff_wedge_endChart`,
  `TauCeti.Floer.integral_image_endChart_eq_of_eqOn`,
  `TauCeti.Floer.fderiv_truncationCutoff_eq_zero`: end-chart pullback and end-strip integration of
  boundary terms.
* `TauCeti.Floer.tendsto_integral_truncationCutoff_mul`,
  `TauCeti.Floer.norm_integral_truncationCutoff_mul_le`,
  `TauCeti.Floer.tendsto_ofReal_integral_truncationCutoff_mul`: dominated convergence, `L¹` bound,
  and monotone convergence for integrals weighted by `χ_T`.
-/

public section

open Set Real Function MeasureTheory Filter TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Topology

namespace TauCeti.Floer

/-- The cutoff truncating the pair of pants at height `T` on each end: the product over the three
ends of `1 - β(±s_q - T)`, and `0` at the punctures `0` and `1`. -/
noncomputable def truncationCutoff (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  if Complex.equivRealProdCLM.symm z = 0 ∨ Complex.equivRealProdCLM.symm z = 1 then 0
  else ∏ q, (1 - smoothTransition ((positiveEndCoord q z).1 - T))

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
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    rw [smoothTransition.one_of_one_le (by linarith), sub_self]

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
      fun z' ↦ ∏ q, (1 - smoothTransition ((positiveEndCoord q z').1 - T)) := by
  filter_upwards [isOpen_thricePuncturedSphereReal.mem_nhds hz] with z' hz'
  rw [truncationCutoff, ite_eq_right (not_or.2 (mem_thricePuncturedSphereReal_iff.1 hz'))]

/-- The cutoff at height `T` is `C¹` on the plane. -/
theorem contDiff_truncationCutoff (T : ℝ) : ContDiff ℝ 1 (truncationCutoff T) := by
  refine contDiff_iff_contDiffAt.2 fun z ↦ ?_
  by_cases hz : Complex.equivRealProdCLM.symm z = 0 ∨ Complex.equivRealProdCLM.symm z = 1
  · exact contDiffAt_const.congr_of_eventuallyEq (truncationCutoff_eventuallyEq_zero T hz)
  · have hz' := not_or.1 hz
    refine ContDiffAt.congr_of_eventuallyEq ?_
      (truncationCutoff_eventuallyEq_prod T (mem_thricePuncturedSphereReal_iff.2 hz'))
    exact contDiffAt_prod fun q _ ↦ contDiffAt_const.sub
      (smoothTransition.contDiffAt.comp z
        ((contDiffAt_fst_positiveEndCoord q (ne_endCenter hz' q)).sub contDiffAt_const))

/-- The support of the cutoff stays away from the punctures. -/
theorem mem_tsupport_truncationCutoff {T : ℝ} {z : ℝ × ℝ}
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
  rw [truncationCutoff, ite_eq_right (not_or.2 (mem_thricePuncturedSphereReal_iff.1 hz))]
  exact (Finset.prod_eq_one fun q _ ↦ by
    rw [smoothTransition.zero_of_nonpos (by linarith [hT q]), sub_zero]).symm

/-- Along the end `q`, where `±s > 0`, the cutoff at height `T ≥ 0` is `1 - β(±s - T)`. -/
private theorem truncationCutoff_endChart {T : ℝ} (hT : 0 ≤ T) {q : Puncture} {ζ : ℝ × ℝ}
    (hζ : 0 < q.endSign * ζ.1) :
    truncationCutoff T (endChart q ζ) = 1 - smoothTransition (q.endSign * ζ.1 - T) := by
  have hw := equivRealProdCLM_symm_endChart q ζ
  have hζ' : 0 < q.endSign * (Complex.equivRealProdCLM.symm ζ).re := by simpa using hζ
  have hS := q.cylindricalEndLift_ne_zero_and_ne_one hζ'
  have hr (r : Puncture) (hr : r ≠ q) : (positiveEndCoord r (endChart q ζ)).1 ≤ 0 :=
    fst_positiveEndCoord_nonpos_of_ne hr.symm (by rwa [fst_positiveEndCoord_endChart])
  rw [truncationCutoff, ite_eq_right (by rw [hw]; exact not_or.2 hS), Finset.prod_eq_single q,
    fst_positiveEndCoord_endChart]
  · intro r _ hrq
    rw [smoothTransition.zero_of_nonpos (by linarith [hr r hrq]), sub_zero]
  · simp

/-- The cutoff increases with the height. -/
theorem truncationCutoff_le_truncationCutoff {T T' : ℝ} (h : T ≤ T') (z : ℝ × ℝ) :
    truncationCutoff T z ≤ truncationCutoff T' z := by
  rw [truncationCutoff, truncationCutoff]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_le_prod₀ (fun q _ ↦ sub_nonneg.2 (smoothTransition.le_one _))
      fun q _ ↦ sub_le_sub_left (smoothTransition.monotone (by linarith)) 1

/-- A function continuous on the thrice-punctured sphere becomes integrable after multiplication
by the cutoff. -/
theorem integrable_truncationCutoff_mul (T : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F thricePuncturedSphereReal) :
    Integrable fun z ↦ truncationCutoff T z * F z :=
  (contDiff_truncationCutoff T).continuous.integrable_mul_of_continuousOn
    (hasCompactSupport_truncationCutoff T)
    (fun _ hz ↦ mem_tsupport_truncationCutoff hz) hF

/-- A function continuous on the thrice-punctured sphere becomes integrable after multiplication
by a derivative of the cutoff. -/
theorem integrable_fderiv_truncationCutoff_mul (T : ℝ) (v : ℝ × ℝ) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F thricePuncturedSphereReal) :
    Integrable fun z ↦ fderiv ℝ (truncationCutoff T) z v * F z :=
  (((contDiff_truncationCutoff T).continuous_fderiv one_ne_zero).clm_apply
    continuous_const).integrable_mul_of_continuousOn
    ((hasCompactSupport_truncationCutoff T).fderiv_apply (𝕜 := ℝ) v)
    (fun _ hz ↦ mem_tsupport_truncationCutoff (tsupport_fderiv_apply_subset ℝ v hz)) hF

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
    mem_tsupport_truncationCutoff hz
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_fderiv_truncationCutoff_mul T v hF.continuousOn)
    (integrable_truncationCutoff_mul T ((hF.continuousOn_fderiv_of_isOpen
      isOpen_thricePuncturedSphereReal le_rfl).clm_apply continuousOn_const))
    (integrable_truncationCutoff_mul T hF.continuousOn)
    (fun z _ ↦ (contDiff_truncationCutoff T).differentiable one_ne_zero z)
    (fun z hz ↦ (hF.differentiableOn one_ne_zero z (hχS hz)).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds (hχS hz)))

/-- At a point of the thrice-punctured sphere where every end height is at most `T`, the derivative
of the cutoff at height `T` vanishes. -/
private theorem fderiv_truncationCutoff_eq_zero_of_forall_le {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) (hT : ∀ q, (positiveEndCoord q z).1 ≤ T) :
    fderiv ℝ (truncationCutoff T) z = 0 := by
  rw [(truncationCutoff_eventuallyEq_prod T hz).fderiv_eq]
  have hf (q : Puncture) :
      HasFDerivAt (fun z' ↦ 1 - smoothTransition ((positiveEndCoord q z').1 - T))
        (0 : (ℝ × ℝ) →L[ℝ] ℝ) z := by
    have hd : HasDerivAt (fun x ↦ 1 - smoothTransition x) 0 ((positiveEndCoord q z).1 - T) := by
      have h1 := ((hasDerivAt_id ((positiveEndCoord q z).1 - T)).smoothTransition).const_sub 1
      simpa [smoothTransition.deriv_of_nonpos (sub_nonpos.2 (hT q))] using h1
    have hc : DifferentiableAt ℝ (fun z' ↦ (positiveEndCoord q z').1 - T) z :=
      ((contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 1)).differentiableAt one_ne_zero).sub
        (differentiableAt_const T)
    simpa [Function.comp_def] using hd.hasFDerivAt.comp z hc.hasFDerivAt
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun q z' ↦ 1 - smoothTransition ((positiveEndCoord q z').1 - T)) (fun q _ ↦ hf q)
  simpa using hprod.fderiv

/-- Along the end `q`, where `±s > 0`, the derivative of the cutoff at height `T ≥ 0`, composed with
the Jacobian of the end chart, is `-β'(±s - T) (±1)` times the longitudinal coordinate. -/
private theorem fderiv_truncationCutoff_endChart_apply {T : ℝ} (hT : 0 ≤ T) {q : Puncture}
    {ζ : ℝ × ℝ} (hζ : 0 < q.endSign * ζ.1) (v : ℝ × ℝ) :
    fderiv ℝ (truncationCutoff T) (endChart q ζ) (fderiv ℝ (endChart q) ζ v) =
      -(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign) * v.1 := by
  have hφ : DifferentiableAt ℝ (endChart q) ζ := (hasFDerivAt_endChart q ζ).differentiableAt
  -- In end coordinates the cutoff is `1 - β(±s - T)`, a function of `s` alone.
  set g : ℝ → ℝ := fun s ↦ 1 - smoothTransition (q.endSign * s - T)
  have hg : HasDerivAt g (-(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign)) ζ.1 := by
    have h := (((hasDerivAt_id ζ.1).const_mul q.endSign).sub_const T).smoothTransition
    simpa using h.const_sub 1
  have hloc : truncationCutoff T ∘ endChart q =ᶠ[𝓝 ζ] g ∘ Prod.fst := by
    have hopen : IsOpen {ζ' : ℝ × ℝ | 0 < q.endSign * ζ'.1} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_fst)
    filter_upwards [hopen.mem_nhds hζ] with ζ' hζ'
    exact truncationCutoff_endChart hT hζ'
  have hcomp := fderiv_comp ζ ((contDiff_truncationCutoff T).differentiable one_ne_zero _) hφ
  have h₁ := congrArg (· v) hcomp
  rw [hloc.fderiv_eq, ((hg.hasFDerivAt.comp ζ (hasFDerivAt_fst)).fderiv)] at h₁
  simpa [mul_comm] using h₁.symm

/-- On the closed half-cylinder `±s ≥ 0` of an end `q`, the signed longitudinal coordinate of every
other end `r ≠ q` is nonpositive. -/
private theorem fst_positiveEndCoord_endChart_nonpos_of_ne {q r : Puncture} (hr : r ≠ q)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ q.endSign * ζ.1) : (positiveEndCoord r (endChart q ζ)).1 ≤ 0 := by
  have hzS : endChart q ζ ∈ thricePuncturedSphereReal := endChart_mem_thricePuncturedSphereReal hζ
  have h1 : ContinuousAt (fun ε : ℝ ↦ endChart q (ζ.1 + q.endSign * ε, ζ.2)) 0 :=
    (contDiff_endChart q 1).continuous.continuousAt.comp
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).prodMk continuousAt_const)
  have h0 : ContinuousAt (fun z' ↦ (positiveEndCoord r z').1)
      (endChart q (ζ.1 + q.endSign * 0, ζ.2)) := by
    simpa using (contDiffAt_fst_positiveEndCoord_of_mem r hzS (n := 0)).continuousAt
  have hcont : ContinuousAt (fun ε : ℝ ↦ (positiveEndCoord r
      (endChart q (ζ.1 + q.endSign * ε, ζ.2))).1) 0 :=
    ContinuousAt.comp (g := fun z' ↦ (positiveEndCoord r z').1)
      (f := fun ε : ℝ ↦ endChart q (ζ.1 + q.endSign * ε, ζ.2)) h0 h1
  have hlim : Tendsto (fun ε : ℝ ↦ (positiveEndCoord r
      (endChart q (ζ.1 + q.endSign * ε, ζ.2))).1) (𝓝[>] 0)
      (𝓝 (positiveEndCoord r (endChart q ζ)).1) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
    fst_positiveEndCoord_nonpos_of_ne (Ne.symm hr) (by
      rw [fst_positiveEndCoord_endChart]
      have hsq : q.endSign * q.endSign = 1 := q.endSign_mul_self
      nlinarith))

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
  rcases hζ.eq_or_lt with hζ₀ | hζ'
  · have hzS : endChart q ζ ∈ thricePuncturedSphereReal :=
      endChart_mem_thricePuncturedSphereReal hζ
    have hle (r : Puncture) : (positiveEndCoord r (endChart q ζ)).1 ≤ T := by
      by_cases hr : r = q
      · subst hr; rw [fst_positiveEndCoord_endChart]; linarith
      · linarith [fst_positiveEndCoord_endChart_nonpos_of_ne hr hζ]
    rw [fderiv_truncationCutoff_eq_zero_of_forall_le hzS hle,
      smoothTransition.deriv_of_nonpos (by linarith)]
    simp
  · set L := fderiv ℝ (endChart q) ζ
    set κ := fderiv ℝ (truncationCutoff T) (endChart q ζ)
    have hκ (v : ℝ × ℝ) :
        κ (L v) = -(deriv smoothTransition (q.endSign * ζ.1 - T) * q.endSign) * v.1 :=
      fderiv_truncationCutoff_endChart_apply hT hζ' v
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

/-- **Integration over an end strip via the end chart.** If `B` is integrable on the image of the
end strip `endStrip q` under `endChart q`, and its Jacobian-weighted pullback agrees on `endStrip q`
with a function `F` whose angular integrals over `[-1/2, 1/2)` are `-(±1) * A s` for `±s > 1/2`
(with `A s = 0` otherwise), then `A` is integrable and `∫_{φ_q(endStrip q)} B = -(±1) ∫ A`. -/
theorem integral_image_endChart_eq_of_eqOn {q : Puncture} {B : ℝ × ℝ → ℝ}
    (F : ℝ × ℝ → ℝ) {A : ℝ → ℝ} (hB : IntegrableOn B (endChart q '' endStrip q))
    (hcongr : EqOn (fun ζ ↦ |(fderiv ℝ (endChart q) ζ).det| • B (endChart q ζ)) F (endStrip q))
    (hinner : ∀ s ∈ {s : ℝ | 1 / 2 < q.endSign * s},
      ∫ t in Ico (-1 / 2 : ℝ) (1 / 2), F (s, t) = -(q.endSign * A s))
    (hzero : ∀ s ∉ {s : ℝ | 1 / 2 < q.endSign * s}, A s = 0) :
    ∫ z in endChart q '' endStrip q, B z = -(q.endSign * ∫ s, A s) ∧ Integrable A := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hfd (ζ : ℝ × ℝ) : HasFDerivWithinAt (endChart q) (fderiv ℝ (endChart q) ζ) (endStrip q) ζ :=
    (hasFDerivAt_endChart q ζ).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hS₁ : MeasurableSet {s : ℝ | 1 / 2 < q.endSign * s} :=
    measurableSet_lt measurable_const (measurable_const.mul measurable_id)
  have hint : IntegrableOn F (endStrip q) :=
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (measurableSet_endStrip q)
      (fun ζ _ ↦ hfd ζ) (injOn_endChart q) _).1 hB).congr_fun hcongr (measurableSet_endStrip q)
  rw [endStrip_def, Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
  have hA : IntegrableOn A {s : ℝ | 1 / 2 < q.endSign * s} :=
    IntegrableOn.congr_fun (hint.integral_prod_left.const_mul (-q.endSign)) (fun s hs ↦ by
      rw [hinner s hs]
      linear_combination (A s) * q.endSign_mul_self) hS₁
  refine ⟨?_, hA.integrable_of_forall_notMem_eq_zero hzero⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_endStrip q)
    (fun ζ _ ↦ hfd ζ) (injOn_endChart q),
    setIntegral_congr_fun (measurableSet_endStrip q) hcongr, endStrip_def,
    Measure.volume_eq_prod, setIntegral_prod _ (by rwa [IntegrableOn, ← Measure.prod_restrict]),
    setIntegral_congr_fun hS₁ hinner, integral_neg, integral_const_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero]

/-- Away from the three end strips, the derivative of the cutoff at height `T ≥ 1/2` vanishes. -/
theorem fderiv_truncationCutoff_eq_zero {T : ℝ} (hT : 1 / 2 ≤ T) {z : ℝ × ℝ}
    (hz : z ∉ ⋃ q, endChart q '' endStrip q) : fderiv ℝ (truncationCutoff T) z = 0 := by
  by_cases hzS : z ∈ thricePuncturedSphereReal
  · refine fderiv_truncationCutoff_eq_zero_of_forall_le hzS fun q ↦ ?_
    by_contra h
    rw [not_le] at h
    exact hz (mem_iUnion.2 ⟨q, mem_image_endChart hzS (by linarith)⟩)
  · simp only [mem_thricePuncturedSphereReal_iff, not_and_or, not_not] at hzS
    rw [(truncationCutoff_eventuallyEq_zero T hzS).fderiv_eq]
    simp

/-- As the height tends to infinity, the integrals of an integrable function against the cutoffs
tend to its integral, by dominated convergence. -/
theorem tendsto_integral_truncationCutoff_mul {f : ℝ × ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun T ↦ ∫ z, truncationCutoff T z * f z) atTop (𝓝 (∫ z, f z)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z ↦ ‖f z‖)
    (Eventually.of_forall fun T ↦
      (contDiff_truncationCutoff T).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall fun T ↦ ae_of_all _ fun z ↦ ?_) hf.norm ?_
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by
      rw [Real.norm_of_nonneg (truncationCutoff_mem_Icc T z).1]
      exact (truncationCutoff_mem_Icc T z).2)
  · filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
    simpa using (tendsto_truncationCutoff hz).mul_const (f z)

/-- The integral of an integrable function against a cutoff is bounded in norm by its `L¹` norm. -/
theorem norm_integral_truncationCutoff_mul_le {f : ℝ × ℝ → ℝ} (hf : Integrable f) (T : ℝ) :
    ‖∫ z, truncationCutoff T z * f z‖ ≤ ∫ z, ‖f z‖ :=
  (norm_integral_le_integral_norm _).trans <|
    integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm <|
      Eventually.of_forall fun z ↦ by
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg (truncationCutoff_mem_Icc T z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (truncationCutoff_mem_Icc T z).2

/-- Monotone convergence of the truncated integrals at heights `n + c` of a function `e`
nonnegative on the thrice-punctured sphere, assuming each truncated product
`fun z ↦ truncationCutoff (n + c) z * e z` is integrable. -/
theorem tendsto_ofReal_integral_truncationCutoff_mul {e : ℝ × ℝ → ℝ} (c : ℝ)
    (he : ∀ z ∈ thricePuncturedSphereReal, 0 ≤ e z)
    (hχe : ∀ n : ℕ, Integrable fun z ↦ truncationCutoff (n + c) z * e z) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (∫ z, truncationCutoff (n + c) z * e z)) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (e z))) := by
  have hT : Tendsto (fun n : ℕ ↦ (n : ℝ) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hχe₀ (n : ℕ) (z : ℝ × ℝ) : 0 ≤ truncationCutoff (n + c) z * e z := by
    by_cases hz : z ∈ thricePuncturedSphereReal
    · exact mul_nonneg (truncationCutoff_mem_Icc _ z).1 (he z hz)
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (mem_tsupport_truncationCutoff h), zero_mul]
  simp only [fun n ↦ ofReal_integral_eq_lintegral_ofReal (hχe n) (ae_of_all _ (hχe₀ n))]
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hχe n).aestronglyMeasurable.aemeasurable.ennreal_ofReal) ?_ ?_
  · filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz m n hmn
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (truncationCutoff_le_truncationCutoff (by gcongr) z) (he z hz))
  · filter_upwards [ae_mem_thricePuncturedSphereReal] with z hz
    have h := (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_truncationCutoff hz).comp hT).mul_const (e z))
    rwa [one_mul] at h

end TauCeti.Floer
