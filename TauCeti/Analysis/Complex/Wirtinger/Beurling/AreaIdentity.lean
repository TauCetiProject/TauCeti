/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Complex.Pompeiu.Holder.Lp
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Wirtinger.LinearDistortion
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.AreaFormula.SublinearPerturbation
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The area of curves given by Cauchy transforms

Let `T` be the Cauchy transform and `B` the Beurling transform on `ℂ`, so that `∂bar (T h) = h` and
`∂ (T h) = B h`. For `h` in `Lᵖ`, `p > 2`, vanishing outside a disc, the curve
`v(z) = z + b + T h(z)` is a continuous perturbation of the identity with Jacobian determinant
`‖1 + B h‖² - ‖h‖²`, and it has degree one. Hence

`∫ β(v(z)) (‖1 + B h(z)‖² - ‖h(z)‖²) dz = ∫ β(w) dw`

for every continuous `β` with compact support
(`TauCeti.integrable_and_integral_mul_sq_norm_one_add_beurlingLp_sub_eq`). It is proved for smooth
`h` by the change of variables formula for sublinear perturbations of the identity
(`ContDiff.integral_det_fderiv_smul_comp_eq_integral_of_isLittleO_sub_id`), and then by
approximation in `Lᵖ`.

For `h` with values in a complex inner product space `E` and a unit vector `e`, the curve
`z • e + T h(z)` has the parts `e + B h` and `h`. Its component `v` along `e` is a plane curve as
above. The part `w` of `h` transverse to `e` contributes the integrand `‖B w‖² - ‖w‖²`, whose total
integral is zero because `B` is an isometry of `L²`. If `β ≤ 1`, and `β(v) = 1` where `h ≠ 0`, then
the weight `β(v)` leaves `‖w‖²` unchanged and can only decrease `‖B w‖²`, so the weighted
contribution is at most zero. This gives the inequality `∫ β(v) (‖e + B h‖² - ‖h‖²) ≤ ∫ β`
(`TauCeti.integrable_and_integral_mul_sq_norm_add_beurlingLp_sub_le`). It is the estimate of the
symplectic area of a curve in a cylinder by the area of its base.

## Main results

* `TauCeti.integrable_and_integral_mul_sq_norm_one_add_beurlingLp_sub_eq`: the area identity for
  plane curves.
* `TauCeti.integrable_and_integral_mul_sq_norm_add_beurlingLp_sub_le`: the area inequality for
  curves in an inner product space.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, second edition, Chapter V, §A–B (the
  transforms `T` and `B`).
* A. Sukhov and A. Tumanov, *Gromov's non-squeezing theorem and Beltrami type equation*,
  arXiv:1306.5489.
-/

public noncomputable section

open MeasureTheory Complex Metric Filter Topology Function Set Asymptotics
open scoped ENNReal NNReal ContDiff

namespace TauCeti

/-- **The area identity for smooth data.** Let `h` be smooth with compact support. The curve
`v(z) = z + b + T h(z)` has the parts `∂v = 1 + B h` and `∂bar v = h`, hence Jacobian determinant
`‖1 + B h‖² - ‖h‖²`, and it is a sublinear perturbation of the identity. So it satisfies the change
of variables formula `∫ β(v) (‖1 + B h‖² - ‖h‖²) = ∫ β`. -/
private theorem integral_mul_sq_norm_one_add_beurlingLp_sub_eq_of_contDiff {h : ℂ → ℂ}
    (hc : HasCompactSupport h) (hh : ContDiff ℝ ∞ h) (b : ℂ) {β : ℂ → ℝ} (hβ : Continuous β)
    (hβc : HasCompactSupport β) {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : 1 < P) (hP' : P ≠ ⊤)
    (hhP : MemLp h P volume) :
    ∫ z, β (z + b + cauchyTransform h z) *
      (‖1 + beurlingLp P hP hP' (hhP.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2) = ∫ z, β z := by
  have hT := hc.contDiff_cauchyTransform hh
  have hd (z : ℂ) : HasFDerivAt (fun z ↦ z + b + cauchyTransform h z)
      (wirtingerPartsCLM (1 + wirtingerDeriv (cauchyTransform h) z 1) (h z)) z := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) z).add_const b).add
      (hT.differentiable (by simp) z).hasFDerivAt
    refine h1.congr_fderiv ?_
    rw [fderiv_eq_wirtingerPartsCLM, hc.conjWirtingerDeriv_cauchyTransform (hh.of_le (by simp))]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, ContinuousLinearMap.id_apply, wirtingerPartsCLM_apply, smul_eq_mul]
    ring
  have ho : (fun z ↦ z + b + cauchyTransform h z - z) =o[cocompact ℂ] fun z ↦ z := by
    have h0 : Tendsto (cauchyTransform h) (cocompact ℂ) (𝓝 0) := by
      simpa only [cobounded_eq_cocompact] using
        hc.tendsto_cauchyTransform_cobounded (hh.continuous.integrable_of_hasCompactSupport hc)
    have h1 : Tendsto (fun w ↦ b + cauchyTransform h w) (cocompact ℂ) (𝓝 (b + 0)) :=
      h0.const_add b
    refine (h1.isBigO_one ℝ).trans_isLittleO
      (isLittleO_const_left.2 <| .inr tendsto_norm_cocompact_atTop) |>.congr_left fun w ↦ ?_
    ring
  have hv : ContDiff ℝ 1 fun z ↦ z + b + cauchyTransform h z :=
    (contDiff_id.add contDiff_const).add (hT.of_le (by simp))
  rw [← hv.integral_det_fderiv_smul_comp_eq_integral_of_isLittleO_sub_id ho hβ hβc]
  refine integral_congr_ae ?_
  filter_upwards [hc.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hh hP hP'] with z hz
  rw [(hd z).fderiv, ContinuousLinearMap.det, det_wirtingerPartsCLM, hz, smul_eq_mul, mul_comm]

/-- The formal density `‖1 + B u‖² - ‖u‖²` of data `u ∈ Lᵖ`. When `p > 2` and `u` vanishes outside a
disc, it is the Jacobian determinant of the curve `z + b + T u`, whose weak derivative has the parts
`∂ = 1 + B u` and `∂bar = u`. For general `u` the Cauchy integral `T u` need not converge. -/
private def jacobianDensity (P : ℝ≥0∞) [Fact (1 ≤ P)] (hP : 2 ≤ P) (hP' : P ≠ ⊤)
    (u : Lp ℂ P (volume : Measure ℂ)) (z : ℂ) : ℝ :=
  ‖1 + beurlingLp P (ENNReal.one_lt_two.trans_le hP) hP' u z‖ ^ 2 - ‖u z‖ ^ 2

private theorem jacobianDensity_toLp_ae_eq {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : 2 ≤ P) (hP' : P ≠ ⊤)
    {h : ℂ → ℂ} (hh : MemLp h P volume) :
    jacobianDensity P hP hP' (hh.toLp h) =ᵐ[volume] fun z ↦
      ‖1 + beurlingLp P (ENNReal.one_lt_two.trans_le hP) hP' (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2 := by
  filter_upwards [hh.coeFn_toLp] with z hz
  rw [jacobianDensity, hz]

/-- For `p ≥ 2` the Jacobian density is integrable on discs. -/
private theorem integrableOn_jacobianDensity {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : 2 ≤ P)
    (hP' : P ≠ ⊤) (u : Lp ℂ P (volume : Measure ℂ)) (R : ℝ) :
    IntegrableOn (jacobianDensity P hP hP' u) (closedBall 0 R) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hm (v : Lp ℂ P (volume : Measure ℂ)) : MemLp v 2 (volume.restrict (closedBall (0 : ℂ) R)) :=
    ((Lp.memLp v).restrict _).mono_exponent hP
  exact ((memLp_const 1).add (hm _)).integrable_norm_pow'.sub (hm u).integrable_norm_pow'

/-- For `p ≥ 2`, the Jacobian densities of a convergent sequence in `Lᵖ` converge in `L¹` on every
disc. -/
private theorem tendsto_lintegral_jacobianDensity_sub {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : 2 ≤ P)
    (hP' : P ≠ ⊤) {g : ℕ → Lp ℂ P (volume : Measure ℂ)}
    {h : Lp ℂ P (volume : Measure ℂ)} (hg : Tendsto g atTop (𝓝 h)) (R : ℝ) :
    Tendsto (fun n ↦ ∫⁻ z in closedBall 0 R,
      ‖jacobianDensity P hP hP' (g n) z - jacobianDensity P hP hP' h z‖ₑ) atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hm (v : Lp ℂ P (volume : Measure ℂ)) : MemLp v 2 (volume.restrict (closedBall (0 : ℂ) R)) :=
    ((Lp.memLp v).restrict _).mono_exponent hP
  have hlim {u : ℕ → Lp ℂ P (volume : Measure ℂ)} {v : Lp ℂ P (volume : Measure ℂ)}
      (huv : Tendsto u atTop (𝓝 v)) :
      Tendsto (fun n ↦ eLpNorm (⇑(u n) - ⇑v) 2 (volume.restrict (closedBall (0 : ℂ) R)))
        atTop (𝓝 0) :=
    MeasureTheory.tendsto_eLpNorm_zero_of_exponent_le hP <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 huv) (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self
  set B := beurlingLp (F := ℂ) P (ENNReal.one_lt_two.trans_le hP) hP'
  have h1 := MeasureTheory.tendsto_eLpNorm_norm_sq_sub
    (F := fun n z ↦ 1 + B (g n) z) (f := fun z ↦ 1 + B h z)
    ((memLp_const 1).add (hm _))
    ((hlim ((B.continuous.tendsto h).comp hg)).congr fun n ↦ by congr 1; ext z; simp)
  have h2 := MeasureTheory.tendsto_eLpNorm_norm_sq_sub (hm h) (hlim hg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h1.add h2) (fun _ ↦ zero_le) fun n ↦ ?_
  refine (eLpNorm_one_eq_lintegral_eNorm ((integrableOn_jacobianDensity hP hP' (g n) R).sub
    (integrableOn_jacobianDensity hP hP' h R)).aestronglyMeasurable).symm.trans_le ?_
  refine (eLpNorm_congr_ae (.of_forall fun z ↦ sub_sub_sub_comm _ _ _ _)).trans_le ?_
  exact eLpNorm_sub_le le_rfl

/-- Along a convergent sequence of data, the curves `z + b + T gₙ` all map the complement of one
closed disc into the complement of the support of `β`, and so does the limiting curve. -/
private theorem exists_forall_comp_eq_zero {p : ℝ} (hp : 2 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    {g : ℕ → ℂ → ℂ} {h : ℂ → ℂ} (hg : ∀ n, MemLp (g n) (ENNReal.ofReal p) volume)
    (hh : MemLp h (ENNReal.ofReal p) volume)
    (hlim : Tendsto (fun n ↦ (hg n).toLp (g n)) atTop (𝓝 (hh.toLp h)))
    (hT : ∀ z, Tendsto (fun n ↦ cauchyTransform (g n) z) atTop (𝓝 (cauchyTransform h z)))
    (b : ℂ) {β : ℂ → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) :
    ∃ R : ℝ, ∀ z ∉ closedBall (0 : ℂ) R,
      (∀ n, β (z + b + cauchyTransform (g n) z) = 0) ∧ β (z + b + cauchyTransform h z) = 0 := by
  obtain ⟨ρ, hρ⟩ := hβc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨M₁, hM₁⟩ := hlim.norm.bddAbove_range
  obtain ⟨M₂, hM₂⟩ := (hT 0).norm.bddAbove_range
  obtain ⟨R, hR⟩ := exists_forall_lt_norm_add_cauchyTransform hp b (max M₁ M₂) ρ
  refine ⟨R, fun z hz ↦ ?_⟩
  have hn (n : ℕ) : β (z + b + cauchyTransform (g n) z) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have := hR (g n) (hg n) ((hM₁ ⟨n, rfl⟩).trans (le_max_left _ _))
      ((hM₂ ⟨n, rfl⟩).trans (le_max_right _ _)) z (by simpa using (not_le.1 (by simpa using hz)).le)
    exact this.not_ge (by simpa using hρ hmem)
  refine ⟨hn, tendsto_nhds_unique ((hβ.tendsto _).comp ((hT z).const_add _)) ?_⟩
  simp only [Function.comp_def, hn]
  exact tendsto_const_nhds

/-- **The area identity for a plane curve with `Lᵖ` data.** Let `p > 2`, let `h ∈ Lᵖ(ℂ)` vanish
outside a disc, and let `β` be continuous with compact support. The curve
`v(z) = z + b + T h(z)` has the parts `∂v = 1 + B h` and `∂bar v = h`, and
`∫ β(v) (‖∂v‖² - ‖∂bar v‖²) = ∫ β`. The curve need not be injective. -/
theorem integrable_and_integral_mul_sq_norm_one_add_beurlingLp_sub_eq {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {h : ℂ → ℂ} (hh : MemLp h (ENNReal.ofReal p) volume) {c : ℂ}
    {r : ℝ} (hs : support h ⊆ closedBall c r) (b : ℂ) {β : ℂ → ℝ} (hβ : Continuous β)
    (hβc : HasCompactSupport β) :
    Integrable (fun z ↦ β (z + b + cauchyTransform h z) *
      (‖1 + beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
        ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) ∧
    ∫ z, β (z + b + cauchyTransform h z) *
      (‖1 + beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
        ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2) = ∫ z, β z := by
  have hP2 : 2 < ENNReal.ofReal p := ENNReal.ofNat_lt_ofReal.2 hp
  obtain ⟨g, hgc, hg, hgs, hglim⟩ :=
    hh.exists_seq_contDiff_tsupport_subset_tendsto_eLpNorm_sub ENNReal.ofReal_ne_top
      (one_le_two.trans hP2.le) isClosed_closedBall
      (closedBall_mem_nhdsSet_closedBall c (lt_add_one r))
      (.of_forall fun z hz ↦ notMem_support.1 fun h ↦ hz (hs h))
  have hgm (n : ℕ) : MemLp (g n) (ENNReal.ofReal p) volume :=
    (hg n).continuous.memLp_of_hasCompactSupport (hgc n)
  have hT := tendsto_cauchyTransform_of_tendsto_eLpNorm_sub hP2 hgm hh
    (fun n ↦ (subset_tsupport _).trans (hgs n))
    (hs.trans (closedBall_subset_closedBall (by linarith))) hglim
  replace hglim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hgm h hh).2 hglim
  obtain ⟨R, hR⟩ := exists_forall_comp_eq_zero hp hgm hh hglim hT b hβ hβc
  obtain ⟨M, hM⟩ := hβ.bounded_above_of_compact_support hβc
  have hβlim (z : ℂ) : Tendsto (fun n ↦ β (z + b + cauchyTransform (g n) z)) atTop
      (𝓝 (β (z + b + cauchyTransform h z))) := (hβ.tendsto _).comp ((hT z).const_add _)
  have hVc (n : ℕ) : Continuous fun z ↦ β (z + b + cauchyTransform (g n) z) :=
    hβ.comp ((continuous_id.add continuous_const).add
      ((hgc n).contDiff_cauchyTransform (hg n)).continuous)
  -- On the disc of radius `R` the integrands converge in `L¹`.
  set J := jacobianDensity (ENNReal.ofReal p) hP2.le ENNReal.ofReal_ne_top
  have hJ (u : Lp ℂ (ENNReal.ofReal p) (volume : Measure ℂ)) :
      IntegrableOn (J u) (closedBall 0 R) := integrableOn_jacobianDensity hP2.le _ u R
  have hlim := tendsto_lintegral_enorm_smul_sub (M := M.toNNReal)
    (fun n ↦ (hVc n).aestronglyMeasurable) (hJ (hh.toLp h)).aestronglyMeasurable
    (fun n ↦ .of_forall fun z ↦ NNReal.le_toNNReal_of_coe_le (hM _)) (.of_forall hβlim)
    (hJ (hh.toLp h)).2.ne
    (tendsto_lintegral_jacobianDensity_sub hP2.le ENNReal.ofReal_ne_top hglim R)
  have hint := (hJ (hh.toLp h)).bdd_mul (aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hVc n).aestronglyMeasurable) (.of_forall hβlim)) (.of_forall fun z ↦ hM _)
  have hconv := tendsto_integral_of_L1 _ hint.aestronglyMeasurable (.of_forall fun n ↦
    (hJ ((hgm n).toLp (g n))).bdd_mul (hVc n).aestronglyMeasurable (.of_forall fun z ↦ hM _)) hlim
  -- The smooth case identifies the integrals, which vanish off that disc.
  have hmain (n : ℕ) : ∫ z in closedBall 0 R,
      β (z + b + cauchyTransform (g n) z) * J ((hgm n).toLp (g n)) z = ∫ z, β z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [(hR z hz).1, zero_mul],
      ← integral_mul_sq_norm_one_add_beurlingLp_sub_eq_of_contDiff (hgc n) (hg n) b hβ hβc
        (ENNReal.one_lt_two.trans hP2) ENNReal.ofReal_ne_top (hgm n)]
    exact integral_congr_ae ((jacobianDensity_toLp_ae_eq _ _ (hgm n)).mono fun z hz ↦
      congrArg (_ * ·) hz)
  simp only [hmain] at hconv
  have hJh := (jacobianDensity_toLp_ae_eq hP2.le ENNReal.ofReal_ne_top hh).mono fun z hz ↦
    congrArg (β (z + b + cauchyTransform h z) * ·) hz
  refine ⟨(IntegrableOn.integrable_of_forall_notMem_eq_zero hint fun z hz ↦ by
    rw [(hR z hz).2, zero_mul]).congr hJh, ?_⟩
  rw [← integral_congr_ae hJh, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
    rw [(hR z hz).2, zero_mul]]
  exact tendsto_nhds_unique hconv tendsto_const_nhds

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The Beurling transform of the component `⟪e, h⟫` is the component `⟪e, B h⟫`. -/
private theorem beurlingLp_toLp_innerSL_ae_eq {P : ℝ≥0∞} [Fact (1 ≤ P)] (hP : 1 < P) (hP' : P ≠ ⊤)
    (e : E) {h : ℂ → E} (hh : MemLp h P volume)
    (hLh : MemLp (fun z ↦ innerSL ℂ e (h z)) P volume) :
    beurlingLp P hP hP' (hLh.toLp _) =ᵐ[volume]
      fun z ↦ innerSL ℂ e (beurlingLp P hP hP' (hh.toLp h) z) := by
  have hLp : hLh.toLp _ = (innerSL ℂ e).compLp (hh.toLp h) := Lp.ext <| by
    filter_upwards [hLh.coeFn_toLp, (innerSL ℂ e).coeFn_compLp (hh.toLp h),
      hh.coeFn_toLp] with z h1 h2 h3
    rw [h1, h2, h3]
  rw [hLp, (innerSL ℂ e).beurlingLp_compLp]
  exact (innerSL ℂ e).coeFn_compLp _

/-- The part of `‖B u‖² - ‖u‖²` transverse to `e` has integral zero, because the Beurling transform
is an isometry of `L²` and commutes with `⟪e, ·⟫`. -/
private theorem integrable_and_integral_transverse_eq_zero (e : E)
    (u : Lp E 2 (volume : Measure ℂ)) :
    Integrable (fun z ↦ (‖beurlingL2 E u z‖ ^ 2 - ‖innerSL ℂ e (beurlingL2 E u z)‖ ^ 2) -
      (‖u z‖ ^ 2 - ‖innerSL ℂ e (u z)‖ ^ 2)) ∧
    ∫ z, ((‖beurlingL2 E u z‖ ^ 2 - ‖innerSL ℂ e (beurlingL2 E u z)‖ ^ 2) -
      (‖u z‖ ^ 2 - ‖innerSL ℂ e (u z)‖ ^ 2)) = 0 := by
  have hi (v : Lp E 2 (volume : Measure ℂ)) : Integrable (fun z ↦ ‖v z‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hi' (v : Lp E 2 (volume : Measure ℂ)) :
      Integrable (fun z ↦ ‖innerSL ℂ e (v z)‖ ^ 2) :=
    have h := (innerSL ℂ e).comp_memLp' (Lp.memLp v)
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h
  have hT (v : Lp E 2 (volume : Measure ℂ)) :
      Integrable (fun z ↦ ‖v z‖ ^ 2 - ‖innerSL ℂ e (v z)‖ ^ 2) := (hi v).sub (hi' v)
  have hn (v : Lp E 2 (volume : Measure ℂ)) :
      ∫ z, (‖v z‖ ^ 2 - ‖innerSL ℂ e (v z)‖ ^ 2) = ‖v‖ ^ 2 - ‖(innerSL ℂ e).compLp v‖ ^ 2 := by
    rw [integral_sub (hi v) (hi' v), Lp.integral_norm_sq_eq_norm_sq,
      Lp.norm_sq_eq_integral_of_ae_eq ((innerSL ℂ e).coeFn_compLp' v)]
  refine ⟨(hT _).sub (hT _), ?_⟩
  rw [integral_sub (hT _) (hT _)]
  simp only [hn, ← ContinuousLinearMap.beurlingL2_compLp, Lp.norm_beurlingL2_apply, sub_self]

/-- **The area inequality for a curve with values in an inner product space.** Let `p > 2`, let
`h ∈ Lᵖ(ℂ, E)` vanish outside a disc, let `e` be a unit vector and let `v(z) = z + b + T⟪e, h⟫(z)`
be the `e`-component of a curve with the parts `∂ = e + B h` and `∂bar = h`. If `β ≤ 1` is
continuous with compact support and `β(v) = 1` wherever `h ≠ 0`, then
`∫ β(v) (‖e + B h‖² - ‖h‖²) ≤ ∫ β`. -/
theorem integrable_and_integral_mul_sq_norm_add_beurlingLp_sub_le {p : ℝ} (hp : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {e : E} (he : ‖e‖ = 1) {h : ℂ → E}
    (hh : MemLp h (ENNReal.ofReal p) volume) {c : ℂ} {r : ℝ} (hs : support h ⊆ closedBall c r)
    (b : ℂ) {β : ℂ → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) (hβ1 : ∀ v, β v ≤ 1)
    (hβh : ∀ᵐ z, h z ≠ 0 → β (z + b + cauchyTransform (fun z ↦ innerSL ℂ e (h z)) z) = 1) :
    Integrable (fun z ↦ β (z + b + cauchyTransform (fun z ↦ innerSL ℂ e (h z)) z) *
      (‖e + beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
        ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) ∧
    ∫ z, β (z + b + cauchyTransform (fun z ↦ innerSL ℂ e (h z)) z) *
      (‖e + beurlingLp _ (ENNReal.one_lt_ofReal.2 (one_lt_two.trans hp))
        ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2) ≤ ∫ z, β z := by
  have hP2 : 2 < ENNReal.ofReal p := ENNReal.ofNat_lt_ofReal.2 hp
  have hp1 : 1 < ENNReal.ofReal p := ENNReal.one_lt_two.trans hP2
  have hh2 : MemLp h 2 volume := hh.mono_exponent_of_measure_support_ne_top (s := closedBall c r)
    (fun z hz ↦ notMem_support.1 fun h ↦ hz (hs h)) measure_closedBall_lt_top.ne hP2.le
  have hLh : MemLp (fun z ↦ innerSL ℂ e (h z)) (ENNReal.ofReal p) volume :=
    (innerSL ℂ e).comp_memLp' hh
  have hLs : support (fun z ↦ innerSL ℂ e (h z)) ⊆ closedBall c r :=
    fun z hz ↦ hs fun h0 ↦ hz (by simp [h0])
  set u := hh2.toLp h
  have hu : u =ᵐ[volume] h := hh2.coeFn_toLp
  set V : ℂ → ℂ := fun z ↦ z + b + cauchyTransform (fun z ↦ innerSL ℂ e (h z)) z
  have hB : beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) =ᵐ[volume] beurlingL2 E u :=
    beurlingLp_ae_eq_beurlingL2 _ _ (hh.coeFn_toLp.trans hh2.coeFn_toLp.symm)
  have hB1 : beurlingLp _ hp1 ENNReal.ofReal_ne_top (hLh.toLp _) =ᵐ[volume]
      fun z ↦ innerSL ℂ e (beurlingL2 E u z) := by
    filter_upwards [beurlingLp_toLp_innerSL_ae_eq hp1 ENNReal.ofReal_ne_top e hh hLh, hB]
      with z h1 h2
    rw [h1, h2]
  obtain ⟨hi₀, he₀⟩ :=
    integrable_and_integral_mul_sq_norm_one_add_beurlingLp_sub_eq hp hLh hLs b hβ hβc
  obtain ⟨hi₁, he₁⟩ := integrable_and_integral_transverse_eq_zero e u
  obtain ⟨M, hM⟩ := hβ.bounded_above_of_compact_support hβc
  -- Pythagoras along `e`.
  have hsq (w : E) : ‖e + w‖ ^ 2 =
      ‖1 + innerSL ℂ e w‖ ^ 2 + (‖w‖ ^ 2 - ‖innerSL ℂ e w‖ ^ 2) := by
    simpa only [innerSL_apply_apply] using norm_add_sq_eq_norm_one_add_inner_sq_add he w
  have hVc : Continuous V := (continuous_id.add continuous_const).add
    (continuous_cauchyTransform_of_memLp hP2 hLh hLs)
  have hi : Integrable (fun z ↦ β (V z) *
      (‖e + beurlingLp _ hp1 ENNReal.ofReal_ne_top (hh.toLp h) z‖ ^ 2 - ‖h z‖ ^ 2)) := by
    refine (hi₀.add (hi₁.bdd_mul (hβ.comp hVc).aestronglyMeasurable
      (.of_forall fun z ↦ hM _))).congr ?_
    filter_upwards [hB, hB1, hu] with z h1 h2 h3
    simp only [Pi.add_apply, Function.comp_apply, h1, h2, h3, hsq, V]
    ring
  refine ⟨hi, (integral_mono_ae hi (hi₀.add hi₁) ?_).trans_eq
    ((integral_add hi₀ hi₁).trans (by rw [he₀, he₁, add_zero]))⟩
  filter_upwards [hB, hB1, hu, hβh] with z h1 h2 h3 h4
  simp only [Pi.add_apply, h1, h2, h3, hsq]
  rcases eq_or_ne (h z) 0 with h0 | h0
  · have h5 : ‖innerSL ℂ e (beurlingL2 E u z)‖ ^ 2 ≤ ‖beurlingL2 E u z‖ ^ 2 := by
      rw [innerSL_apply_apply]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_of_norm_le_one he.le _) 2
    have h6 := mul_nonneg (sub_nonneg.2 (hβ1 (V z))) (sub_nonneg.2 h5)
    simp only [h0, map_zero, norm_zero]
    linarith
  · rw [h4 h0]
    exact le_of_eq (by ring)

end Vector

end TauCeti
