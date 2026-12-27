/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Distribution.Homogeneous
public import TauCeti.Analysis.Distribution.RenormalizedExtension.Basic
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Homogeneous extensions across the origin and the scaling anomaly

Let `E` be a real normed space of dimension `d` and let `f` be a function on `E`, homogeneous of
degree `-d`, such that `‖x‖ f` is locally integrable. This is the borderline case in which `f` just
fails to be locally integrable. Its renormalized extensions
`R_w φ = ∫ (φ x - w x φ 0) f x dx` (`Distribution.renormalizedExtension`) extend it to a
distribution on `E`, but they need not be homogeneous: the pullback of `R_w` along the dilation
`x ↦ r x` is

`r ^ (-d) (R_w + log r (∫ f dσ) δ₀)`,

where `σ` is the measure on the unit sphere. The logarithm comes from Frullani's integral
`∫₀^∞ (w (ρ u) - w (r ρ u)) dρ / ρ = log r` along each ray. No other choice of extension removes it:
`f` has an extension homogeneous of degree `-d` if and only if `∫ f dσ = 0`. In particular
`‖x‖ ^ (-d)` has none.

## Main results

* `TauCeti.integral_sub_comp_smul_smul_eq_log_smul`: the integral `∫ (w x - w (r x)) f x dx` is
  `log r ∫ f dσ`.
* `Distribution.compCLMOfContinuousLinearEquiv_smulLeft_renormalizedExtension`: the dilations of a
  renormalized extension.
* `Distribution.exists_isHomogeneous_restrictCLM_eq_ofFun_iff`: a homogeneous extension exists if
  and only if the integral over the unit sphere vanishes.
* `Distribution.not_exists_isHomogeneous_restrictCLM_eq_ofFun_norm_rpow`: the function
  `‖x‖ ^ (-d)` has no homogeneous extension.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Section 3.2.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions Topology

namespace TauCeti

/-- **Frullani's integral for a cutoff.** If `g : ℝ → ℝ` is continuous, equal to one near `0` and
zero near `∞`, then `∫₀^∞ (g ρ - g (r ρ)) dρ / ρ = log r` for `r > 0`. -/
private theorem integral_Ioi_inv_mul_sub_comp_mul_eq_log {g : ℝ → ℝ} (hg : Continuous g)
    (hg0 : ∀ᶠ ρ in 𝓝 0, g ρ = 1) (hg1 : ∀ᶠ ρ in atTop, g ρ = 0) {r : ℝ} (hr : 0 < r) :
    ∫ ρ in Ioi 0, ρ⁻¹ * (g ρ - g (r * ρ)) = Real.log r := by
  have hint : IntegrableOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Ioi 0) := by
    have hr0 : Tendsto (fun ρ ↦ r * ρ) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul r).tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hg0.and (hr0.eventually hg0))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hg1.and
      ((tendsto_id.const_mul_atTop hr).eventually hg1))
    -- The integrand is supported in `[δ, R]`.
    have hc : ContinuousOn (fun ρ ↦ ρ⁻¹ * (g ρ - g (r * ρ))) (Icc δ R) :=
      (continuousOn_inv₀.mono fun ρ (hρ : ρ ∈ Icc δ R) ↦ (hδ.trans_le hρ.1).ne').mul (by fun_prop)
    refine hc.integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi
      fun ρ (hρ : ρ ∈ Ioi 0 \ Icc δ R) ↦ ?_
    rcases lt_or_ge ρ δ with h | h
    · have h' := hball ρ (by
        rw [mem_ball_zero_iff, Real.norm_of_nonneg (mem_Ioi.1 hρ.1).le]
        exact h)
      rw [h'.1, h'.2, sub_self, mul_zero]
    · have h' := hR ρ (not_lt.1 fun hlt ↦ hρ.2 ⟨h, hlt.le⟩)
      simp only [id] at h'
      rw [h'.1, h'.2, sub_self, mul_zero]
  have h := Frullani.integral_Ioi_eq (f := g) (a := 1) (b := r) (L := 1) (R := 0)
    (hg.locallyIntegrable.locallyIntegrableOn _) one_pos hr
    ((tendsto_const_nhds.congr' (hg0.mono fun _ h ↦ h.symm)).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hg1.mono fun _ h ↦ h.symm)) (by simpa using hint)
  simpa using h

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {w : E → ℝ}

/-- **The logarithm in the scaling of a function of critical homogeneity.** Let `f` be homogeneous
of degree `-d` on a space of dimension `d`, and let `w` be a cutoff equal to one near the origin.
Then `∫ (w x - w (r x)) f x dx = log r ∫ f dσ`, the last integral being over the unit sphere. -/
theorem integral_sub_comp_smul_smul_eq_log_smul (hw : Continuous w) (hwc : HasCompactSupport w)
    (hw1 : ∀ᶠ x in 𝓝 0, w x = 1)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x) {r : ℝ} (hr : 0 < r)
    (hint : Integrable (fun x ↦ (w x - w (r • x)) • f x) μ) :
    ∫ x, (w x - w (r • x)) • f x ∂μ =
      Real.log r • ∫ u : sphere (0 : E) 1, f u ∂μ.toSphere := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun u ↦ ne_zero_of_mem_unit_sphere u (Subsingleton.elim _ _)⟩
    simp [fun x : E ↦ Subsingleton.elim (r • x) x, integral_of_isEmpty]
  rw [integral_eq_integral_toSphere_integral_Ioi _ hint, ← integral_smul]
  congr with u
  have hu0 : (u : E) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hd : 0 < finrank ℝ E := finrank_pos
  have hlim : Tendsto (fun ρ : ℝ ↦ ρ • (u : E)) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun ρ : ℝ ↦ ρ • (u : E) := by fun_prop
    simpa using hc.tendsto 0
  have hg1 : ∀ᶠ ρ : ℝ in atTop, w (ρ • (u : E)) = 0 := by
    obtain ⟨R, hR⟩ := hwc.isCompact.isBounded.subset_closedBall 0
    filter_upwards [eventually_gt_atTop (max R 0)] with ρ hρ
    refine image_eq_zero_of_notMem_tsupport fun h ↦ ?_
    have := mem_closedBall_zero_iff.1 (hR h)
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ((le_max_right _ _).trans hρ.le)] at this
    exact absurd ((le_max_left _ _).trans_lt hρ) this.not_gt
  rw [← (integral_Ioi_inv_mul_sub_comp_mul_eq_log (g := fun ρ ↦ w (ρ • (u : E)))
    (by fun_prop) (hlim.eventually hw1) hg1 hr), ← integral_smul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hpow : ρ ^ (finrank ℝ E - 1) * ρ ^ (-finrank ℝ E : ℝ) = ρ⁻¹ := by
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast, ← div_eq_mul_inv, div_eq_iff (by positivity),
      inv_mul_eq_div, eq_div_iff hρ.ne', pow_sub_one_mul hd.ne']
  rw [hf ρ hρ _ hu0, smul_smul r ρ, smul_smul, smul_smul, ← hpow]
  congr 1
  ring

/-- A function homogeneous of degree `-d`, continuous away from the origin of a space of dimension
`d`, becomes locally integrable after multiplication by the norm. -/
theorem locallyIntegrable_norm_smul_of_continuousOn (hfc : ContinuousOn f {0}ᶜ)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x) :
    LocallyIntegrable (fun x ↦ ‖x‖ • f x) μ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hfc.mono fun x hx ↦ ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  have hc : ContinuousOn (fun x ↦ ‖x‖ • f x) {0}ᶜ := ContinuousOn.smul (by fun_prop) hfc
  refine hc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm (s := finrank ℝ E - 1)
    (by linarith) ⟨C, eventually_map.2 ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hx'.ne') hx
  have h := hf ‖x‖ hx' _ hu
  rw [smul_inv_smul₀ hx'.ne'] at h
  have hle := hC (‖x‖⁻¹ • x) (by simp [norm_smul, hx'.ne'])
  rw [norm_smul, norm_norm, h, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ = (‖x‖ ^ (finrank ℝ E - 1 : ℝ) * ‖x‖ * ‖x‖ ^ (-finrank ℝ E : ℝ)) *
        ‖f (‖x‖⁻¹ • x)‖ := by ring
    _ = ‖f (‖x‖⁻¹ • x)‖ := by
      rw [← Real.rpow_add_one hx'.ne', ← Real.rpow_add hx']
      simp
    _ ≤ C := hle

end TauCeti

namespace Distribution

open TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞}
  {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F} {w : 𝓓^{n}((⊤ : Opens E), ℝ)}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A test function on `E` composed with a dilation is a test function. -/
private theorem exists_forall_eq_comp_smul {r : ℝ} (hr : r ≠ 0) (φ : 𝓓^{n}((⊤ : Opens E), ℝ)) :
    ∃ ψ : 𝓓^{n}((⊤ : Opens E), ℝ), ∀ x, ψ x = φ (r • x) :=
  ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) : E ≃L[ℝ] E).symm.transportTestFunction ℝ
    (V := ⊤) (Ω := ⊤) (by simp) φ,
    fun x ↦ ContinuousLinearEquiv.transportTestFunction_apply _ _ _ x⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `w` is one near the origin, then so is its composition with a dilation. -/
private theorem eventually_comp_smul_eq_one {w w' : 𝓓^{n}((⊤ : Opens E), ℝ)} {r : ℝ}
    (hw : ∀ᶠ x in 𝓝 0, w x = 1) (hw' : ∀ x, w' x = w (r • x)) : ∀ᶠ x in 𝓝 0, w' x = 1 := by
  have h : Tendsto (fun x : E ↦ r • x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_smul r).tendsto (0 : E)
  exact (h.eventually hw).mono fun x hx ↦ (hw' x).trans hx

/-- `TauCeti.integral_sub_comp_smul_smul_eq_log_smul` for the test functions `w` and `w (r x)`,
whose integrability hypothesis is automatic. -/
private theorem integral_cutoff_sub_smul (hn : 1 ≤ n)
    (hfi : LocallyIntegrable (fun x ↦ ‖x‖ • f x) μ)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x)
    (hw : ∀ᶠ x in 𝓝 0, w x = 1) {r : ℝ} (hr : 0 < r) {w' : 𝓓^{n}((⊤ : Opens E), ℝ)}
    (hw' : ∀ x, w' x = w (r • x)) :
    ∫ x, (w x - w' x) • f x ∂μ = Real.log r • ∫ u : sphere (0 : E) 1, f u ∂μ.toSphere := by
  have hint := integrable_sub_mul_apply_smul (a := 0) hn (by simpa using hfi.locallyIntegrableOn _)
    (eventually_comp_smul_eq_one hw hw') w
  simp only [hw.self_of_nhds, mul_one, hw'] at hint ⊢
  exact integral_sub_comp_smul_smul_eq_log_smul w.continuous w.hasCompactSupport hw hf hr hint

/-- **The scaling anomaly.** Let `f` be homogeneous of degree `-d` on a space of dimension `d`. The
renormalized extension `R` of `f` is homogeneous of degree `-d` up to a logarithm: its pullback
along the dilation `x ↦ r x` is `r ^ (-d) (R + log r (∫ f dσ) δ₀)`, the integral being over the unit
sphere. -/
theorem compCLMOfContinuousLinearEquiv_smulLeft_renormalizedExtension (hn : 1 ≤ n)
    (hfi : LocallyIntegrable (fun x ↦ ‖x‖ • f x) μ)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x)
    (hw : ∀ᶠ x in 𝓝 0, w x = 1) {r : ℝ} (hr : 0 < r) :
    compCLMOfContinuousLinearEquiv (.smulLeft (Units.mk0 r hr.ne')) (by simp)
        (renormalizedExtension f μ 0 0 w) =
      r ^ (-finrank ℝ E : ℝ) • (renormalizedExtension f μ 0 0 w +
        Real.log r • mapCLM (ContinuousLinearMap.toSpanSingleton ℝ
          (∫ u : sphere (0 : E) 1, f u ∂μ.toSphere)) (delta 0)) := by
  have hfi' : LocallyIntegrableOn (fun x ↦ ‖x - 0‖ • f x) (⊤ : Opens E) μ := by
    simpa using hfi.locallyIntegrableOn _
  obtain ⟨w', hw'⟩ := exists_forall_eq_comp_smul hr.ne' w
  have hw'1 := eventually_comp_smul_eq_one hw hw'
  have hfr : ∀ᵐ x ∂μ, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x := by
    rcases subsingleton_or_nontrivial E with hE | hE
    · exact ae_of_all _ fun x ↦ by simp [Subsingleton.elim (r • x) x, finrank_zero_of_subsingleton]
    · exact (μ.ae_ne 0).mono (hf r hr)
  -- Dilating the extension replaces the cutoff `w` by `w' = w (r x)`.
  have hdil : compCLMOfContinuousLinearEquiv (.smulLeft (Units.mk0 r hr.ne')) (by simp)
      (renormalizedExtension f μ 0 0 w) =
        r ^ (-finrank ℝ E : ℝ) • renormalizedExtension f μ 0 0 w' := by
    ext φ
    obtain ⟨ψ, hψ⟩ := exists_forall_eq_comp_smul (inv_ne_zero hr.ne') φ
    rw [compCLMOfContinuousLinearEquiv_smulLeft_apply hr hψ, smul_apply,
      renormalizedExtension_zero_apply hn hfi' hw, renormalizedExtension_zero_apply hn hfi' hw'1,
      ← Measure.integral_comp_smul_of_nonneg μ _ r (hR := hr.le), ← integral_smul]
    refine integral_congr_ae (hfr.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, hψ, hψ, hw', smul_zero, inv_smul_smul₀ hr.ne', smul_comm]
  have hsub := renormalizedExtension_zero_sub hn hfi' hw'1 hw
  rw [integral_cutoff_sub_smul hn hfi hf hw hr hw'] at hsub
  rw [hdil, eq_add_of_sub_eq' hsub]
  congr 2
  ext φ
  simp [smul_comm (φ 0)]

/-- **Homogeneous extensions across the origin.** Let `f` be homogeneous of degree `-d` on a space
of dimension `d`, and suppose that `‖x‖ f` is locally integrable. Then `f` has an extension to a
distribution on the whole space that is homogeneous of degree `-d` if and only if its integral over
the unit sphere vanishes. -/
theorem exists_isHomogeneous_restrictCLM_eq_ofFun_iff (hn : 1 ≤ n)
    (hfi : LocallyIntegrable (fun x ↦ ‖x‖ • f x) μ)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ (-finrank ℝ E : ℝ) • f x)
    {Ω' : Opens E} (hΩ' : (Ω' : Set E) = {0}ᶜ) :
    (∃ T : 𝓓'^{n}((⊤ : Opens E), F), (restrictCLM T : 𝓓'^{n}(Ω', F)) = ofFun Ω' f μ n ∧
      T.IsHomogeneous (-finrank ℝ E)) ↔ ∫ u : sphere (0 : E) 1, f u ∂μ.toSphere = 0 := by
  have hfi' : LocallyIntegrableOn (fun x ↦ ‖x - 0‖ ^ (0 + 1) • f x) (⊤ : Opens E) μ := by
    simpa using hfi.locallyIntegrableOn _
  have h0 : (0 : E) ∉ Ω' := fun h ↦ hΩ'.subset h rfl
  obtain ⟨w, hw, -⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := n) (𝕜 := ℝ)
    (Ω := (⊤ : Opens E)) (isCompact_singleton (x := (0 : E))) univ_mem (by simp)
  rw [nhdsSet_singleton] at hw
  constructor
  · rintro ⟨T, hT, hTs⟩
    -- Test `T` on `w - w (e x)`, which vanishes near the origin.
    have he := Real.exp_pos 1
    obtain ⟨w', hw'⟩ := exists_forall_eq_comp_smul he.ne' w
    have hTw : T (w - w') = 0 := by
      have h := isHomogeneous_iff_forall_apply.1 hTs _ (inv_pos.2 he) w w' (by simpa using hw')
      rw [map_sub, h]
      simp
    have hsupp : tsupport (w - w') ⊆ Ω' := by
      rw [hΩ', subset_compl_singleton_iff, notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hw, eventually_comp_smul_eq_one hw hw'] with x hx hx'
      simp [hx, hx']
    obtain ⟨χ, hχ⟩ := TestFunction.exists_monoCLM_eq_of_tsupport_subset ℝ le_top hsupp
    have hχ' (x : E) : χ x = w x - w' x := by
      rw [← sub_apply, ← hχ, TestFunction.coe_monoCLM_of_le le_rfl le_top]
    have h := DFunLike.congr_fun hT χ
    rw [restrictCLM_apply, hχ, hTw, ofFun_apply (hfi'.of_norm_sub_pow_smul le_top h0)] at h
    simp only [hχ'] at h
    rw [integral_cutoff_sub_smul hn hfi hf hw he hw', Real.log_exp, one_smul] at h
    exact h.symm
  · intro h
    refine ⟨renormalizedExtension f μ 0 0 w, restrictCLM_renormalizedExtension (by simpa using hn)
      hfi' hw le_top h0, isHomogeneous_iff.2 fun r hr ↦ ?_⟩
    rw [compCLMOfContinuousLinearEquiv_smulLeft_renormalizedExtension hn hfi hf hw hr, h]
    congr 1
    ext φ
    simp

/-- **The function `‖x‖ ^ (-d)` has no homogeneous extension.** On a space of dimension `d > 0`, no
distribution homogeneous of degree `-d` is given by `‖x‖ ^ (-d)` away from the origin. -/
theorem not_exists_isHomogeneous_restrictCLM_eq_ofFun_norm_rpow [Nontrivial E] (hn : 1 ≤ n)
    {Ω' : Opens E} (hΩ' : (Ω' : Set E) = {0}ᶜ) :
    ¬ ∃ T : 𝓓'^{n}((⊤ : Opens E), ℝ),
      (restrictCLM T : 𝓓'^{n}(Ω', ℝ)) = ofFun Ω' (fun x ↦ ‖x‖ ^ (-finrank ℝ E : ℝ)) μ n ∧
        T.IsHomogeneous (-finrank ℝ E) := by
  have hf (r : ℝ) (hr : 0 < r) (x : E) (_ : x ≠ 0) :
      ‖r • x‖ ^ (-finrank ℝ E : ℝ) = r ^ (-finrank ℝ E : ℝ) • ‖x‖ ^ (-finrank ℝ E : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg x), smul_eq_mul]
  have hc : ContinuousOn (fun x : E ↦ ‖x‖ ^ (-finrank ℝ E : ℝ)) {0}ᶜ :=
    continuous_norm.continuousOn.rpow_const fun x hx ↦ .inl (norm_ne_zero_iff.2 hx)
  rw [exists_isHomogeneous_restrictCLM_eq_ofFun_iff hn
    (locallyIntegrable_norm_smul_of_continuousOn hc hf) hf hΩ']
  simpa using (μ.toSphere_real_univ_pos).ne'

end Distribution
