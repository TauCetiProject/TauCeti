/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.InteriorEstimate
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# A first-order estimate for weak Cauchy–Riemann systems

For a complex Hilbert target and `1 < p < ∞`, a small measurable perturbation of multiplication
by `I` in `∂ₛu + A ∂ₜu` satisfies the interior `Lᵖ` estimate on an arbitrary relatively compact
subset of the coordinate domain. The equation uses an `Lᵖ` weak Fréchet derivative of `u`.
The smooth perturbation estimate passes to this reading by local mollification, with the same
coefficient in the approximating equations.
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Simultaneous local `Lᵖ` approximation of a Sobolev field and its weak derivative by smooth
fields. Every mollifier used for the approximation is supported inside the available margin. -/
private theorem exists_smooth_tendsto_weakFDeriv {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {U : Opens ℂ} {V : Set ℂ} {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F} (hVm : MeasurableSet V)
    (hVU : V ⊆ U)
    {ε : ℝ} (hε : 0 < ε) (hball : ∀ z ∈ V, closedBall z ε ⊆ U)
    (hD : HasWeakFDerivOn volume U u D) (hu : MemLp u p (volume.restrict U))
    (hDp : MemLp D p (volume.restrict U)) :
    ∃ v : ℕ → ℂ → F, (∀ n, ContDiff ℝ ∞ (v n)) ∧
      (∀ n, MemLp (v n) p (volume.restrict V) ∧
        MemLp (fderiv ℝ (v n)) p (volume.restrict V)) ∧
      Tendsto (fun n ↦ eLpNorm (v n - u) p (volume.restrict V)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - D) p (volume.restrict V)) atTop (𝓝 0) := by
  let ρ := ContDiffBump.shrinking (c := (0 : ℂ)) hε
  have hρ := ContDiffBump.tendsto_rOut_shrinking (c := (0 : ℂ)) hε
  let u₀ := (U : Set ℂ).indicator u
  let D₀ := (U : Set ℂ).indicator D
  have hu₀ : MemLp u₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hu
  have hD₀ : MemLp D₀ p volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hDp
  let v : ℕ → ℂ → F := fun n ↦ (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u₀
  let W : ℕ → ℂ → ℂ →L[ℝ] F := fun n ↦
    (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D₀
  have hv (n : ℕ) : ContDiff ℝ ∞ (v n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left _ (ρ n).contDiff_normed
      (hu₀.locallyIntegrable hp)
  have hW (n : ℕ) : EqOn (fderiv ℝ (v n)) (W n) V := by
    intro z hz
    have h := hD.fderiv_indicator_convolution_normed hu hDp hp hp (ρ n) z
      ((closedBall_subset_closedBall (ContDiffBump.rOut_shrinking_le hε n)).trans (hball z hz))
    rwa [convolution_flip, convolution_flip] at h
  have huV : u₀ =ᵐ[volume.restrict V] u :=
    (ae_restrict_mem U.isOpen.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hVU)) |>.mono fun _ hz ↦ indicator_of_mem hz _
  have hDV : D₀ =ᵐ[volume.restrict V] D :=
    (ae_restrict_mem U.isOpen.measurableSet).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hVU)) |>.mono fun _ hz ↦ indicator_of_mem hz _
  have hV (n : ℕ) :
      fderiv ℝ (v n) =ᵐ[volume.restrict V] W n :=
    (ae_restrict_mem hVm).mono fun _ hz ↦ hW n hz
  let : Fact (1 ≤ p) := ⟨hp⟩
  have hμ : volume.restrict V ≤ (volume : Measure ℂ) := Measure.restrict_le_self
  refine ⟨v, hv, fun n ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · exact ((Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp_top (ρ n) hu₀)).mono_measure hμ
  · exact (((Lp.memLp _).ae_eq (normedBumpLp_ae_eq_convolution hp_top (ρ n) hD₀)).mono_measure
      hμ).ae_eq (hV n).symm
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hp_top hρ hu₀) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub huV.symm)]
    exact eLpNorm_mono_measure _ hμ
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_eLpNorm_normed_convolution_sub hp_top hρ hD₀) (fun _ ↦ zero_le) fun n ↦ ?_
    rw [eLpNorm_congr_ae ((hV n).sub hDV.symm)]
    exact eLpNorm_mono_measure _ hμ

/-- Convergence in `Lᵖ` implies convergence of the extended norms. -/
private theorem tendsto_eLpNorm_of_sub {G : Type*} [NormedAddCommGroup G] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {μ : Measure ℂ} {v : ℕ → ℂ → G} {u : ℂ → G}
    (hv : ∀ n, MemLp (v n) p μ) (hu : MemLp u p μ)
    (h : Tendsto (fun n ↦ eLpNorm (v n - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (v n) p μ) atTop (𝓝 (eLpNorm u p μ)) := by
  have hc (n : ℕ) : ⇑((hv n).toLp (v n)) =ᵐ[μ] v n := (hv n).coeFn_toLp
  have ht : Tendsto (fun n ↦ (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)) := by
    refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 (h.congr fun n ↦ ?_)
    exact eLpNorm_congr_ae (((hc n).sub hu.coeFn_toLp).symm)
  simpa only [Function.comp_def, Lp.eNorm_toLp] using continuous_eNorm.continuousAt.tendsto.comp ht

/-- The unnormalised Cauchy–Riemann expression applied to a candidate Fréchet derivative. -/
private def crExpression (A : ℂ → F →L[ℝ] F) (D : ℂ → ℂ →L[ℝ] F) (z : ℂ) : F :=
  D z 1 + A z (D z I)

omit [CompleteSpace F] in
private theorem crExpression_sub (A : ℂ → F →L[ℝ] F) (D E : ℂ → ℂ →L[ℝ] F) :
    crExpression A (D - E) = crExpression A D - crExpression A E := by
  funext z
  simp only [crExpression, Pi.sub_apply, sub_apply, map_sub]
  abel

omit [CompleteSpace F] in
private theorem aestronglyMeasurable_crExpression {μ : Measure ℂ} {A : ℂ → F →L[ℝ] F}
    {D : ℂ → ℂ →L[ℝ] F} (hA : AEStronglyMeasurable A μ) (hD : AEStronglyMeasurable D μ) :
    AEStronglyMeasurable (crExpression A D) μ :=
  let ev : (F →L[ℝ] F) →L[ℝ] F →L[ℝ] F :=
    (ContinuousLinearMap.apply ℝ F : F →L[ℝ] (F →L[ℝ] F) →L[ℝ] F).flip
  (hD.apply_continuousLinearMap 1).add
    (ev.aestronglyMeasurable_comp₂ hA (hD.apply_continuousLinearMap I))

omit [CompleteSpace F] in
private theorem norm_crExpression_le {A : ℂ → F →L[ℝ] F} {δ : ℝ≥0} {z : ℂ}
    (hA : ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) (D : ℂ → ℂ →L[ℝ] F) :
    ‖crExpression A D z‖ ≤ (2 + (δ : ℝ)) * ‖D z‖ := by
  have h1 : ‖D z 1‖ ≤ ‖D z‖ := by simpa using (D z).le_opNorm (1 : ℂ)
  have hI : ‖D z I‖ ≤ ‖D z‖ := by simpa using (D z).le_opNorm I
  have hAt (w : F) : ‖A z w‖ ≤ (1 + (δ : ℝ)) * ‖w‖ := by
    have h := norm_le_norm_add_norm_sub (I • w) (A z w)
    rw [norm_smul, norm_I, one_mul, norm_sub_rev] at h
    simpa only [add_mul, one_mul] using h.trans (add_le_add_right (hA w) _)
  calc
    ‖crExpression A D z‖ ≤ ‖D z 1‖ + ‖A z (D z I)‖ := norm_add_le _ _
    _ ≤ ‖D z‖ + (1 + (δ : ℝ)) * ‖D z‖ :=
      add_le_add h1 ((hAt _).trans (mul_le_mul_of_nonneg_left hI (by positivity)))
    _ = (2 + (δ : ℝ)) * ‖D z‖ := by ring

/-- A compact subset of an open set has an open neighbourhood with a uniform margin. -/
private theorem exists_open_with_margin {U K : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∃ ε > 0, ∀ z ∈ V, closedBall z ε ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_cthickening_subset_open hU hKU
  let V := thickening (ε / 2) K
  have hVo : IsOpen V := isOpen_thickening
  have hKV : K ⊆ V := self_subset_thickening (half_pos hε) K
  have hball (z : ℂ) (hz : z ∈ V) : closedBall z (ε / 2) ⊆ U := by
    obtain ⟨x, hx, hxz⟩ := mem_thickening_iff.1 hz
    intro w hw
    apply hεU
    apply thickening_subset_cthickening
    exact mem_thickening_iff.2 ⟨x, hx, (dist_triangle w z x).trans_lt
      (by rw [mem_closedBall] at hw; linarith)⟩
  have hVU : V ⊆ U := fun z hz ↦ hball z hz (mem_closedBall_self (half_pos hε).le)
  exact ⟨V, hVo, hKV, hVU, ε / 2, half_pos hε, hball⟩

omit [CompleteSpace F] in
private theorem eLpNorm_half_smul_le (g : ℂ → F) (p : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm ((2 : ℂ)⁻¹ • g) p μ ≤ eLpNorm g p μ := by
  rw [eLpNorm_const_smul]
  apply mul_le_of_le_one_left'
  rw [← ofReal_norm ((2 : ℂ)⁻¹), norm_inv, Complex.norm_two]
  norm_num

/-- Interior estimate for the strong Sobolev reading of `∂ₛu + A ∂ₜu = f`. The coefficient is a
measurable family of real-linear maps within a fixed distance of multiplication by `I`.
The threshold depends only on the exponent and target. The estimate holds on compact subsets
of the domain, in particular on every smaller concentric disc. -/
theorem exists_eLpNorm_weakFDeriv_le_of_near_I_smul {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ ⦃U : Opens ℂ⦄ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ U →
      ∃ C : ℝ≥0, ∀ (u f : ℂ → F) (D : ℂ → ℂ →L[ℝ] F) (A : ℂ → F →L[ℝ] F),
        HasWeakFDerivOn volume U u D → MemLp u p (volume.restrict U) →
        MemLp D p (volume.restrict U) → AEStronglyMeasurable A (volume.restrict U) →
        (∀ z ∈ U, ∀ w, ‖A z w - I • w‖ ≤ δ * ‖w‖) →
        (∀ᵐ z ∂volume.restrict U, D z 1 + A z (D z I) = f z) →
        eLpNorm D p (volume.restrict K) ≤
          C * (eLpNorm f p (volume.restrict U) + eLpNorm u p (volume.restrict U)) := by
  obtain ⟨δ, hδ, hEstimate⟩ :=
    exists_eLpNorm_fderiv_le_of_norm_sub_I_smul_le (F := F) hp hp_top
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  refine ⟨δ, hδ, fun U K hK hKU ↦ ?_⟩
  obtain ⟨V, hVo, hKV, hVU, ε, hε, hball⟩ := exists_open_with_margin hK U.isOpen hKU
  obtain ⟨C, hC⟩ := hEstimate hVo hK hKV 0
  refine ⟨C, fun u f D A hD hu hDp hA hAδ heq ↦ ?_⟩
  let μ := (volume : Measure ℂ).restrict V
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono_set _ hVU
  have hKm : volume.restrict K ≤ μ := Measure.restrict_mono_set _ hKV
  have hAV : AEStronglyMeasurable A μ := hA.mono_measure hμ
  have ha (z : ℂ) (hz : z ∈ V) := hAδ z (hVU hz)
  obtain ⟨v, hv, hvLp, hvlim, hDlim⟩ :=
    exists_smooth_tendsto_weakFDeriv hp.le hp_top hVo.measurableSet hVU hε hball hD hu hDp
  have hDlimK : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - D) p (volume.restrict K))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDlim
      (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_mono_measure _ hKm)
  have hnorm (E : ℂ → ℂ →L[ℝ] F) : ∀ᵐ z ∂μ,
      ‖crExpression A E z‖ ≤ (2 + (δ : ℝ)) * ‖E z‖ :=
    (ae_restrict_mem hVo.measurableSet).mono fun z hz ↦ norm_crExpression_le (ha z hz) E
  have hmem (E : ℂ → ℂ →L[ℝ] F) (hE : MemLp E p μ) : MemLp (crExpression A E) p μ :=
    hE.of_le_mul (aestronglyMeasurable_crExpression hAV hE.aestronglyMeasurable) (hnorm E)
  have hflim : Tendsto (fun n ↦ eLpNorm (crExpression A (fderiv ℝ (v n)) -
      crExpression A D) p μ) atTop (𝓝 0) := by
    have hlim := ENNReal.Tendsto.const_mul hDlim
      (a := ENNReal.ofReal (2 + (δ : ℝ))) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← crExpression_sub]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hmem _ ((hvLp n).2.sub (hDp.mono_measure hμ))).aestronglyMeasurable (hnorm _) _
  have he (n : ℕ) : eLpNorm (fderiv ℝ (v n)) p (volume.restrict K) ≤
      C * (eLpNorm (crExpression A (fderiv ℝ (v n))) p μ + eLpNorm (v n) p μ) := by
    refine (hC (v n) A 0 (hv n).contDiffOn ha (by simp)).trans ?_
    simp only [Pi.zero_apply, zero_apply, add_zero]
    gcongr
    exact eLpNorm_half_smul_le (crExpression A (fderiv ℝ (v n))) p μ
  have hleft := tendsto_eLpNorm_of_sub (fun n ↦ (hvLp n).2.mono_measure hKm)
    (hDp.mono_measure (hKm.trans hμ)) hDlimK
  have hright := (tendsto_eLpNorm_of_sub (fun n ↦ hmem _ (hvLp n).2)
    (hmem _ (hDp.mono_measure hμ)) hflim).add
      (tendsto_eLpNorm_of_sub (fun n ↦ (hvLp n).1) (hu.mono_measure hμ) hvlim)
  refine (le_of_tendsto_of_tendsto hleft
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp hright)
    (.of_forall he)).trans ?_
  have heqV : crExpression A D =ᵐ[μ] f := heq.filter_mono (ae_mono hμ)
  rw [eLpNorm_congr_ae heqV]
  gcongr

end TauCeti
