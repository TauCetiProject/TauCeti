/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.InteriorEstimate
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.Topology.MetricSpace.Thickening

/-!
# A first-order estimate for weak Cauchy–Riemann systems

For a complex Hilbert target and `1 < p < ∞`, a small measurable perturbation of multiplication
by `I` in `∂ₛu + A ∂ₜu` satisfies the interior `Lᵖ` estimate on an arbitrary relatively compact
subset of the coordinate domain. The equation uses an `Lᵖ` weak Fréchet derivative of `u`.
The smooth perturbation estimate passes to this reading by local mollification, with the same
coefficient in the approximating equations
(`HasWeakFDerivOn.exists_contDiff_tendsto_eLpNorm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix B.2 to B.4 (the interior `Lᵖ` estimates).
-/

public section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Topology

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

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

omit [CompleteSpace F] in
private theorem eLpNorm_half_smul_le (g : ℂ → F) (p : ℝ≥0∞) (μ : Measure ℂ) :
    eLpNorm ((2 : ℂ)⁻¹ • g) p μ ≤ eLpNorm g p μ := by
  rw [eLpNorm_const_smul]
  apply mul_le_of_le_one_left'
  rw [← ofReal_norm ((2 : ℂ)⁻¹), norm_inv, Complex.norm_two]
  norm_num

omit [CompleteSpace F] in
private theorem tendsto_eLpNorm_sub_crExpression {p : ℝ≥0∞} {μ : Measure ℂ}
    {A : ℂ → F →L[ℝ] F} {D : ℂ → ℂ →L[ℝ] F} {E : ℕ → ℂ → ℂ →L[ℝ] F} {δ : ℝ≥0}
    (hE : ∀ n, AEStronglyMeasurable (crExpression A (E n - D)) μ)
    (hbound : ∀ n, ∀ᵐ z ∂μ, ‖crExpression A (E n - D) z‖ ≤ (2 + (δ : ℝ)) * ‖(E n - D) z‖)
    (hDlim : Tendsto (fun n ↦ eLpNorm (E n - D) p μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (crExpression A (E n) - crExpression A D) p μ) atTop (𝓝 0) := by
  have hlim := ENNReal.Tendsto.const_mul hDlim
    (a := ENNReal.ofReal (2 + (δ : ℝ))) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [← crExpression_sub]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hE n) (hbound n) _

/-- Interior estimate for the strong Sobolev reading of `∂ₛu + A ∂ₜu = f`. The coefficient is a
measurable family of real-linear maps within a fixed distance of multiplication by `I`.
The threshold depends only on the exponent and target. The estimate holds on compact subsets
of the domain, in particular on every smaller concentric disc. -/
theorem exists_eLpNorm_weakFDeriv_le_of_norm_sub_I_smul_le {p : ℝ≥0∞} (hp : 1 < p)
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
  obtain ⟨ε, hε, hmargin⟩ := hK.exists_forall_closedBall_subset_of_isOpen U.isOpen hKU
  let V := thickening ε K
  have hVo : IsOpen V := isOpen_thickening
  have hKV : K ⊆ V := self_subset_thickening hε K
  have hball (z : ℂ) (hz : z ∈ V) := hmargin z (thickening_subset_cthickening ε K hz)
  have hVU : V ⊆ U := fun z hz ↦ hball z hz (mem_closedBall_self hε.le)
  obtain ⟨C, hC⟩ := hEstimate hVo hK hKV 0
  refine ⟨C, fun u f D A hD hu hDp hA hAδ heq ↦ ?_⟩
  let μ := (volume : Measure ℂ).restrict V
  have hμ : μ ≤ volume.restrict U := Measure.restrict_mono_set _ hVU
  have hKm : volume.restrict K ≤ μ := Measure.restrict_mono_set _ hKV
  have hAV : AEStronglyMeasurable A μ := hA.mono_measure hμ
  have ha (z : ℂ) (hz : z ∈ V) := hAδ z (hVU hz)
  obtain ⟨v, hv, hvLp, hvlim, hDlim⟩ :=
    hD.exists_contDiff_tendsto_eLpNorm hu hDp hp.le hp_top hVo.measurableSet hε hball
  have hDlimK : Tendsto (fun n ↦ eLpNorm (fderiv ℝ (v n) - D) p (volume.restrict K))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDlim
      (fun _ ↦ zero_le) (fun _ ↦ eLpNorm_mono_measure _ hKm)
  have hnorm (E : ℂ → ℂ →L[ℝ] F) : ∀ᵐ z ∂μ,
      ‖crExpression A E z‖ ≤ (2 + (δ : ℝ)) * ‖E z‖ :=
    (ae_restrict_mem hVo.measurableSet).mono fun z hz ↦ norm_crExpression_le (ha z hz) E
  have hmem (E : ℂ → ℂ →L[ℝ] F) (hE : MemLp E p μ) : MemLp (crExpression A E) p μ :=
    hE.of_le_mul (aestronglyMeasurable_crExpression hAV hE.aestronglyMeasurable) (hnorm E)
  have hflim := tendsto_eLpNorm_sub_crExpression
    (fun n ↦ (hmem _ ((hvLp n).2.sub (hDp.mono_measure hμ))).aestronglyMeasurable)
    (fun n ↦ hnorm (fderiv ℝ (v n) - D)) hDlim
  have he (n : ℕ) : eLpNorm (fderiv ℝ (v n)) p (volume.restrict K) ≤
      C * (eLpNorm (crExpression A (fderiv ℝ (v n))) p μ + eLpNorm (v n) p μ) := by
    refine (hC (v n) A 0 (hv n).contDiffOn ha (by simp)).trans ?_
    simp only [Pi.zero_apply, zero_apply, add_zero]
    gcongr
    exact eLpNorm_half_smul_le (crExpression A (fderiv ℝ (v n))) p μ
  have hleft := tendsto_eLpNorm_of_tendsto_eLpNorm_sub (fun n ↦ (hvLp n).2.mono_measure hKm)
    (hDp.mono_measure (hKm.trans hμ)) hDlimK
  have hright := (tendsto_eLpNorm_of_tendsto_eLpNorm_sub (fun n ↦ hmem _ (hvLp n).2)
    (hmem _ (hDp.mono_measure hμ)) hflim).add
      (tendsto_eLpNorm_of_tendsto_eLpNorm_sub (fun n ↦ (hvLp n).1) (hu.mono_measure hμ) hvlim)
  refine (le_of_tendsto_of_tendsto hleft
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).continuousAt.tendsto.comp hright)
    (.of_forall he)).trans ?_
  have heqV : crExpression A D =ᵐ[μ] f := heq.filter_mono (ae_mono hμ)
  rw [eLpNorm_congr_ae heqV]
  gcongr

end TauCeti
