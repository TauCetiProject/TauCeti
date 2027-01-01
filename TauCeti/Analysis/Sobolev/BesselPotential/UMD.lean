/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Cpow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Fourier.Multiplier.ImaginaryPower
import TauCeti.Analysis.Normed.Group.UniformConvergence
import TauCeti.Analysis.Sobolev.BesselPotential.AnalyticFamily
import TauCeti.Analysis.Sobolev.BesselPotential.BoundedImaginaryPowers
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Indicator

/-!
# Bessel potentials of complex order on UMD spaces

For a complex UMD space `X` and `1 < p < ∞`, the powers `J^w` of the Japanese bracket
act on `Lᵖ(E; X)` for `re w ≤ 0`. Their norms grow at most like `(1 + |im w|) ^ dim E`,
uniformly in the real part. This gives the boundary estimates for complex interpolation
of Bessel-potential spaces. The family is strongly continuous up to the imaginary axis
and holomorphic in the interior.

The isotropic Mihlin theorem bounds imaginary powers uniformly in the shift, including
the homogeneous case. Contractivity of the real potentials then gives the full estimate.
On scalar functions times a fixed vector,
dependence on the order reduces to the scalar case of
`BesselPotentialSpace.besselPotentialNonposCLM`. Local uniform bounds allow passage
from these functions to arbitrary Bochner inputs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.5–5.6.
-/

public section

open MeasureTheory Module TemperedDistribution BesselPotentialSpace Filter Set Topology
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On one-dimensional ranges the scalar analytic family suffices, without UMD. -/
private theorem continuousOn_and_differentiableOn_besselPotential_compLp
    (hp : 1 < p) (ht : p ≠ ∞)
    {J : ℂ → Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E)}
    (hJ : ∀ w : ℂ, w.re ≤ 0 → ∀ f, (J w f : 𝓢'(E, X)) =
      fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X)))
    (L : ℂ →L[ℂ] X) (g : Lp ℂ p (volume : Measure E)) :
    ContinuousOn (fun w ↦ J w (L.compLp g)) {w | w.re ≤ 0} ∧
      DifferentiableOn ℂ (fun w ↦ J w (L.compLp g)) {w | w.re < 0} := by
  let u := (toLpₗᵢ E ℂ 0 p).symm g
  let T : H^{0, p}(E, ℂ) →L[ℂ] Lp X p (volume : Measure E) :=
    L.compLpL p volume ∘L inclusionLp le_rfl
  have he (w : ℂ) (hw : w.re ≤ 0) :
      J w (L.compLp g) = T (besselPotentialNonposCLM hp ht w u) := by
    apply Lp.toTemperedDistribution_injective
    beta_reduce
    rw [hJ w hw]
    ext φ
    simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compLpL_apply,
      Lp.toTemperedDistribution_compLp_apply, toTemperedDistribution_inclusionLp,
      toDistr_besselPotentialNonposCLM hw, u, toDistr_toLpₗᵢ_zero_symm_apply,
      fourierMultiplierCLM_apply_apply]
  exact ⟨(T.continuous.comp_continuousOn (continuousOn_besselPotentialNonposCLM_apply
    (hp := hp) (hp_top := ht) u)).congr he,
    (T.differentiable.comp_differentiableOn (differentiableOn_besselPotentialNonposCLM_apply
      (hp := hp) (hp_top := ht) u)).congr fun w (hw : w.re < 0) ↦ he w hw.le⟩

/-- **Complex powers of the Japanese bracket on UMD spaces.** For `1 < p < ∞`, the
operators `J^w` on Bochner `Lᵖ` are strongly continuous on `re w ≤ 0` and strongly
holomorphic on `re w < 0`. The polynomial norm bound is uniform in the real part.
The action on tempered distributions uniquely specifies each operator on the closed
half-plane. -/
theorem exists_besselPotential_analyticFamily_of_beta_ne_top (hp : 1 < p) (ht : p ≠ ∞)
    (hX : UMD.beta ℝ X p ≠ ∞) :
    ∃ (J : ℂ → Lp X p (volume : Measure E) →L[ℂ] Lp X p (volume : Measure E)) (C : ℝ≥0),
      (∀ w : ℂ, w.re ≤ 0 → ∀ f, (J w f : 𝓢'(E, X)) =
        fourierMultiplierCLM X (japaneseBracketCpow w) (f : 𝓢'(E, X))) ∧
      (∀ f, ContinuousOn (fun w ↦ J w f) {w | w.re ≤ 0} ∧
        DifferentiableOn ℂ (fun w ↦ J w f) {w | w.re < 0}) ∧
      ∀ w : ℂ, w.re ≤ 0 → ‖J w‖ ≤ C * (1 + |w.im|) ^ finrank ℝ E := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierBound_add_norm_sq_cpow_mul_I (E := E) hp ht hX
  specialize hC 1 zero_le_one
  simp only [← japaneseBracketCpow_def] at hC
  choose! J hJ hnorm using fun (w : ℂ) (hw : w.re ≤ 0) ↦
    (hC w.im).exists_besselPotentialLpCLM ht hw
  let B (w : ℂ) := (C : ℝ) * (1 + |w.im|) ^ finrank ℝ E
  have hb (w : ℂ) (hw : w.re ≤ 0) : ‖J w‖ ≤ B w := by
    simpa only [B, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
      Real.norm_eq_abs] using hnorm w hw
  refine ⟨J, C, hJ, ?_, hb⟩
  intro u
  induction u using Lp.induction ht with
  | indicatorConst x hs hμ =>
    simpa only [Lp.simpleFunc.coe_indicatorConst, ContinuousLinearMap.compLp_indicatorConstLp,
      ContinuousLinearMap.toSpanSingleton_apply_one] using
      continuousOn_and_differentiableOn_besselPotential_compLp hp ht hJ
        (ContinuousLinearMap.toSpanSingleton ℂ x) (indicatorConstLp p hs hμ.ne 1)
  | add _ _ _ h₁ h₂ =>
    simp only [map_add]
    exact ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  | isClosed =>
    apply isSeqClosed_iff_isClosed.mp
    intro g f hg hf
    have hlim : TendstoLocallyUniformlyOn (fun n w ↦ J w (g n)) (fun w ↦ J w f)
        atTop {w | w.re ≤ 0} := by
      refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun z _ ↦ ?_
      have hc : Continuous B := by
        unfold B
        fun_prop
      refine ⟨{w | w.re ≤ 0} ∩ {w | B w < B z + 1}, inter_mem_nhdsWithin _
        (hc.continuousAt.eventually (gt_mem_nhds (lt_add_one (B z)))), ?_⟩
      apply tendstoUniformlyOn_of_norm_sub_le
        (u := fun n ↦ (B z + 1) * ‖g n - f‖)
      · simpa only [mul_zero] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul (B z + 1)
      · refine .of_forall fun n w hw ↦ ?_
        rw [← map_sub]
        exact (J w).le_of_opNorm_le ((hb w hw.1).trans hw.2.le) _
    have hi : {w : ℂ | w.re < 0} ⊆ {w | w.re ≤ 0} := by
      simp only [subset_def, mem_ofPred_eq]
      exact fun _ hw ↦ hw.le
    exact ⟨hlim.continuousOn (.of_forall fun n ↦ (hg n).1),
      (hlim.mono hi).differentiableOn
        (.of_forall fun n ↦ (hg n).2) (isOpen_lt Complex.continuous_re continuous_const)⟩

end TauCeti
