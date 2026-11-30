/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Group.Convolution.Fubini
import TauCeti.MeasureTheory.Group.Measure

/-!
# Pointwise Bochner formulas for twisted `L¹` convolution and involution

For a locally compact group `G`, a possibly nonunital (or zero) C⋆-algebra `A`, and a left-invariant
Borel measure `μ` finite on compact sets and inner regular on sets of finite measure with
`μ.inv ≪ μ` (in particular any inner regular or regular Haar measure via
`MeasureTheory.Measure.inv_absolutelyContinuous_of_innerRegular` and
`MeasureTheory.Measure.inv_absolutelyContinuous_of_regular`, without any σ-finiteness, second
countability, or Hausdorff separation assumption), the abstract twisted `L¹` convolution
`TauCeti.CStarAction.convolutionL1` and twisted `L¹` involution
`TauCeti.CStarAction.twistedInvolutionL1` on `Lp A 1 μ` are represented almost everywhere on
integrable functions `f, g : G → A` by the pointwise Bochner formulas

* `(α.twistedConvolutionFun μ f g) s = ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ`, and
* `(α.twistedInvolutionFun f) s = c(s) • α s (star (f s⁻¹))`,

where `c = MeasureTheory.Measure.modularCharacter` is Mathlib's modular character
(the factor in `Measure.map (· * g) ν = c(g) • ν` for a regular left Haar measure `ν`, equal to
`Δ⁻¹` in Williams' normalization). The unbundled pointwise formulas
`TauCeti.CStarAction.twistedConvolutionFun` and `TauCeti.CStarAction.twistedInvolutionFun` and
their algebraic laws live in `TauCeti.Analysis.CStarAlgebra.Action.Convolution.Basic` and
`TauCeti.Analysis.CStarAlgebra.Action.Involution`, respectively. No global Fubini or
second-countability hypotheses are required on non-σ-compact groups.

## Main statements

* `TauCeti.CStarAction.ae_integrable_twistedConvolutionFun_integrand`,
  `TauCeti.CStarAction.integrable_twistedConvolutionFun`,
  `TauCeti.CStarAction.convolutionL1_toL1_eq_twistedConvolutionFun`,
  `TauCeti.CStarAction.convolutionL1_toL1_ae_eq_twistedConvolutionFun`, and
  `TauCeti.CStarAction.coeFn_convolutionL1`: on a locally compact group with
  a left-invariant Borel measure finite on compact sets, inner regular with respect to compact sets
  on finite-measure sets, and satisfying `μ.inv ≪ μ` (with no second-countability assumption on
  `G`), the twisted convolution integrand is a.e. integrable, `twistedConvolutionFun` is
  integrable, and it represents `convolutionL1` almost everywhere.
* `TauCeti.CStarAction.lintegral_eNorm_twistedInvolution`,
  `TauCeti.CStarAction.integrable_twistedInvolutionFun`,
  `TauCeti.CStarAction.twistedInvolutionL1_toL1_eq_twistedInvolutionFun`,
  `TauCeti.CStarAction.coeFn_twistedInvolutionL1`, and
  `TauCeti.CStarAction.twistedInvolutionL1_trivial`: on a locally compact group with a
  left-invariant Borel measure finite on compact sets, twisted involution preserves the `ℝ≥0∞` `L¹`
  norm on `C_c(G, A)`; additionally assuming compact inner regularity on finite-measure sets and
  `μ.inv ≪ μ` (without `[μ.Regular]`), it sends integrable functions to integrable functions with
  the same `L¹` norm and represents `twistedInvolutionL1` almost everywhere, and it specializes to
  `star ∘ MeasureTheory.Lp.modularInversion` for the trivial action on a regular Haar measure.

## References

* Dana Williams, *Crossed Products of C*-Algebras*, Mathematical Surveys and Monographs **134**,
  American Mathematical Society (2007), Chapter 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory Topology
open scoped CompactlySupported ENNReal NNReal

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

/-! ### Bochner twisted convolution and involution for left-invariant measures with `μ.inv ≪ μ` -/

section InvAbsolutelyContinuous

variable [MeasurableSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  (α : CStarAction G A) {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

omit [Group G] [MeasurableSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.InnerRegularCompactLTTop] in
private theorem eNorm_partial_sum_le_tsum {u φ : ℕ → C_c(G, A)}
    (hsum : ∀ n, ∑ i ∈ Finset.range (n + 1), u i = φ n) (n : ℕ) (x : G) :
    ‖φ n x‖ₑ ≤ ∑' i, ‖u i x‖ₑ := by
  rw [← hsum n, CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply]
  exact (eNorm_sum_le _ _).trans (sum_le_tsum (Finset.range (n + 1)))

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
  [μ.IsMulLeftInvariant] in
/-- Identify an `L¹` limit `F` with the `L¹` class of a pointwise a.e. limit `h_lim` of integrable
functions `h n` whose `L¹` classes converge to `F`. -/
private theorem integrable_and_eq_toL1_of_tendsto {E : Type*} [NormedAddCommGroup E]
    {h : ℕ → G → E} {h_lim : G → E} {F : Lp E 1 μ}
    (hh_int : ∀ n, Integrable (h n) μ)
    (hL1 : Tendsto (fun n => (hh_int n).toL1 (h n)) atTop (𝓝 F))
    (hae : ∀ᵐ s ∂μ, Tendsto (fun n => h n s) atTop (𝓝 (h_lim s))) :
    ∃ hh : Integrable h_lim μ, F = hh.toL1 h_lim := by
  obtain ⟨ns, hns, hns_ae⟩ :=
    ((tendstoInMeasure_of_tendsto_Lp hL1).congr_left fun n =>
      (hh_int n).coeFn_toL1).exists_seq_tendsto_ae
  have h_eq : (F : G → E) =ᵐ[μ] h_lim := by
    filter_upwards [hns_ae, hae] with s hs_lim hlim_s
    exact tendsto_nhds_unique hs_lim (hlim_s.comp hns.tendsto_atTop)
  have hh : Integrable h_lim μ := (L1.integrable_coeFn F).congr h_eq
  exact ⟨hh, Lp.ext (h_eq.trans hh.coeFn_toL1.symm)⟩

omit [LocallyCompactSpace G] [μ.InnerRegularCompactLTTop] in
/-- Measurability and finite `L¹` integral of the convolved majorant for telescopic `C_c(G, A)`
series `u` and `v`. -/
private theorem measurable_and_lintegral_ne_top_majorant {u v : ℕ → C_c(G, A)}
    (hu_fin : (∑' k, ∫⁻ r, ‖u k r‖ₑ ∂μ) ≠ ∞)
    (hv_fin : (∑' k, ∫⁻ s, ‖v k s‖ₑ ∂μ) ≠ ∞) :
    Measurable (fun s => ∫⁻ r, (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ ∂μ) ∧
      ∫⁻ s, (∫⁻ r, (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ ∂μ) ∂μ ≠ ∞ := by
  let W : G → ℝ≥0∞ := fun s => ∑' p : ℕ × ℕ, ∫⁻ r, ‖u p.1 r‖ₑ * ‖v p.2 (r⁻¹ * s)‖ₑ ∂μ
  have hW_meas_term (p : ℕ × ℕ) :
      Measurable fun s => ∫⁻ r, ‖u p.1 r‖ₑ * ‖v p.2 (r⁻¹ * s)‖ₑ ∂μ := by
    simp_rw [lintegral_eNorm_mul_inv_mul_eq_ofReal_integral μ (map_continuous (u p.1))
      (u p.1).hasCompactSupport (map_continuous (v p.2))]
    exact ENNReal.measurable_ofReal.comp (continuous_integral_norm_mul_inv_mul μ
      (map_continuous (u p.1)) (u p.1).hasCompactSupport (map_continuous (v p.2))).measurable
  have hW_fin : ∫⁻ s, W s ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun p => (hW_meas_term p).aemeasurable]
    simp_rw [fun p : ℕ × ℕ => lintegral_lintegral_eNorm_mul_inv_mul μ μ
      (map_continuous (u p.1)) (u p.1).hasCompactSupport
      (map_continuous (v p.2)) (v p.2).hasCompactSupport]
    rw [tsum_prod' (f := fun p : ℕ × ℕ => (∫⁻ r, ‖u p.1 r‖ₑ ∂μ) * ∫⁻ s, ‖v p.2 s‖ₑ ∂μ)]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact (ENNReal.mul_lt_top hu_fin.lt_top hv_fin.lt_top).ne
  have hW_eq : W = fun s => ∫⁻ r, (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ ∂μ := by
    ext s
    have hterm_meas (p : ℕ × ℕ) : AEMeasurable (fun r => ‖u p.1 r‖ₑ * ‖v p.2 (r⁻¹ * s)‖ₑ) μ :=
      ((u p.1).continuous.eNorm.measurable.mul
        ((v p.2).continuous.eNorm.measurable.comp (measurable_inv.mul_const s))).aemeasurable
    dsimp only [W]
    rw [← lintegral_tsum hterm_meas]
    congr 1 with r
    rw [tsum_prod' (f := fun p : ℕ × ℕ => ‖u p.1 r‖ₑ * ‖v p.2 (r⁻¹ * s)‖ₑ)]
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [← hW_eq]
  exact ⟨Measurable.tsum hW_meas_term, hW_fin⟩

omit [LocallyCompactSpace G] [μ.InnerRegularCompactLTTop] in
/-- For `μ`-almost every `s`, finiteness of the convolved majorant yields integrability of the
limit integrand `r ↦ f r * α r (g (r⁻¹ * s))` and pointwise convergence of
`α.convolution μ (φ n) (ψ n) s` to `α.twistedConvolutionFun μ f g s`. -/
private theorem ae_integrable_and_tendsto_convolution (hinv : μ.inv ≪ μ)
    {f g : G → A} {φ u ψ v : ℕ → C_c(G, A)}
    (hsum_u : ∀ n, ∑ i ∈ Finset.range (n + 1), u i = φ n)
    (hsum_v : ∀ n, ∑ j ∈ Finset.range (n + 1), v j = ψ n)
    (hW_meas : Measurable fun s => ∫⁻ r, (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ ∂μ)
    (hW_fin : ∫⁻ s, (∫⁻ r, (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ ∂μ) ∂μ ≠ ∞)
    (hφ_ae : ∀ᵐ r ∂μ, Tendsto (fun n => φ n r) atTop (𝓝 (f r)))
    (hψ_ae : ∀ᵐ t ∂μ, Tendsto (fun n => ψ n t) atTop (𝓝 (g t))) :
    ∀ᵐ s ∂μ,
      Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ ∧
        Tendsto (fun n => α.convolution μ (φ n) (ψ n) s) atTop
          (𝓝 (α.twistedConvolutionFun μ f g s)) := by
  have hU_meas : Measurable fun r => ∑' i, ‖u i r‖ₑ :=
    Measurable.tsum fun i => (u i).continuous.eNorm.measurable
  have hV_meas : Measurable fun t => ∑' j, ‖v j t‖ₑ :=
    Measurable.tsum fun j => (v j).continuous.eNorm.measurable
  filter_upwards [ae_lt_top hW_meas hW_fin] with s hs
  let D : G → ℝ≥0∞ := fun r => (∑' i, ‖u i r‖ₑ) * ∑' j, ‖v j (r⁻¹ * s)‖ₑ
  have hDs_meas : Measurable D := hU_meas.mul (hV_meas.comp (measurable_inv.mul_const s))
  have hDs_fin : ∫⁻ r, D r ∂μ ≠ ∞ := hs.ne
  have hDs_int : Integrable (fun r => (D r).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hDs_meas.aemeasurable hDs_fin
  have hψ_s := (μ.quasiMeasurePreserving_inv_mul_of_inv_absolutelyContinuous hinv s).ae hψ_ae
  have hr_lim : ∀ᵐ r ∂μ,
      Tendsto (fun n => φ n r * α r (ψ n (r⁻¹ * s))) atTop (𝓝 (f r * α r (g (r⁻¹ * s)))) := by
    filter_upwards [hφ_ae, hψ_s] with r hfr hgr
    exact hfr.mul (((StarAlgEquiv.isometry (α r)).continuous.tendsto _).comp hgr)
  have hr_bound (n : ℕ) : ∀ᵐ r ∂μ, ‖φ n r * α r (ψ n (r⁻¹ * s))‖ ≤ (D r).toReal := by
    filter_upwards [ae_lt_top hDs_meas hDs_fin] with r hr
    rw [← ENNReal.ofReal_le_iff_le_toReal hr.ne, ofReal_norm]
    refine (TauCeti.eNorm_mul_le _ _).trans ?_
    simpa only [StarAlgEquiv.eNorm_map] using
      mul_le_mul' (eNorm_partial_sum_le_tsum hsum_u n r)
        (eNorm_partial_sum_le_tsum hsum_v n (r⁻¹ * s))
  have hr_meas : AEStronglyMeasurable (fun r => f r * α r (g (r⁻¹ * s))) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (α.integrable_integrand (φ n) (ψ n) μ s).aestronglyMeasurable) hr_lim
  refine ⟨⟨hr_meas, hasFiniteIntegral_of_dominated_convergence hDs_int.2 hr_bound hr_lim⟩, ?_⟩
  simpa only [convolution_apply, twistedConvolutionFun_apply] using
    tendsto_integral_of_dominated_convergence (fun r => (D r).toReal)
      (fun n => (α.integrable_integrand (φ n) (ψ n) μ s).aestronglyMeasurable)
      hDs_int hr_bound hr_lim

-- Expand `L¹` approximations into telescopic series in `C_c(G, A)` and exchange integration on
-- each compactly supported term to avoid global Fubini or second-countability assumptions.
private theorem twistedConvolutionFun_core (hinv : μ.inv ≪ μ) {f g : G → A}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ) ∧
      ∃ hh : Integrable (α.twistedConvolutionFun μ f g) μ,
        α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =
          hh.toL1 (α.twistedConvolutionFun μ f g) := by
  -- 1. Approximate `f` and `g` in `L¹` and a.e. by telescopic `C_c` series, and control the
  -- convolved `L¹` majorant.
  obtain ⟨φ, u, hsum_u, hφ_L1, hφ_ae, hu_fin⟩ := hf.exists_sum_compactlySupported_tendsto
  obtain ⟨ψ, v, hsum_v, hψ_L1, hψ_ae, hv_fin⟩ := hg.exists_sum_compactlySupported_tendsto
  obtain ⟨hW_meas, hW_fin⟩ := measurable_and_lintegral_ne_top_majorant hu_fin hv_fin
  -- 2. Apply dominated convergence in `r` for a.e. `s`.
  have hconv_ae :=
    α.ae_integrable_and_tendsto_convolution hinv hsum_u hsum_v hW_meas hW_fin hφ_ae hψ_ae
  -- 3. Identify the `L¹` limit with `twistedConvolutionFun` via convergence in measure.
  have hmul_tendsto :
      Tendsto (fun n => α.convolutionL1 μ ((φ n).integrable.toL1 (φ n))
          ((ψ n).integrable.toL1 (ψ n))) atTop
        (𝓝 (α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g))) :=
    ((α.convolutionL1 μ).continuous₂.tendsto (hf.toL1 f, hg.toL1 g)).comp
      (hφ_L1.prodMk_nhds hψ_L1)
  have hmul_eq (n : ℕ) :
      α.convolutionL1 μ ((φ n).integrable.toL1 (φ n)) ((ψ n).integrable.toL1 (ψ n)) =
        (α.convolution μ (φ n) (ψ n)).integrable.toL1 (α.convolution μ (φ n) (ψ n)) := by
    rw [← CompactlySupportedContinuousMap.toLp_one_eq_toL1 ℂ,
      ← CompactlySupportedContinuousMap.toLp_one_eq_toL1 ℂ, α.convolutionL1_toLp,
      CompactlySupportedContinuousMap.toLp_one_eq_toL1 ℂ]
  simp_rw [hmul_eq] at hmul_tendsto
  exact ⟨hconv_ae.mono fun _ h => h.1, integrable_and_eq_toL1_of_tendsto
    (fun n => (α.convolution μ (φ n) (ψ n)).integrable) hmul_tendsto
    (hconv_ae.mono fun _ h => h.2)⟩

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`
(for instance via `Measure.inv_absolutelyContinuous_of_innerRegular` or
`Measure.inv_absolutelyContinuous_of_regular`), the twisted convolution integrand
`r ↦ f r * α r (g (r⁻¹ * s))` is `μ`-integrable for `μ`-almost every `s`. -/
theorem ae_integrable_twistedConvolutionFun_integrand
    (hinv : μ.inv ≪ μ) {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∀ᵐ s ∂μ, Integrable (fun r => f r * α r (g (r⁻¹ * s))) μ :=
  (α.twistedConvolutionFun_core hinv hf hg).1

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`,
the Bochner twisted convolution of two integrable functions is integrable. -/
theorem integrable_twistedConvolutionFun
    (hinv : μ.inv ≪ μ) {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (α.twistedConvolutionFun μ f g) μ :=
  (α.twistedConvolutionFun_core hinv hf hg).2.choose

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`,
twisted `L¹` convolution `convolutionL1` of the `L¹` classes of integrable functions agrees with
the `L¹` class of their pointwise `twistedConvolutionFun`. -/
theorem convolutionL1_toL1_eq_twistedConvolutionFun
    (hinv : μ.inv ≪ μ) {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =
      (α.integrable_twistedConvolutionFun hinv hf hg).toL1 (α.twistedConvolutionFun μ f g) :=
  (α.twistedConvolutionFun_core hinv hf hg).2.choose_spec

/-- Submultiplicativity of the `L¹` norm for `twistedConvolutionFun` of integrable functions on a
locally compact group with a left-invariant Borel measure `μ` finite on compact sets, inner regular
with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`. -/
theorem integral_norm_twistedConvolutionFun_le
    (hinv : μ.inv ≪ μ) {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ s, ‖α.twistedConvolutionFun μ f g s‖ ∂μ ≤ (∫ s, ‖f s‖ ∂μ) * ∫ s, ‖g s‖ ∂μ := by
  have hint := α.integrable_twistedConvolutionFun hinv hf hg
  rw [← L1.norm_of_fun_eq_integral_norm hint, ← L1.norm_of_fun_eq_integral_norm hf,
    ← L1.norm_of_fun_eq_integral_norm hg,
    ← α.convolutionL1_toL1_eq_twistedConvolutionFun hinv hf hg]
  exact α.norm_convolutionL1_apply_le _ _

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`
(with no second-countability assumption on `G`), `convolutionL1` of the `L¹` classes of integrable
functions `f` and `g` is represented `μ`-almost everywhere by `α.twistedConvolutionFun μ f g`. -/
theorem convolutionL1_toL1_ae_eq_twistedConvolutionFun
    (hinv : μ.inv ≪ μ) {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    α.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =ᵐ[μ] α.twistedConvolutionFun μ f g := by
  rw [α.convolutionL1_toL1_eq_twistedConvolutionFun hinv hf hg]
  exact Integrable.coeFn_toL1 _

/-- For arbitrary `u, v : Lp A 1 μ` on a locally compact group with a left-invariant Borel measure
`μ` finite on compact sets, inner regular with respect to compact sets on finite-measure sets, and
satisfying `μ.inv ≪ μ` (with no second-countability assumption on `G`), `α.convolutionL1 μ u v` is
represented `μ`-almost everywhere by `α.twistedConvolutionFun μ u v`. -/
theorem coeFn_convolutionL1 (hinv : μ.inv ≪ μ) (u v : Lp A 1 μ) :
    α.convolutionL1 μ u v =ᵐ[μ] α.twistedConvolutionFun μ u v := by
  have hu : (L1.integrable_coeFn u).toL1 u = u := Integrable.toL1_coeFn u (L1.integrable_coeFn u)
  have hv : (L1.integrable_coeFn v).toL1 v = v := Integrable.toL1_coeFn v (L1.integrable_coeFn v)
  conv_lhs => rw [← hu, ← hv]
  exact α.convolutionL1_toL1_ae_eq_twistedConvolutionFun hinv
    (L1.integrable_coeFn u) (L1.integrable_coeFn v)

omit [μ.InnerRegularCompactLTTop] in
/-- On a locally compact group, the twisted involution on `C_c(G, A)` preserves the `ℝ≥0∞` `L¹`
norm against any left-invariant Borel measure finite on compact sets. -/
theorem lintegral_eNorm_twistedInvolution (u : C_c(G, A)) :
    ∫⁻ s, ‖α.twistedInvolution u s‖ₑ ∂μ = ∫⁻ s, ‖u s‖ₑ ∂μ := by
  rw [← ofReal_integral_norm_eq_lintegral_eNorm (α.twistedInvolution u).integrable,
    ← ofReal_integral_norm_eq_lintegral_eNorm u.integrable]
  have h := ConvolutionAlgebra.norm_star (ConvolutionAlgebra.toConv (α := α) (μ := μ) u)
  rw [ConvolutionAlgebra.norm_eq_integral_norm, ConvolutionAlgebra.norm_eq_integral_norm,
    ConvolutionAlgebra.ofConv_star, ConvolutionAlgebra.ofConv_toConv] at h
  rw [h]

private theorem twistedInvolutionFun_core (hinv : μ.inv ≪ μ) {f : G → A} (hf : Integrable f μ) :
    ∃ hh : Integrable (α.twistedInvolutionFun f) μ,
      α.twistedInvolutionL1 μ (hf.toL1 f) = hh.toL1 (α.twistedInvolutionFun f) := by
  -- 1. Approximate `f` in `L¹` and a.e. by compactly supported continuous functions.
  obtain ⟨φ, -, -, hφ_L1, hφ_ae, -⟩ := hf.exists_sum_compactlySupported_tendsto
  -- 2. Deduce a.e. convergence along `μ.inv ≪ μ` and identify with `twistedInvolutionL1` via
  -- convergence in measure.
  have hinv_qmp : QuasiMeasurePreserving Inv.inv μ μ := ⟨measurable_inv.aemeasurable, hinv⟩
  have hlim : ∀ᵐ s ∂μ,
      Tendsto (fun n => α.twistedInvolution (φ n) s) atTop (𝓝 (α.twistedInvolutionFun f s)) := by
    filter_upwards [hinv_qmp.ae hφ_ae] with s hs
    have hcont : Continuous fun a : A => ((Measure.modularCharacter s : ℝ) : ℂ) • α s (star a) :=
      continuous_const.smul ((StarAlgEquiv.isometry (α s)).continuous.comp continuous_star)
    simpa only [Function.comp_def, twistedInvolution_apply, twistedInvolutionFun_apply] using
      (hcont.tendsto (f s⁻¹)).comp hs
  have hstar_tendsto :
      Tendsto (fun n => α.twistedInvolutionL1 μ ((φ n).integrable.toL1 (φ n))) atTop
        (𝓝 (α.twistedInvolutionL1 μ (hf.toL1 f))) :=
    ((α.twistedInvolutionL1 μ).continuous.tendsto (hf.toL1 f)).comp hφ_L1
  have hstar_eq (n : ℕ) :
      α.twistedInvolutionL1 μ ((φ n).integrable.toL1 (φ n)) =
        (α.twistedInvolution (φ n)).integrable.toL1 (α.twistedInvolution (φ n)) := by
    rw [← CompactlySupportedContinuousMap.toLp_one_eq_toL1 ℂ, α.twistedInvolutionL1_toLp,
      CompactlySupportedContinuousMap.toLp_one_eq_toL1 ℂ]
  simp_rw [hstar_eq] at hstar_tendsto
  exact integrable_and_eq_toL1_of_tendsto (fun n => (α.twistedInvolution (φ n)).integrable)
    hstar_tendsto hlim

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`,
the twisted involution `twistedInvolutionFun f` of an integrable function `f` is integrable. -/
theorem integrable_twistedInvolutionFun
    (hinv : μ.inv ≪ μ) {f : G → A} (hf : Integrable f μ) :
    Integrable (α.twistedInvolutionFun f) μ :=
  (α.twistedInvolutionFun_core hinv hf).choose

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`,
twisted `L¹` involution `twistedInvolutionL1` of the `L¹` class of an integrable function agrees
with the `L¹` class of `twistedInvolutionFun`. -/
theorem twistedInvolutionL1_toL1_eq_twistedInvolutionFun
    (hinv : μ.inv ≪ μ) {f : G → A} (hf : Integrable f μ) :
    α.twistedInvolutionL1 μ (hf.toL1 f) =
      (α.integrable_twistedInvolutionFun hinv hf).toL1 (α.twistedInvolutionFun f) :=
  (α.twistedInvolutionFun_core hinv hf).choose_spec

/-- On a locally compact group with a left-invariant Borel measure `μ` finite on compact sets,
inner regular with respect to compact sets on finite-measure sets, and satisfying `μ.inv ≪ μ`,
the twisted involution preserves the `L¹` norm of any integrable function. -/
theorem integral_norm_twistedInvolutionFun
    (hinv : μ.inv ≪ μ) {f : G → A} (hf : Integrable f μ) :
    ∫ s, ‖α.twistedInvolutionFun f s‖ ∂μ = ∫ s, ‖f s‖ ∂μ := by
  have hint := α.integrable_twistedInvolutionFun hinv hf
  rw [← L1.norm_of_fun_eq_integral_norm hint, ← L1.norm_of_fun_eq_integral_norm hf,
    ← α.twistedInvolutionL1_toL1_eq_twistedInvolutionFun hinv hf, LinearIsometryEquiv.norm_map]

/-- For `u : Lp A 1 μ` on a locally compact group with a left-invariant Borel measure `μ` finite on
compact sets, inner regular with respect to compact sets on finite-measure sets, and satisfying
`μ.inv ≪ μ` (without assuming `[μ.Regular]`), `α.twistedInvolutionL1 μ u` is represented
`μ`-almost everywhere by `α.twistedInvolutionFun u`. -/
theorem coeFn_twistedInvolutionL1 (hinv : μ.inv ≪ μ) (u : Lp A 1 μ) :
    α.twistedInvolutionL1 μ u =ᵐ[μ] α.twistedInvolutionFun u := by
  have hu : (L1.integrable_coeFn u).toL1 u = u := Integrable.toL1_coeFn u (L1.integrable_coeFn u)
  conv_lhs => rw [← hu]
  rw [α.twistedInvolutionL1_toL1_eq_twistedInvolutionFun hinv (L1.integrable_coeFn u)]
  exact Integrable.coeFn_toL1 _

end InvAbsolutelyContinuous

section RegularHaar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

/-- For the trivial action and a regular Haar measure, `twistedInvolutionL1` is pointwise `star`
composed with `MeasureTheory.Lp.modularInversion`. -/
@[simp]
theorem twistedInvolutionL1_trivial (f : Lp A 1 μ) :
    (trivial (G := G) (A := A)).twistedInvolutionL1 μ f =
      star (Lp.modularInversion μ 1 ℂ f) := by
  refine Lp.ext ?_
  filter_upwards [(trivial (G := G) (A := A)).coeFn_twistedInvolutionL1
      (Measure.inv_absolutelyContinuous_of_regular μ) f,
    Lp.coeFn_star (Lp.modularInversion μ 1 ℂ f),
    Lp.coeFn_modularInversion (𝕜 := ℂ) f] with s h₁ h₂ h₃
  rw [h₁, twistedInvolutionFun_apply, trivial_apply, h₂, Pi.star_apply, h₃]
  simp [ENNReal.toReal_one, star_smul]

end RegularHaar

end TauCeti.CStarAction
