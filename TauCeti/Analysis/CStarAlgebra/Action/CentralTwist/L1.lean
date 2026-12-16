/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Integrated
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.L1
import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Pointwise
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Orbit
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-!
# Bochner L¹ for a central multiplier cocycle

For a point-norm continuous action `α` and a strictly continuous central unitary cocycle `ω`,
`CentralCocycle.ConvolutionAlgebra.completionEquivL1` identifies the twisted Banach ⋆-algebra
with the Bochner space of coefficient functions. Use `ω.convolutionL1 μ` and `ω.involutionL1 μ`
for its operations on that space. Both depend on the cocycle, so they are explicit maps.
At the trivial cocycle they agree with the ordinary crossed-product operations.

For a regular left-invariant measure, the formulas on integrable representatives hold almost
everywhere, even when the group is not σ-compact. They allow calculations in the completion
using the right multiplier action in the convolution and the adjoint left action in the
involution. The integrated form of a twisted covariant pair acts by Hilbert-space vector
integrals via `TauCeti.orbitIntegralCLM`. It only requires an R₁ space and a Borel measure
inner regular on sets of finite measure, with no separability assumption on the space or
the coefficients.

The conventions follow Packer and Raeburn, *Twisted crossed products of C*-algebras*,
§2, with the modular character in the convention of `CStarAction.twistedInvolution`.
The identification and the integrated representation follow the untwisted APIs in
`TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1` and
`TauCeti.Analysis.CStarAlgebra.Action.Covariant.L1`. The twisted representation corresponds
under the identification to `CentralCovariantPair.integratedStarAlgHomL1`.
-/

public section

noncomputable section

open MeasureTheory UniformSpace Filter Topology
open scoped CompactlySupported MultiplierAlgebra CStarAlgebra ENNReal

namespace TauCeti.CStarAction

variable {G A : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A} {ω : CentralCocycle α} {μ : Measure G}

namespace CentralCocycle

namespace ConvolutionAlgebra

variable [R1Space G] [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop]

variable (ω μ) in
/-- The isometric identification of the cocycle-twisted completion with Bochner L¹. -/
def completionEquivL1 : Completion (ω.ConvolutionAlgebra μ) ≃ₗᵢ[ℂ] Lp A 1 μ :=
  (untwistLinearIsometryEquiv ω μ).completion.trans
    (CStarAction.ConvolutionAlgebra.completionEquivL1 α μ)

/-- The identification sends compactly supported functions to their a.e. classes. -/
@[simp]
theorem completionEquivL1_coe (f : ω.ConvolutionAlgebra μ) :
    completionEquivL1 ω μ f = CompactlySupportedContinuousMap.toLp 1 μ ℂ f.ofConv := by
  simp [completionEquivL1, LinearIsometryEquiv.completion_apply_coe,
    CStarAction.ConvolutionAlgebra.toL1_eq_toLp]

@[simp]
theorem completionEquivL1_symm_toLp (f : C_c(G, A)) :
    (completionEquivL1 ω μ).symm (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      (toConv f : ω.ConvolutionAlgebra μ) := by
  apply (completionEquivL1 ω μ).injective
  simp

end ConvolutionAlgebra

open CentralCocycle.ConvolutionAlgebra

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

section Algebra

variable [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

variable (ω μ) in
/-- Convolution with central multiplier twist as a continuous bilinear map on Bochner L¹. -/
def convolutionL1 : Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  let e := (completionEquivL1 ω μ).toContinuousLinearEquiv
  let m := (ContinuousLinearMap.mul ℂ (Completion (ω.ConvolutionAlgebra μ))).bilinearComp
    e.symm.toContinuousLinearMap e.symm.toContinuousLinearMap
  (ContinuousLinearMap.compL ℂ _ _ _ e.toContinuousLinearMap).comp m

variable (ω μ) in
/-- The conjugate-linear isometric involution for the central twist on Bochner L¹. -/
def involutionL1 : Lp A 1 μ ≃ₗᵢ⋆[ℂ] Lp A 1 μ :=
  ((completionEquivL1 ω μ).symm.trans (starₗᵢ ℂ)).trans (completionEquivL1 ω μ)

/-- The completion identification intertwines the two convolution products. -/
@[simp]
theorem ConvolutionAlgebra.completionEquivL1_mul (x y : Completion (ω.ConvolutionAlgebra μ)) :
    completionEquivL1 ω μ (x * y) =
      ω.convolutionL1 μ (completionEquivL1 ω μ x) (completionEquivL1 ω μ y) := by
  simp [convolutionL1]

@[simp]
theorem ConvolutionAlgebra.completionEquivL1_symm_convolutionL1 (f g : Lp A 1 μ) :
    (completionEquivL1 ω μ).symm (ω.convolutionL1 μ f g) =
      (completionEquivL1 ω μ).symm f * (completionEquivL1 ω μ).symm g := by
  apply (completionEquivL1 ω μ).injective
  simp

/-- The completion identification preserves involution. -/
@[simp]
theorem ConvolutionAlgebra.completionEquivL1_star (x : Completion (ω.ConvolutionAlgebra μ)) :
    completionEquivL1 ω μ (star x) = ω.involutionL1 μ (completionEquivL1 ω μ x) := by
  simp only [involutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

@[simp]
theorem ConvolutionAlgebra.completionEquivL1_symm_involutionL1 (f : Lp A 1 μ) :
    (completionEquivL1 ω μ).symm (ω.involutionL1 μ f) = star ((completionEquivL1 ω μ).symm f) := by
  simp only [involutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

variable (ω)

/-- The cocycle-twisted product on Bochner L¹ extends the compact-support product. -/
@[simp]
theorem convolutionL1_toLp (f g : C_c(G, A)) :
    ω.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.convolution μ f g) := by
  apply (completionEquivL1 ω μ).symm.injective
  simp [Completion.coe_mul']

/-- The cocycle-twisted involution on Bochner L¹ extends the compact-support involution. -/
@[simp]
theorem involutionL1_toLp (f : C_c(G, A)) :
    ω.involutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.involution f) := by
  apply (completionEquivL1 ω μ).symm.injective
  simp

/-- The L¹ norm is submultiplicative for the twisted product. -/
theorem norm_convolutionL1_apply_le (f g : Lp A 1 μ) :
    ‖ω.convolutionL1 μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [← (completionEquivL1 ω μ).symm.norm_map, completionEquivL1_symm_convolutionL1]
  simpa using norm_mul_le ((completionEquivL1 ω μ).symm f) ((completionEquivL1 ω μ).symm g)

variable (μ) in
/-- The bilinear norm of twisted convolution is at most one. -/
theorem norm_convolutionL1_le : ‖ω.convolutionL1 μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f g => by
    simpa using ω.norm_convolutionL1_apply_le f g

/-- Associativity of cocycle-twisted convolution on L¹. -/
theorem convolutionL1_assoc (f g h : Lp A 1 μ) :
    ω.convolutionL1 μ (ω.convolutionL1 μ f g) h =
      ω.convolutionL1 μ f (ω.convolutionL1 μ g h) := by
  apply (completionEquivL1 ω μ).symm.injective
  simp [mul_assoc]

@[simp]
theorem involutionL1_involutionL1 (f : Lp A 1 μ) : ω.involutionL1 μ (ω.involutionL1 μ f) = f := by
  apply (completionEquivL1 ω μ).symm.injective
  simp

@[simp]
theorem involutionL1_symm : (ω.involutionL1 μ).symm = ω.involutionL1 μ :=
  LinearIsometryEquiv.ext fun f =>
    (LinearIsometryEquiv.symm_apply_eq _).2 (ω.involutionL1_involutionL1 f).symm

/-- The twisted involution reverses the twisted product. -/
theorem involutionL1_convolutionL1 (f g : Lp A 1 μ) :
    ω.involutionL1 μ (ω.convolutionL1 μ f g) =
      ω.convolutionL1 μ (ω.involutionL1 μ g) (ω.involutionL1 μ f) := by
  apply (completionEquivL1 ω μ).symm.injective
  simp only [completionEquivL1_symm_involutionL1, completionEquivL1_symm_convolutionL1]
  exact star_mul ((completionEquivL1 ω μ).symm f) ((completionEquivL1 ω μ).symm g)

/-- The trivial twist recovers ordinary crossed-product convolution. -/
@[simp]
theorem one_convolutionL1 : (1 : CentralCocycle α).convolutionL1 μ = α.convolutionL1 μ := by
  ext f g : 2
  refine (CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ ℂ).induction_on₂
    (p := fun x y => (1 : CentralCocycle α).convolutionL1 μ x y = α.convolutionL1 μ x y)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) f g
  simp

/-- The trivial twist recovers ordinary crossed-product involution. -/
@[simp]
theorem one_involutionL1 : (1 : CentralCocycle α).involutionL1 μ = α.twistedInvolutionL1 μ := by
  apply LinearIsometryEquiv.ext
  intro f
  refine (CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ ℂ).induction_on
    (p := fun x => (1 : CentralCocycle α).involutionL1 μ x = α.twistedInvolutionL1 μ x)
    f (isClosed_eq (by fun_prop) (by fun_prop)) (fun x => ?_)
  simp

end Algebra

section Pointwise

variable [μ.IsMulLeftInvariant] [μ.Regular] (ω)

/-- For integrable coefficients, the right multiplier in the convolution acts on an integrable
function of `r` for almost every output point `s`. -/
theorem ae_integrable_convolution_integrand {f g : G → A} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∀ᵐ s ∂μ, Integrable (fun r => (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd
      (f r * α r (g (r⁻¹ * s)))) μ := by
  filter_upwards [α.ae_integrable_convolution_integrand hf hg] with s hs
  refine hs.mono (hs.aefinStronglyMeasurable.aestronglyMeasurable_apply_continuous
    (g := fun r => (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd)
    (fun a => by fun_prop) (.of_forall fun _ => by fun_prop)
    (.of_forall fun _ => map_zero _)) ?_
  exact .of_forall fun r => (DoubleCentralizer.norm_unitary_snd _ _).le

-- The review of #56172 motivated reusing the untwisted estimates. Applying the untwisted
-- pointwise theorem to the scalar convolution of norms gives an L¹ majorant and handles
-- localization to σ-finite supports on arbitrary locally compact groups.
private theorem exists_twistedConvolution_majorant {f g : G → A} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∃ m : Lp ℝ 1 μ, ‖m‖ ≤ ‖hf.toL1 f‖ * ‖hg.toL1 g‖ ∧
      ∀ᵐ s ∂μ, ‖twistedConvolution ω μ f g s‖ ≤ m s := by
  have hF : Integrable (fun r => (‖f r‖ : ℂ)) μ := hf.norm.ofReal
  have hG : Integrable (fun r => (‖g r‖ : ℂ)) μ := hg.norm.ofReal
  let β := trivial (G := G) (A := ℂ)
  let u := β.convolutionL1 μ (hF.toL1 _) (hG.toL1 _)
  refine ⟨Lp.normLp u, ?_, ?_⟩
  · rw [Lp.norm_normLp]
    simpa only [L1.norm_of_fun_eq_integral_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_norm] using β.norm_convolutionL1_apply_le (hF.toL1 _) (hG.toL1 _)
  filter_upwards [Lp.coeFn_normLp u, β.convolutionL1_toL1_ae_eq hF hG,
    β.ae_integrable_convolution_integrand hF hG] with s hs hu hi
  have hnorm (r : G) :
      ‖(‖f r‖ : ℂ) * β r (‖g (r⁻¹ * s)‖ : ℂ)‖ = ‖f r‖ * ‖g (r⁻¹ * s)‖ := by
    simp [β]
  have hint : Integrable (fun r => ‖f r‖ * ‖g (r⁻¹ * s)‖) μ := by
    simpa only [hnorm] using hi.norm
  rw [hs, hu]
  simp only [β, trivial_apply, ← Complex.ofReal_mul, integral_complex_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  simp only [twistedConvolution_eq_integral_fst, ω.fst_eq_snd]
  refine (norm_integral_le_of_norm_le hint (.of_forall fun r => ?_)).trans (le_abs_self _)
  simpa only [DoubleCentralizer.norm_unitary_snd, StarAlgEquiv.norm_map] using
    norm_mul_le (f r) (α r (g (r⁻¹ * s)))

private theorem exists_twistedConvolution_sub_majorant {f g u v : G → A}
    (hf : Integrable f μ) (hg : Integrable g μ) (hu : Integrable u μ) (hv : Integrable v μ) :
    ∃ m : Lp ℝ 1 μ,
      ‖m‖ ≤ ‖hf.toL1 f - hu.toL1 u‖ * ‖hg.toL1 g‖ + ‖hu.toL1 u‖ * ‖hg.toL1 g - hv.toL1 v‖ ∧
      ∀ᵐ s ∂μ, ‖twistedConvolution ω μ f g s - twistedConvolution ω μ u v s‖ ≤ m s := by
  obtain ⟨a, ha, ha'⟩ := ω.exists_twistedConvolution_majorant (hf.sub hu) hg
  obtain ⟨b, hb, hb'⟩ := ω.exists_twistedConvolution_majorant hu (hg.sub hv)
  rw [Integrable.toL1_sub _ _ hf hu] at ha
  rw [Integrable.toL1_sub _ _ hg hv] at hb
  refine ⟨a + b, (norm_add_le _ _).trans (add_le_add ha hb), ?_⟩
  filter_upwards [ha', hb', Lp.coeFn_add a b,
    ω.ae_integrable_convolution_integrand hf hg, ω.ae_integrable_convolution_integrand hu hv,
    ω.ae_integrable_convolution_integrand (hf.sub hu) hg,
    ω.ae_integrable_convolution_integrand hu (hg.sub hv)] with s h₁ h₂ hab hfg huv h₃ h₄
  have heq : twistedConvolution ω μ f g s - twistedConvolution ω μ u v s =
      twistedConvolution ω μ (f - u) g s + twistedConvolution ω μ u (g - v) s := by
    simp only [twistedConvolution_eq_integral_fst, ω.fst_eq_snd]
    rw [← integral_sub hfg huv, ← integral_add h₃ h₄]
    congr 1 with r
    simp [sub_mul, mul_sub]
  rw [heq, hab, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

/-- For integrable representatives, the product in Bochner L¹ is given almost everywhere
by the cocycle-twisted convolution integral. In particular the resulting class is independent
of both representatives. -/
theorem convolutionL1_toL1_ae_eq {f g : G → A} (hf : Integrable f μ) (hg : Integrable g μ) :
    ω.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) =ᵐ[μ] twistedConvolution ω μ f g := by
  let i := CompactlySupportedContinuousMap.toLp (E := A) 1 μ ℂ
  have hi : DenseRange i := CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ ℂ
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp
    ((hi.prodMap hi) (hf.toL1 f, hg.toL1 g))
  choose p hp using hx
  have hlim' : Tendsto (fun n => (i (p n).1, i (p n).2)) atTop (𝓝 (hf.toL1 f, hg.toL1 g)) :=
    hlim.congr fun n => (hp n).symm
  have hprod := ((ω.convolutionL1 μ).continuous₂.tendsto _).comp hlim'
  choose m hm hm' using fun n => ω.exists_twistedConvolution_sub_majorant
    ((p n).1.integrable (μ := μ)) ((p n).2.integrable (μ := μ)) hf hg
  -- The scalar majorant tends to zero in L¹, so it tends to zero a.e. along a subsequence.
  have hm0 : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero_norm hm ?_
    have hclass (a : C_c(G, A)) : i a = a.integrable.toL1 a :=
      Lp.ext ((CompactlySupportedContinuousMap.coeFn_toLp ℂ a).trans
        a.integrable.coeFn_toL1.symm)
    simpa only [hclass, sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
      (((hlim'.fst_nhds.sub (tendsto_const_nhds (x := hf.toL1 f))).norm.mul hlim'.snd_nhds.norm).add
        ((hlim'.snd_nhds.sub (tendsto_const_nhds (x := hg.toL1 g))).norm.const_mul ‖hf.toL1 f‖))
  obtain ⟨k, _, hk⟩ := ((tendstoInMeasure_of_tendsto_Lp hm0).prodMk
    (tendstoInMeasure_of_tendsto_Lp hprod)).exists_seq_tendsto_ae
  have hcc (n : ℕ) : ω.convolutionL1 μ (i (p n).1) (i (p n).2) =ᵐ[μ]
      twistedConvolution ω μ (p n).1 (p n).2 := by
    rw [convolutionL1_toLp, ← coe_convolution]
    exact CompactlySupportedContinuousMap.coeFn_toLp ℂ _
  filter_upwards [hk, ae_all_iff.2 hm', ae_all_iff.2 hcc, Lp.coeFn_zero ℝ 1 μ]
    with s hs hb he hz
  rw [hz, Pi.zero_apply] at hs
  refine tendsto_nhds_unique hs.snd_nhds ?_
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs.fst_nhds
  exact (he (k n)).symm ▸ hb (k n)

/-- Pointwise formula for the twisted product of two Bochner L¹ classes. -/
theorem coeFn_convolutionL1 (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g =ᵐ[μ] twistedConvolution ω μ f g := by
  simpa only [Integrable.toL1_coeFn] using
    ω.convolutionL1_toL1_ae_eq (L1.integrable_coeFn f) (L1.integrable_coeFn g)

/-- The involution formula for any integrable representative. -/
theorem involutionL1_toL1_ae_eq {f : G → A} (hf : Integrable f μ) :
    ω.involutionL1 μ (hf.toL1 f) =ᵐ[μ] fun s => ((Measure.modularCharacter s : ℝ) : ℂ) •
      (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹))) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [Filter.EventuallyEq]
  have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
  have : μ.IsHaarMeasure := ⟨⟩
  have hinv := Measure.quasiMeasurePreserving_inv_of_regular μ
  let F (s : G) (a : A) := ((Measure.modularCharacter s : ℝ) : ℂ) •
    (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star a))
  refine EventuallyEq.trans (g := fun s => F s ((hf.toL1 f) s⁻¹)) ?_
    ((hinv.ae hf.coeFn_toL1).mono fun s hs => congrArg (F s) hs)
  refine (CompactlySupportedContinuousMap.denseRange_toLp ENNReal.one_ne_top μ ℂ).induction_on
    (p := fun x => ω.involutionL1 μ x =ᵐ[μ] fun s => F s (x s⁻¹)) (hf.toL1 f) ?_ ?_
  · refine IsSeqClosed.isClosed fun {x x₀} hx hlim => ?_
    have ht := ((ω.involutionL1 μ).continuous.tendsto x₀).comp hlim
    obtain ⟨k, _, hk⟩ := ((tendstoInMeasure_of_tendsto_Lp hlim).prodMk
      (tendstoInMeasure_of_tendsto_Lp ht)).exists_seq_tendsto_ae
    filter_upwards [hinv.ae hk, hk, ae_all_iff.2 hx] with s hs ht' he
    have hc : Continuous (F s) := by unfold F; fun_prop
    exact tendsto_nhds_unique ht'.snd_nhds (((hc.tendsto _).comp hs.fst_nhds).congr
      fun n => (he (k n)).symm)
  · intro x
    rw [involutionL1_toLp]
    filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ (ω.involution x),
      hinv.ae (CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ x)] with s hs hx
    rw [hs, hx, involution_apply]

/-- The modular factor and the adjoint cocycle in the involution on Bochner L¹. -/
theorem coeFn_involutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f =ᵐ[μ] fun s => ((Measure.modularCharacter s : ℝ) : ℂ) •
      (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹))) := by
  simpa only [Integrable.toL1_coeFn] using ω.involutionL1_toL1_ae_eq (L1.integrable_coeFn f)

end Pointwise

end CentralCocycle

namespace CentralCovariantPair

open CentralCocycle.ConvolutionAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : CentralCovariantPair H α ω)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem norm_pi_unitaryMap_apply_le (a : A) (s : G) (v : H) :
    ‖P.pi a ((P.unitaryMap s : H →L[ℂ] H) v)‖ ≤ ‖a‖ * ‖v‖ := by
  simpa only [Unitary.norm_map] using
    (P.pi a).le_of_opNorm_le (NonUnitalStarAlgHom.norm_apply_le P.pi a)
      ((P.unitaryMap s : H →L[ℂ] H) v)

section Integrability

variable [R1Space G] [μ.InnerRegularCompactLTTop]

/-- Integrable coefficients give integrable Hilbert-space orbits for a twisted covariant pair. -/
theorem integrable_integrand_of_integrable {f : G → A} (hf : Integrable f μ) (v : H) :
    Integrable (fun s => P.pi (f s) ((P.unitaryMap s : H →L[ℂ] H) v)) μ := by
  refine (hf.norm.mul_const ‖v‖).mono' ?_
    (.of_forall fun s => P.norm_pi_unitaryMap_apply_le _ s v)
  exact hf.aefinStronglyMeasurable.aestronglyMeasurable_apply_continuous
    (g := fun s a => P.pi a ((P.unitaryMap s : H →L[ℂ] H) v))
    (fun a => (P.pi a).continuous.comp (P.strong_continuous v))
    (.of_forall fun s => ((map_continuous P.pi).clm_apply continuous_const).continuousAt)
    (.of_forall fun _ => by simp)

variable (μ) in
/-- The integrated operator on Bochner L¹, defined by integrating each Hilbert-space orbit. -/
def integratedOperatorBochnerL1 : Lp A 1 μ →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun f := orbitIntegralCLM (fun s => P.pi (f s) ∘L (P.unitaryMap s : H →L[ℂ] H))
        (by simpa only [ContinuousLinearMap.comp_apply] using
          P.integrable_integrand_of_integrable (L1.integrable_coeFn f))
      map_add' f g := by
        ext v
        simp only [orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply, add_apply]
        rw [← integral_add (P.integrable_integrand_of_integrable (L1.integrable_coeFn f) v)
          (P.integrable_integrand_of_integrable (L1.integrable_coeFn g) v)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with s hs
        rw [hs, Pi.add_apply, map_add, add_apply]
      map_smul' c f := by
        ext v
        simp only [orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply, RingHom.id_apply,
          smul_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with s hs
        rw [hs, Pi.smul_apply, map_smul, smul_apply] }
    1 fun f => by
      rw [one_mul, L1.norm_eq_integral_norm]
      exact norm_orbitIntegralCLM_le _ _ (L1.integrable_coeFn f).norm
        (.of_forall fun _ => norm_nonneg _) fun v =>
          .of_forall fun s => P.norm_pi_unitaryMap_apply_le _ s v

/-- The action of the integrated representation is given by a vector integral. -/
theorem integratedOperatorBochnerL1_apply (f : Lp A 1 μ) (v : H) :
    P.integratedOperatorBochnerL1 μ f v = ∫ s, P.pi (f s) ((P.unitaryMap s : H →L[ℂ] H) v) ∂μ := by
  simp only [integratedOperatorBochnerL1, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, orbitIntegralCLM_apply, ContinuousLinearMap.comp_apply]

@[simp]
theorem integratedOperatorBochnerL1_toLp [IsFiniteMeasureOnCompacts μ] (f : C_c(G, A)) :
    P.integratedOperatorBochnerL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      P.integratedOperator μ f := by
  ext v
  rw [integratedOperatorBochnerL1_apply, integratedOperator_apply]
  refine integral_congr_ae ?_
  filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ f] with s hs
  rw [hs]

/-- The vector integral can be evaluated using any integrable representative. -/
@[simp]
theorem integratedOperatorBochnerL1_toL1_apply {f : G → A} (hf : Integrable f μ) (v : H) :
    P.integratedOperatorBochnerL1 μ (hf.toL1 f) v =
      ∫ s, P.pi (f s) ((P.unitaryMap s : H →L[ℂ] H) v) ∂μ := by
  rw [integratedOperatorBochnerL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with s hs
  rw [hs]

variable (μ) in
/-- The integrated representation has operator norm at most one. -/
theorem norm_integratedOperatorBochnerL1_le : ‖P.integratedOperatorBochnerL1 μ‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The integrated operator is contractive for the Bochner L¹ norm. -/
theorem norm_integratedOperatorBochnerL1_apply_le (f : Lp A 1 μ) :
    ‖P.integratedOperatorBochnerL1 μ f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using
    (P.integratedOperatorBochnerL1 μ).le_of_opNorm_le (P.norm_integratedOperatorBochnerL1_le μ) f

/-- At the trivial cocycle the ordinary and twisted L¹ representations coincide. -/
@[simp]
theorem toCovariantRepresentation_integratedOperatorBochnerL1 (P : CentralCovariantPair H α 1) :
    P.toCovariantRepresentation.integratedOperatorBochnerL1 μ =
      P.integratedOperatorBochnerL1 μ := by
  ext f v
  simp [CovariantRepresentation.integratedOperatorBochnerL1_apply,
    integratedOperatorBochnerL1_apply]

end Integrability

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

/-- Agreement with the integrated ⋆-homomorphism on the abstract completion. -/
@[simp]
theorem integratedOperatorBochnerL1_completionEquivL1 (x : Completion (ω.ConvolutionAlgebra μ)) :
    P.integratedOperatorBochnerL1 μ (completionEquivL1 ω μ x) =
      P.integratedStarAlgHomL1 μ x := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f => simp

@[simp]
theorem integratedStarAlgHomL1_completionEquivL1_symm (f : Lp A 1 μ) :
    P.integratedStarAlgHomL1 μ ((completionEquivL1 ω μ).symm f) =
      P.integratedOperatorBochnerL1 μ f := by
  rw [← integratedOperatorBochnerL1_completionEquivL1, LinearIsometryEquiv.apply_symm_apply]

/-- The integrated representation sends twisted convolution to operator multiplication. -/
@[simp]
theorem integratedOperatorBochnerL1_convolutionL1 (f g : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ (ω.convolutionL1 μ f g) =
      P.integratedOperatorBochnerL1 μ f * P.integratedOperatorBochnerL1 μ g := by
  simp only [← integratedStarAlgHomL1_completionEquivL1_symm,
    completionEquivL1_symm_convolutionL1, map_mul]

/-- The integrated representation sends twisted involution to the operator adjoint. -/
@[simp]
theorem integratedOperatorBochnerL1_involutionL1 (f : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ (ω.involutionL1 μ f) =
      star (P.integratedOperatorBochnerL1 μ f) := by
  simp only [← integratedStarAlgHomL1_completionEquivL1_symm,
    completionEquivL1_symm_involutionL1, map_star]

end CentralCovariantPair

/-- Viewing a nondegenerate covariant representation as a pair for the trivial cocycle
preserves its integrated operator on Bochner L¹. -/
@[simp]
theorem CovariantRepresentation.toCentralCovariantPair_integratedOperatorBochnerL1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [R1Space G] [μ.InnerRegularCompactLTTop] (P : CovariantRepresentation α H)
    (hπ : P.coefficient.IsNondegenerate) :
    (P.toCentralCovariantPair hπ).integratedOperatorBochnerL1 μ =
      P.integratedOperatorBochnerL1 μ := by
  rw [← CentralCovariantPair.toCovariantRepresentation_integratedOperatorBochnerL1,
    P.toCovariantRepresentation_toCentralCovariantPair]

end TauCeti.CStarAction
