/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Normed
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import TauCeti.Analysis.Normed.Module.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
import TauCeti.MeasureTheory.Group.Convolution.Norm
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Bochner L¹ for a central cocycle

The completion of the compactly supported convolution algebra of a central multiplier cocycle
identifies isometrically with coefficient-valued Bochner L¹. In these coordinates multiplication
is the cocycle-twisted convolution integral almost everywhere. Involution is inversion of the
argument, followed by the coefficient adjoint, the action, and multiplication by the adjoint
cocycle value and the Haar modular factor.

The completion equivalence uses the ordinary convolution algebra's L¹ realization. For the
product formula, absolute L¹ series of compactly supported functions allow integration term by
term, as in the untwisted pointwise formula in `Action.Convolution.Pointwise`.

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory UniformSpace
open scoped CompactlySupported ENNReal MultiplierAlgebra

namespace TauCeti.CStarAction.CentralCocycle

variable {G A : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A} {μ : Measure G}

namespace ConvolutionAlgebra

variable [R1Space G] [WeaklyLocallyCompactSpace G] [BorelSpace G]

/-- The Bochner L¹ realization of the completion of the convolution algebra of `ω`.
The equivalence is induced by sending each compactly supported coefficient function to its
almost-everywhere class. -/
def completionEquivL1 (ω : CentralCocycle α) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] :
    Completion (ω.ConvolutionAlgebra μ) ≃ₗᵢ[ℂ] Lp A 1 μ :=
  (untwistLinearIsometryEquiv ω μ).completion.trans
    (CStarAction.ConvolutionAlgebra.completionEquivL1 α μ)

variable [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] (ω : CentralCocycle α)

/-- On compactly supported coefficients the completion equivalence is the usual L¹ class. -/
@[simp]
theorem completionEquivL1_coe (f : ω.ConvolutionAlgebra μ) :
    completionEquivL1 ω μ f = CompactlySupportedContinuousMap.toLp 1 μ ℂ f.ofConv := by
  simp [completionEquivL1, CStarAction.ConvolutionAlgebra.toL1_eq_toLp]

/-- The inverse equivalence sends the L¹ class of a compactly supported continuous function
to the corresponding element of the completion. -/
@[simp]
theorem completionEquivL1_symm_toLp (f : C_c(G, A)) :
    (completionEquivL1 ω μ).symm (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      ((toConv f : ω.ConvolutionAlgebra μ) : Completion (ω.ConvolutionAlgebra μ)) := by
  apply (completionEquivL1 ω μ).injective
  simp

end ConvolutionAlgebra

section Operations

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]

open CentralCocycle.ConvolutionAlgebra

/-- The twisted convolution product on Bochner L¹ as a continuous complex bilinear map,
in the coordinates of `ConvolutionAlgebra.completionEquivL1`. -/
def convolutionL1 (ω : CentralCocycle α) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  let e := completionEquivL1 ω μ
  let m := ContinuousLinearMap.mul ℂ (Completion (ω.ConvolutionAlgebra μ))
  ((ContinuousLinearMap.compL ℂ _ _ _ e.toLinearIsometry.toContinuousLinearMap).comp m)
    |>.bilinearComp e.symm.toLinearIsometry.toContinuousLinearMap
      e.symm.toLinearIsometry.toContinuousLinearMap

/-- The cocycle-twisted involution on Bochner L¹ as a conjugate-linear isometric equivalence. -/
def involutionL1 (ω : CentralCocycle α) (μ : Measure G)
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ ≃ₗᵢ⋆[ℂ] Lp A 1 μ :=
  ((completionEquivL1 ω μ).symm.trans (starₗᵢ ℂ)).trans (completionEquivL1 ω μ)

variable [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] [μ.InnerRegularCompactLTTop]
  (ω : CentralCocycle α) (μ)

/-- The Bochner L¹ multiplication transports completed convolution. -/
theorem convolutionL1_apply (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g = completionEquivL1 ω μ
      ((completionEquivL1 ω μ).symm f * (completionEquivL1 ω μ).symm g) :=
  (rfl)

/-- The Bochner L¹ involution transports the star on the completion. -/
theorem involutionL1_apply (f : Lp A 1 μ) :
    ω.involutionL1 μ f = completionEquivL1 ω μ (star ((completionEquivL1 ω μ).symm f)) :=
  (rfl)

/-- The L¹ product of two compactly supported coefficients is the class of their convolution. -/
@[simp]
theorem convolutionL1_toLp (f g : C_c(G, A)) :
    ω.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
      (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =
    CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.convolution μ f g) := by
  simp [convolutionL1_apply, ← Completion.coe_mul']

/-- Involution on the L¹ class of a compactly supported coefficient agrees with involution
on that coefficient. -/
@[simp]
theorem involutionL1_toLp (f : C_c(G, A)) :
    ω.involutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.involution f) := by
  simp [involutionL1_apply, ← Completion.coe_star]

/-- Cocycle-twisted convolution is submultiplicative for the Bochner L¹ norm. -/
theorem norm_convolutionL1_apply_le (f g : Lp A 1 μ) :
    ‖ω.convolutionL1 μ f g‖ ≤ ‖f‖ * ‖g‖ := by
  simpa only [convolutionL1_apply, LinearIsometryEquiv.norm_map] using
    norm_mul_le ((completionEquivL1 ω μ).symm f) ((completionEquivL1 ω μ).symm g)

end Operations

section PointwiseConvolution

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsMulLeftInvariant] [μ.Regular] (ω : CentralCocycle α)

open CompactlySupportedContinuousMap

omit [LocallyCompactSpace G] in
private theorem ae_summable_norm_integrand {φ ψ : ℕ → C_c(G, A)}
    (hφ : Summable fun m => ‖toLp 1 μ ℂ (φ m)‖)
    (hψ : Summable fun n => ‖toLp 1 μ ℂ (ψ n)‖) :
    ∀ᵐ s ∂μ, Summable fun q : ℕ × ℕ => ∫ r,
      ‖(ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (φ q.1 r * α r (ψ q.2 (r⁻¹ * s)))‖ ∂μ := by
  let W (q : ℕ × ℕ) (s : G) : ℝ := ∫ r, ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖ ∂μ
  have hW₀ (q : ℕ × ℕ) (s : G) : 0 ≤ W q s :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcompact (q : ℕ × ℕ) (s : G) :
      HasCompactSupport fun r => ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖ :=
    (φ q.1).hasCompactSupport.mono' fun r hr => subset_tsupport _ fun hz => hr (by simp [hz])
  have hnorm (q : ℕ × ℕ) :
      eLpNorm (W q) 1 μ = ENNReal.ofReal (‖toLp 1 μ ℂ (φ q.1)‖ * ‖toLp 1 μ ℂ (ψ q.2)‖) := by
    have hcont : Continuous (uncurry (fun (s r : G) =>
        ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖)) := by
      rw [uncurry_def]
      fun_prop
    have hsupp (s r : G) (h : ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖ ≠ 0) :
        r ∈ tsupport (φ q.1) ∧ r⁻¹ * s ∈ tsupport (ψ q.2) :=
      mem_tsupport_and_inv_mul_mem_tsupport h (fun hz => by simp [hz]) (fun hz => by simp [hz])
    have hint : Integrable (W q) μ :=
      (continuous_integral_of_compact_support μ (φ q.1).hasCompactSupport hcont
        (fun s r h => (hsupp s r h).1)).integrable_of_hasCompactSupport
        (hasCompactSupport_integral_of_inv_mul_mem μ (φ q.1).hasCompactSupport
          (ψ q.2).hasCompactSupport hsupp)
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hint]
    simp only [Real.norm_of_nonneg (hW₀ q _)]
    have hscalar : (∫ s, W q s ∂μ) = (∫ s, ‖φ q.1 s‖ ∂μ) * ∫ s, ‖ψ q.2 s‖ ∂μ :=
      integral_integral_mul_inv_mul μ (φ q.1).continuous.norm (ψ q.2).continuous.norm
        (φ q.1).hasCompactSupport.norm (ψ q.2).hasCompactSupport.norm
    have hnorm_toLp (f : C_c(G, A)) : ‖toLp 1 μ ℂ f‖ = ∫ s, ‖f s‖ ∂μ :=
      (L1.norm_eq_integral_norm _).trans (integral_congr_ae ((coeFn_toLp ℂ f).fun_comp norm))
    rw [hscalar, hnorm_toLp, hnorm_toLp]
  have hsum : (∑' q, eLpNorm (W q) 1 μ) ≠ ∞ := by
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (Summable.mul_of_nonneg hφ hψ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hsum] with s hs
  refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun q => ?_) hs
  rw [Real.norm_of_nonneg (hW₀ q s)]
  have hcont : Continuous fun r => ‖φ q.1 r‖ * ‖ψ q.2 (r⁻¹ * s)‖ := by fun_prop
  refine integral_mono (ω.integrable_integrand μ (φ q.1) (ψ q.2) s).norm
    (hcont.integrable_of_hasCompactSupport (hcompact q s)) fun r => ?_
  simpa only [DoubleCentralizer.norm_unitary_snd, StarAlgEquiv.norm_map] using
    norm_mul_le (φ q.1 r) (α r (ψ q.2 (r⁻¹ * s)))

private theorem ae_hasSum_convolutionL1 {φ ψ : ℕ → C_c(G, A)} {u v : Lp A 1 μ}
    (hφ : HasSum (fun m => toLp 1 μ ℂ (φ m)) u)
    (hψ : HasSum (fun n => toLp 1 μ ℂ (ψ n)) v)
    (hφn : Summable fun m => ‖toLp 1 μ ℂ (φ m)‖)
    (hψn : Summable fun n => ‖toLp 1 μ ℂ (ψ n)‖) :
    ∀ᵐ s ∂μ, HasSum (fun q : ℕ × ℕ => ω.convolution μ (φ q.1) (ψ q.2) s)
      (ω.convolutionL1 μ u v s) := by
  have hsum : HasSum (fun q : ℕ × ℕ => toLp 1 μ ℂ (ω.convolution μ (φ q.1) (ψ q.2)))
      (ω.convolutionL1 μ u v) := by
    simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, convolutionL1_toLp] using
      hasSum_bilinear_of_summable_norm (B := (ω.convolutionL1 μ).toLinearMap₁₂) (C := 1)
        (fun f g => by simpa using ω.norm_convolutionL1_apply_le μ f g) hφ hψ hφn hψn
  refine (ae_hasSum_of_hasSum_toLp ℂ hsum ?_).mono fun _ hs => hs.1
  refine .of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
    (Summable.mul_of_nonneg hφn hψn (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
  rw [← convolutionL1_toLp]
  exact ω.norm_convolutionL1_apply_le μ _ _

omit [MeasurableSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] in
private theorem hasSum_integrand {φ ψ : ℕ → A} {a b : A} {r t : G}
    (hφ : HasSum φ a) (hψ : HasSum ψ b)
    (hφn : Summable fun m => ‖φ m‖) (hψn : Summable fun n => ‖ψ n‖) :
    HasSum (fun q : ℕ × ℕ => (ω.value r t : 𝓜(ℂ, A)).snd (φ q.1 * α r (ψ q.2)))
      ((ω.value r t : 𝓜(ℂ, A)).snd (a * α r b)) := by
  have hψ' : HasSum (fun n => α r (ψ n)) (α r b) :=
    hψ.map (α r) (StarAlgEquiv.isometry (α r)).continuous
  have hψn' : Summable fun n => ‖α r (ψ n)‖ := by
    simpa only [StarAlgEquiv.norm_map] using hψn
  have hprod : HasSum (fun q : ℕ × ℕ => φ q.1 * α r (ψ q.2)) (a * α r b) := by
    simpa only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      ContinuousLinearMap.mul_apply'] using
      hasSum_bilinear_of_summable_norm
        (B := (ContinuousLinearMap.mul ℂ A).toLinearMap₁₂) (C := 1)
        (fun x y => by simpa using norm_mul_le x y) hφ hψ' hφn hψn'
  exact hprod.map (ω.value r t : 𝓜(ℂ, A)).snd (ω.value r t : 𝓜(ℂ, A)).snd.continuous

omit [μ.IsMulLeftInvariant] in
private theorem ae_hasSum_integrand [μ.IsHaarMeasure] {φ ψ : ℕ → C_c(G, A)}
    {f g : G → A} (s : G)
    (hφ : ∀ᵐ r ∂μ, HasSum (fun m => φ m r) (f r) ∧ Summable fun m => ‖φ m r‖)
    (hψ : ∀ᵐ t ∂μ, HasSum (fun n => ψ n t) (g t) ∧ Summable fun n => ‖ψ n t‖) :
    ∀ᵐ r ∂μ, HasSum
      (fun q : ℕ × ℕ =>
        (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (φ q.1 r * α r (ψ q.2 (r⁻¹ * s))))
      ((ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s)))) := by
  filter_upwards [hφ, (Measure.quasiMeasurePreserving_inv_mul_of_regular μ s).ae hψ]
    with r ⟨hfr, hfrn⟩ ⟨hgr, hgrn⟩
  exact ω.hasSum_integrand (φ := fun m => φ m r) (ψ := fun n => ψ n (r⁻¹ * s))
    (r := r) (t := r⁻¹ * s) hfr hgr hfrn hgrn

/-- Cocycle-twisted convolution of Bochner L¹ classes is given almost everywhere by the
pointwise integral, which is Bochner-integrable in the integration variable almost everywhere.
The representatives may be arbitrary integrable functions. -/
theorem ae_integrable_and_convolutionL1_toL1_ae_eq {f g : G → A} (hf : Integrable f μ)
    (hg : Integrable g μ) :
    ∀ᵐ s ∂μ, Integrable (fun r =>
      (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s)))) μ ∧
      ω.convolutionL1 μ (hf.toL1 f) (hg.toL1 g) s = twistedConvolution ω μ f g s := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp
  have : μ.IsHaarMeasure := by
    have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
    exact ⟨⟩
  obtain ⟨φ, hφ, hφn⟩ := exists_hasSum_toLp ENNReal.one_ne_top μ ℂ (hf.toL1 f)
  obtain ⟨ψ, hψ, hψn⟩ := exists_hasSum_toLp ENNReal.one_ne_top μ ℂ (hg.toL1 g)
  have hφae : ∀ᵐ r ∂μ, HasSum (fun m => φ m r) (f r) ∧ Summable fun m => ‖φ m r‖ := by
    filter_upwards [ae_hasSum_of_hasSum_toLp ℂ hφ hφn, hf.coeFn_toL1] with r hr hfr
    simpa only [hfr] using hr
  have hψae : ∀ᵐ t ∂μ, HasSum (fun n => ψ n t) (g t) ∧ Summable fun n => ‖ψ n t‖ := by
    filter_upwards [ae_hasSum_of_hasSum_toLp ℂ hψ hψn, hg.coeFn_toL1] with t ht hgt
    simpa only [hgt] using ht
  filter_upwards [ω.ae_summable_norm_integrand hφn hψn,
    ω.ae_hasSum_convolutionL1 hφ hψ hφn hψn] with s hnorm hconv
  let F (q : ℕ × ℕ) (r : G) :=
    (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (φ q.1 r * α r (ψ q.2 (r⁻¹ * s)))
  have hF (q : ℕ × ℕ) : Integrable (F q) μ := ω.integrable_integrand μ _ _ _
  have hsum := ω.ae_hasSum_integrand s hφae hψae
  let p : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  refine ⟨integrable_of_hasSum_of_summable_integral_norm (fun n => hF (p n))
    (hnorm.comp_injective p.injective) (hsum.mono fun _ hr => p.hasSum_iff.2 hr), ?_⟩
  exact hconv.unique <| by
    simpa only [ω.convolution_apply, twistedConvolution_eq_integral_fst, ω.fst_eq_snd, F,
      integral_congr_ae (hsum.mono fun _ hr => hr.tsum_eq)] using
      hasSum_integral_of_summable_integral_norm hF hnorm

/-- The product of two Bochner L¹ classes is represented by the cocycle-twisted convolution. -/
theorem coeFn_convolutionL1 (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g =ᵐ[μ] twistedConvolution ω μ f g := by
  filter_upwards [ω.ae_integrable_and_convolutionL1_toL1_ae_eq
    (L1.integrable_coeFn f) (L1.integrable_coeFn g)] with s hs
  simpa only [Integrable.toL1_coeFn] using hs.2

end PointwiseConvolution

section PointwiseInvolution

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  [μ.IsMulLeftInvariant] [μ.Regular] (ω : CentralCocycle α)

open CompactlySupportedContinuousMap

/-- Involution of a Bochner L¹ class multiplies the ordinary crossed-product involution
pointwise by the adjoint cocycle value at `(s, s⁻¹)`. -/
theorem coeFn_involutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹))) := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · simp [Filter.EventuallyEq]
  have : μ.IsHaarMeasure := by
    have : μ.IsOpenPosMeasure := isOpenPosMeasure_of_mulLeftInvariant_of_regular
    exact ⟨⟩
  let m (s : G) : A →L[ℂ] A := (ω⁻¹.value s s⁻¹ : 𝓜(ℂ, A)).fst
  have hm (a : A) : Continuous fun s => m s a :=
    ω⁻¹.continuous_fst_apply continuous_id continuous_inv continuous_const
  have hbound : ∃ C : ℝ, ∀ s, ‖m s‖ ≤ C :=
    ⟨1, fun s => DoubleCentralizer.norm_unitary_fst_le_one (ω⁻¹.value s s⁻¹)⟩
  let M := Lp.strongOperatorMultiplication (p := 1) μ ENNReal.one_ne_top m hm hbound
  have heq : ⇑(ω.involutionL1 μ) = fun u => M (α.twistedInvolutionL1 μ u) := by
    refine (denseRange_toLp ENNReal.one_ne_top μ ℂ).equalizer (ω.involutionL1 μ).continuous
      (M.continuous.comp (α.twistedInvolutionL1 μ).continuous) ?_
    funext g
    simp only [Function.comp_apply, involutionL1_toLp, twistedInvolutionL1_toLp]
    refine Lp.ext ?_
    filter_upwards [coeFn_toLp (p := 1) (μ := μ) ℂ (ω.involution g),
      Lp.strongOperatorMultiplication_ae μ ENNReal.one_ne_top m hm hbound
        (toLp 1 μ ℂ (α.twistedInvolution g)),
      coeFn_toLp (p := 1) (μ := μ) ℂ (α.twistedInvolution g)] with s h₁ h₂ h₃
    rw [h₁, h₂, h₃, involution_apply, twistedInvolution_apply]
    simp only [m, coe_inv_value, map_smul]
  rw [heq]
  filter_upwards [Lp.strongOperatorMultiplication_ae μ ENNReal.one_ne_top m hm hbound
    (α.twistedInvolutionL1 μ f), α.coeFn_twistedInvolutionL1 f] with s hm_s hstar
  rw [hm_s, hstar, ← Complex.coe_smul, map_smul]
  simp only [m, coe_inv_value]

end PointwiseInvolution

end TauCeti.CStarAction.CentralCocycle
