/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.Multiplier
public import TauCeti.Analysis.CStarAlgebra.Completion
public import TauCeti.Analysis.Normed.Operator.Completion
public import TauCeti.MeasureTheory.Function.Lp.CompactlySupported.L1.Completion
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Function.Lp.Operator.Multiplication
public import TauCeti.MeasureTheory.Function.Lp.Star
public import TauCeti.Topology.Algebra.UniformRing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CStarAlgebra.Hom
import TauCeti.MeasureTheory.Constructions.Baire.Metrizable
import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Group.Convolution.OpenSubgroup
import TauCeti.MeasureTheory.Group.Convolution.Pointwise
import TauCeti.MeasureTheory.Group.Convolution.Support
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.MeasureTheory.Group.Prod
import TauCeti.MeasureTheory.Group.SigmaCompactSupport

/-!
# Realizing the twisted `L¹` Banach ⋆-algebra in Bochner `L¹`

Let `α : CStarAction G A` be a point-norm continuous action of a topological group `G` on a
possibly nonunital complex C⋆-algebra `A`. In
`TauCeti.Analysis.CStarAlgebra.Action.Convolution.Normed` and `TauCeti.CompactlySupportedL1`, the
compact-support convolution algebra `CStarAction.ConvolutionAlgebra α μ` carries the `L¹` seminorm
pulled back along `CompactlySupportedL1.toL1 ℂ : ConvolutionAlgebra α μ →ₗ[ℂ] Lp A 1 μ`. For a
locally compact topological group `G` with a left-invariant Borel measure `μ` finite on compact
sets, `ConvolutionAlgebra α μ` is a `NonUnitalSeminormedRing` (`NonUnitalNormedRing` when `μ` has
full support) with isometric star (`NormedStarGroup`), so its abstract completion
`UniformSpace.Completion (ConvolutionAlgebra α μ)` is the twisted `L¹` Banach ⋆-algebra.

Separately, for the linear `L¹` identification, when `G` is only a weakly locally compact `R₁`
Borel space and `μ` is finite on compact sets and inner regular for compact sets on sets of finite
measure (`IsFiniteMeasureOnCompacts μ` and `μ.InnerRegularCompactLTTop`), compactly supported
continuous functions are dense in `Lp A 1 μ`. Consequently `CompactlySupportedL1.toL1 ℂ` has dense
range and extends to a linear isometric equivalence
`CompactlySupportedL1.completionEquivL1 α A μ ℂ` from `Completion (ConvolutionAlgebra α μ)`
to `Lp A 1 μ`. This linear identification holds without local compactness of `G`, separability of
`A`, second countability of `G`, σ-finiteness of `μ`, unitality of `A`, or full support of `μ`,
including zero algebras and the zero measure.

On `Lp A p μ` and `Lp A 1 μ` we construct the concrete dynamical operations and show that they match
those of `Completion (ConvolutionAlgebra α μ)` across `CompactlySupportedL1.completionEquivL1`:

* `CStarAction.translateLp`: twisted left translation `(r • f)(s) = α r (f (r⁻¹ * s))` on
  `Lp A p μ`, jointly continuous on `G × Lp A p μ` for `1 ≤ p < ∞` whenever `μ` is locally finite,
  inner regular on finite-measure sets, and left invariant (without local compactness).
* `CStarAction.convolutionL1` and `CStarAction.convolutionL1With`: twisted convolution on
  `Lp A 1 μ`, factored through a contractive strongly continuous operator family (including
  pointwise operator multipliers `CStarAction.convolutionL1With` on weakly locally compact groups
  for a strongly continuous contractive field `M : G → G → A →L[ℂ] A`, used e.g. for cocycle-twisted
  convolution `CentralCocycle.convolutionL1`) as the `Lp A 1 μ`-valued Bochner integral
  `∫ r, M_r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ`, where `M_r`
  acts pointwise almost everywhere on `Lp A 1 μ` by `u ↦ (s ↦ M r (r⁻¹ * s) (u s))` (via
  `Lp.strongOperatorMultiplication`) and `(ContinuousLinearMap.mul ℂ A (f r)).compLp` is pointwise
  left multiplication by `f r` in `A`. The untwisted-cocycle specialization
  `CStarAction.convolutionL1` (with `M_r = id`) requires only a locally finite, inner-regular
  left-invariant Borel measure without local compactness, countability, or σ-finiteness. Both the
  vector-valued integral construction and the set-integral Fubini proof on `C_c(G, A)`
  (`CStarAction.convolutionL1_toLp_ae_eq`, `CStarAction.convolutionL1With_toLp_ae_eq`) closely
  adapt the scalar group-convolution formalization `MeasureTheory.Lp.convolutionL` and
  `MeasureTheory.Lp.convolutionL_toL1_ae_eq` in
  `TauCeti.MeasureTheory.Function.Lp.GroupConvolution`. On locally compact Hausdorff groups with a
  regular Haar measure, `CStarAction.coeFn_convolutionL1With` and `CStarAction.coeFn_convolutionL1`
  (with their representative-independent and `toL1` variants) identify these operations almost
  everywhere with the pointwise convolution integrals. On locally compact `G`, `completionEquivL1`
  intertwines multiplication in the completion with `convolutionL1`.
* `CStarAction.twistedInvolutionL1`: the twisted involution on `Lp A 1 μ` as a conjugate-linear
  isometric equivalence, anti-multiplicative for `convolutionL1`, and represented almost everywhere
  by `s ↦ (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹))` for a regular Haar measure.

For the trivial action on `ℂ`, `convolutionL1` and `twistedInvolutionL1` specialize to
`MeasureTheory.Lp.convolutionL` and `star ∘ MeasureTheory.Lp.modularInversion`.

## References

* Dana P. Williams, *Crossed Products of C*-Algebras*, Mathematical Surveys and Monographs,
  vol. 134, American Mathematical Society (2007), Chapter 2 (§§2.3, 2.5).
* Gerald B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press (2016), §2.5.
* Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical
  Monographs, vol. 11, Cambridge University Press (2008), proof of Theorem G.3.1.
-/

public section

noncomputable section

open Filter Function MeasureTheory UniformSpace
open scoped ENNReal CompactlySupported

namespace TauCeti

namespace CStarAction

section Measurability

variable {G A : Type*} [Group G] [TopologicalSpace G] [R1Space G] [MeasurableSpace G]
  [BorelSpace G] [NonUnitalCStarAlgebra A] (α : CStarAction G A) {μ : Measure G}
  [μ.InnerRegularCompactLTTop]

/-- Evaluating a point-norm continuous C⋆-action along an a.e. finitely strongly measurable
coefficient function produces an a.e. strongly measurable function, without separability of `A` or
σ-finiteness of `μ`. -/
theorem aestronglyMeasurable_apply {f : G → A} (hf : AEFinStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun s => α s (f s)) μ :=
  hf.aestronglyMeasurable_apply_continuous α.continuous_orbit
    (fun s => (StarAlgEquiv.isometry (α s)).continuous) fun s => map_zero (α s)

end Measurability

section TranslateLp

variable {G A : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] (α : CStarAction G A) (μ : Measure G) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Twisted left translation `(r • f)(s) = α r (f (r⁻¹ * s))` on `Lp A p μ` for a left-invariant
measure `μ`, bundled as a group homomorphism into linear isometric equivalences. -/
def translateLp : G →* (Lp A p μ ≃ₗᵢ[ℂ] Lp A p μ) where
  toFun r := (Lp.leftTranslation μ p ℂ r).trans ((α r).toLinearIsometryEquiv.compLpₗᵢ p μ)
  map_one' := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards [(α 1).toLinearIsometryEquiv.coeFn_compLpₗᵢ (Lp.leftTranslation μ p ℂ 1 f),
      Lp.coeFn_leftTranslation (𝕜 := ℂ) 1 f] with s hs₁ hs₂
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_one, id_eq,
      StarAlgEquiv.coe_toLinearIsometryEquiv] at hs₁ ⊢
    rw [hs₁, hs₂, inv_one, one_mul, one_apply]
  map_mul' r t := by
    ext f : 1
    refine Lp.ext ?_
    filter_upwards
      [(α (r * t)).toLinearIsometryEquiv.coeFn_compLpₗᵢ (Lp.leftTranslation μ p ℂ (r * t) f),
      Lp.coeFn_leftTranslation (𝕜 := ℂ) (r * t) f,
      (α r).toLinearIsometryEquiv.coeFn_compLpₗᵢ
        (Lp.leftTranslation μ p ℂ r
          ((α t).toLinearIsometryEquiv.compLpₗᵢ p μ (Lp.leftTranslation μ p ℂ t f))),
      Lp.coeFn_leftTranslation (𝕜 := ℂ) r
        ((α t).toLinearIsometryEquiv.compLpₗᵢ p μ (Lp.leftTranslation μ p ℂ t f)),
      (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae
        ((α t).toLinearIsometryEquiv.coeFn_compLpₗᵢ (Lp.leftTranslation μ p ℂ t f)),
      (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae
        (Lp.coeFn_leftTranslation (𝕜 := ℂ) t f)] with s h₁ h₂ h₃ h₄ h₅ h₆
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      StarAlgEquiv.coe_toLinearIsometryEquiv] at h₁ h₃ h₅ ⊢
    rw [h₁, h₂, h₃, h₄, h₅, h₆, mul_inv_rev, mul_assoc, α.mul_apply]

variable {μ p}

/-- Twisted left translation on `Lp A p μ` is almost everywhere `s ↦ α r (f (r⁻¹ * s))`. -/
theorem coeFn_translateLp (r : G) (f : Lp A p μ) :
    α.translateLp μ p r f =ᵐ[μ] fun s => α r (f (r⁻¹ * s)) := by
  filter_upwards [(α r).toLinearIsometryEquiv.coeFn_compLpₗᵢ (Lp.leftTranslation μ p ℂ r f),
    Lp.coeFn_leftTranslation (𝕜 := ℂ) r f] with s hs₁ hs₂
  rw [StarAlgEquiv.coe_toLinearIsometryEquiv] at hs₁
  exact hs₁.trans (congrArg (α r) hs₂)

theorem translateLp_symm (r : G) :
    (α.translateLp μ p r).symm = α.translateLp μ p r⁻¹ := by
  rw [map_inv, LinearIsometryEquiv.inv_def]

/-- For the trivial action, twisted left translation on `Lp A p μ` is ordinary left translation. -/
@[simp]
theorem translateLp_trivial (r : G) :
    (trivial (G := G) (A := A)).translateLp μ p r = Lp.leftTranslation μ p ℂ r := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [(trivial (G := G) (A := A)).coeFn_translateLp r f,
    Lp.coeFn_leftTranslation (𝕜 := ℂ) r f] with s hs₁ hs₂
  rw [hs₁, trivial_apply, hs₂]

/-- Twisted left translation commutes with left multiplication by coefficients up to the action
twist. -/
theorem translateLp_compLp_mul (r : G) (a : A) (f : Lp A p μ) :
    α.translateLp μ p r ((ContinuousLinearMap.mul ℂ A a).compLp f) =
      (ContinuousLinearMap.mul ℂ A (α r a)).compLp (α.translateLp μ p r f) := by
  refine Lp.ext ?_
  filter_upwards [α.coeFn_translateLp r ((ContinuousLinearMap.mul ℂ A a).compLp f),
    (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae
      ((ContinuousLinearMap.mul ℂ A a).coeFn_compLp f),
    (ContinuousLinearMap.mul ℂ A (α r a)).coeFn_compLp (α.translateLp μ p r f),
    α.coeFn_translateLp r f] with s h₁ h₂ h₃ h₄
  simp only [ContinuousLinearMap.mul_apply'] at h₂
  rw [h₁, h₂, map_mul, h₃, ContinuousLinearMap.mul_apply', h₄]

/-- On compactly supported continuous functions, `translateLp` agrees with `CStarAction.translate`.
-/
@[simp]
theorem translateLp_toLp [ContinuousMul G] [OpensMeasurableSpace G]
    [IsFiniteMeasureOnCompacts μ] (r : G) (f : C_c(G, A)) :
    α.translateLp μ p r (CompactlySupportedContinuousMap.toLp p μ ℂ f) =
      CompactlySupportedContinuousMap.toLp p μ ℂ (α.translate r f) := by
  refine Lp.ext ?_
  filter_upwards [α.coeFn_translateLp r (CompactlySupportedContinuousMap.toLp p μ ℂ f),
    (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae
      (CompactlySupportedContinuousMap.coeFn_toLp (p := p) (μ := μ) ℂ f),
    CompactlySupportedContinuousMap.coeFn_toLp (p := p) (μ := μ) ℂ (α.translate r f)]
    with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, translate_apply]

end TranslateLp

section ContinuousTranslateLp

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) {μ : Measure G} [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Twisted left translation on `Lp A p μ` is jointly continuous on `G × Lp A p μ` for `p < ∞`. -/
@[fun_prop]
theorem continuous_translateLp (hp : p ≠ ∞) :
    Continuous fun q : G × Lp A p μ => α.translateLp μ p q.1 q.2 := by
  have : Fact (p ≠ ∞) := ⟨hp⟩
  have hdef : (fun q : G × Lp A p μ => α.translateLp μ p q.1 q.2) =
      fun q => (α q.1).toLinearIsometryEquiv.compLpₗᵢ p μ (DomMulAct.mk q.1⁻¹ • q.2) := by
    ext q : 1
    simp [translateLp, Lp.leftTranslation_apply]
  rw [hdef]
  exact (LinearIsometryEquiv.continuous_compLpₗᵢ hp
    (e := fun r => (α r).toLinearIsometryEquiv) fun a => by
      simp_rw [StarAlgEquiv.coe_toLinearIsometryEquiv]
      exact α.continuous_orbit a).comp
    (continuous_fst.prodMk ((DomMulAct.continuous_mk.comp continuous_fst.inv).smul continuous_snd))

/-- Every orbit of twisted left translation in `Lp A p μ` is norm-continuous for `p < ∞`. -/
@[fun_prop]
theorem continuous_translateLp_apply (hp : p ≠ ∞) (f : Lp A p μ) :
    Continuous fun r : G => α.translateLp μ p r f :=
  (α.continuous_translateLp hp).comp (continuous_id.prodMk continuous_const)

end ContinuousTranslateLp

namespace ConvolutionAlgebra

section CompletionEquiv

variable {G A : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [NonUnitalCStarAlgebra A] {α : CStarAction G A} {μ : Measure G}

@[simp]
theorem toL1_coefficientMul [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]
    (a : A) (f : ConvolutionAlgebra α μ) :
    CompactlySupportedL1.toL1 ℂ (coefficientMul a f) =
      (ContinuousLinearMap.mul ℂ A a).compLp (CompactlySupportedL1.toL1 ℂ f) := by
  refine Lp.ext ?_
  filter_upwards [CompactlySupportedL1.coeFn_toL1 ℂ (coefficientMul a f),
    (ContinuousLinearMap.mul ℂ A a).coeFn_compLp (CompactlySupportedL1.toL1 ℂ f),
    CompactlySupportedL1.coeFn_toL1 ℂ f] with s h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply']

@[simp]
theorem toL1_translateLIE [OpensMeasurableSpace G] [IsTopologicalGroup G] [MeasurableMul G]
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] (r : G) (f : ConvolutionAlgebra α μ) :
    CompactlySupportedL1.toL1 ℂ (translateLIE r f) =
      α.translateLp μ 1 r (CompactlySupportedL1.toL1 ℂ f) := by
  rw [CompactlySupportedL1.toL1_eq_toLp ℂ, CompactlySupportedL1.toL1_eq_toLp ℂ]
  simpa only [toFun_translateLIE] using (α.translateLp_toLp (μ := μ) r f.toFun).symm

variable [R1Space G] [WeaklyLocallyCompactSpace G] [BorelSpace G]
  [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]

@[simp]
theorem completionEquivL1_completion_coefficientMul (a : A)
    (x : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ ((coefficientMul a).completion x) =
      (ContinuousLinearMap.mul ℂ A a).compLp
        (CompactlySupportedL1.completionEquivL1 α A μ ℂ x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).continuous.comp
        (coefficientMul a).completion.continuous)
      (((ContinuousLinearMap.mul ℂ A a).compLpL 1 μ).continuous.comp
        (CompactlySupportedL1.completionEquivL1 α A μ ℂ).continuous)
  | ih f =>
    rw [ContinuousLinearMap.completion_apply_coe, CompactlySupportedL1.completionEquivL1_coe,
      CompactlySupportedL1.completionEquivL1_coe, toL1_coefficientMul]

@[simp]
theorem completionEquivL1_map_coefficientMul (a : A)
    (x : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ (Completion.map (coefficientMul a) x) =
      (ContinuousLinearMap.mul ℂ A a).compLp
        (CompactlySupportedL1.completionEquivL1 α A μ ℂ x) := by
  rw [← ContinuousLinearMap.coe_completion, completionEquivL1_completion_coefficientMul]

@[simp]
theorem completionEquivL1_symm_compLp_mul (a : A) (f : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm
        ((ContinuousLinearMap.mul ℂ A a).compLp f) =
      (coefficientMul a).completion
        ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm f) := by
  apply (CompactlySupportedL1.completionEquivL1 α A μ ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_completion_coefficientMul,
    LinearIsometryEquiv.apply_symm_apply]

end CompletionEquiv

section TranslateCompletion

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

theorem completionEquivL1_completion_translateLIE (r : G)
    (x : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ ((translateLIE r).completion x) =
      α.translateLp μ 1 r (CompactlySupportedL1.completionEquivL1 α A μ ℂ x) := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f =>
    rw [LinearIsometryEquiv.completion_apply_coe, CompactlySupportedL1.completionEquivL1_coe,
      CompactlySupportedL1.completionEquivL1_coe, toL1_translateLIE]

@[simp]
theorem completionEquivL1_map_translateLIE (r : G)
    (x : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ (Completion.map (translateLIE r) x) =
      α.translateLp μ 1 r (CompactlySupportedL1.completionEquivL1 α A μ ℂ x) := by
  simpa only [LinearIsometryEquiv.coe_completion] using
    completionEquivL1_completion_translateLIE (α := α) r x

@[simp]
theorem completionEquivL1_symm_translateLp (r : G) (f : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm (α.translateLp μ 1 r f) =
      Completion.map (translateLIE r)
        ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm f) := by
  apply (CompactlySupportedL1.completionEquivL1 α A μ ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_map_translateLIE,
    LinearIsometryEquiv.apply_symm_apply]

end TranslateCompletion

end ConvolutionAlgebra

section ConvolutionL1

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) {μ : Measure G} [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

omit [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem norm_compLp_mul_translateLp_le (a : A) (r : G) (g : Lp A 1 μ) :
    ‖(ContinuousLinearMap.mul ℂ A a).compLp (α.translateLp μ 1 r g)‖ ≤ ‖a‖ * ‖g‖ := by
  calc
    ‖(ContinuousLinearMap.mul ℂ A a).compLp (α.translateLp μ 1 r g)‖ ≤
        ‖ContinuousLinearMap.mul ℂ A a‖ * ‖α.translateLp μ 1 r g‖ :=
      ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ ‖a‖ * ‖g‖ := by
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℂ A a)
        (norm_nonneg g)

omit [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem norm_op_compLp_mul_translateLp_le
    (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ) (hN_norm : ∀ r, ‖N r‖ ≤ 1)
    (a : A) (r : G) (g : Lp A 1 μ) :
    ‖N r ((ContinuousLinearMap.mul ℂ A a).compLp (α.translateLp μ 1 r g))‖ ≤ ‖a‖ * ‖g‖ := by
  calc
    ‖N r ((ContinuousLinearMap.mul ℂ A a).compLp (α.translateLp μ 1 r g))‖ ≤
        1 * ‖(ContinuousLinearMap.mul ℂ A a).compLp (α.translateLp μ 1 r g)‖ :=
      (N r).le_of_opNorm_le (hN_norm r) _
    _ ≤ ‖a‖ * ‖g‖ := by
      rw [one_mul]
      exact α.norm_compLp_mul_translateLp_le a r g

/-- The `Lp A 1 μ`-valued integrand `r ↦ (f r) • (r • g)` of a twisted convolution is Bochner
integrable, with neither local compactness of `G`, separability of `A`, nor σ-finiteness of `μ`. -/
theorem integrable_mul_translateLp {f : G → A} (hf : Integrable f μ) (g : Lp A 1 μ) :
    Integrable (fun r => (ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) μ := by
  let B : Lp A 1 μ →L[ℂ] A →L[ℂ] Lp A 1 μ := ((ContinuousLinearMap.mul ℂ A).compLpL₂ 1 μ).flip
  have hmeas : AEStronglyMeasurable
      (fun r => B (α.translateLp μ 1 r g) (f r)) μ :=
    hf.aefinStronglyMeasurable.aestronglyMeasurable_clm_apply
      (B.continuous.comp (α.continuous_translateLp_apply ENNReal.one_ne_top g))
  exact (hf.norm.mul_const ‖g‖).mono' hmeas
    (.of_forall fun r => α.norm_compLp_mul_translateLp_le (f r) r g)

private theorem integrable_op_mul_translateLp
    (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ)
    (hN_cont : ∀ u : Lp A 1 μ, Continuous fun r => N r u)
    (hN_norm : ∀ r, ‖N r‖ ≤ 1) {f : G → A} (hf : Integrable f μ) (g : Lp A 1 μ) :
    Integrable
      (fun r => N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) μ := by
  have hmeas : AEStronglyMeasurable
      (fun r => N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) μ :=
    (α.integrable_mul_translateLp hf g).aefinStronglyMeasurable
      |>.aestronglyMeasurable_apply_continuous hN_cont (fun r => (N r).continuous)
      (fun r => map_zero (N r))
  exact (hf.norm.mul_const ‖g‖).mono' hmeas
    (.of_forall fun r => α.norm_op_compLp_mul_translateLp_le N hN_norm (f r) r g)

omit [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
private theorem norm_integral_op_mul_translateLp_le
    (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ) (hN_norm : ∀ r, ‖N r‖ ≤ 1) (f g : Lp A 1 μ) :
    ‖∫ r, N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ‖ ≤
      ‖f‖ * ‖g‖ := by
  rw [L1.norm_eq_integral_norm f, ← integral_mul_const]
  exact norm_integral_le_of_norm_le ((L1.integrable_coeFn f).norm.mul_const _)
    (.of_forall fun r => α.norm_op_compLp_mul_translateLp_le N hN_norm (f r) r g)

variable (μ) in
private def convolutionL1Op (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ)
    (hN_cont : ∀ u : Lp A 1 μ, Continuous fun r => N r u)
    (hN_norm : ∀ r, ‖N r‖ ≤ 1) :
    Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  let hi (u v : Lp A 1 μ) : Integrable
      (fun r => N r ((ContinuousLinearMap.mul ℂ A (u r)).compLp (α.translateLp μ 1 r v))) μ :=
    α.integrable_op_mul_translateLp N hN_cont hN_norm (L1.integrable_coeFn u) v
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ
      (fun (f g : Lp A 1 μ) =>
        ∫ r, N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ)
      (fun f₁ f₂ g => by
        rw [← integral_add (hi f₁ g) (hi f₂ g)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f₁ f₂] with r hr
        rw [hr, Pi.add_apply, map_add, ContinuousLinearMap.add_compLp, map_add])
      (fun c f g => by
        rw [← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with r hr
        rw [hr, Pi.smul_apply, map_smul, ContinuousLinearMap.smul_compLp, map_smul])
      (fun f g₁ g₂ => by
        rw [← integral_add (hi f g₁) (hi f g₂)]
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only
        rw [map_add, ← ContinuousLinearMap.compLpL₂_apply_apply (p := 1) (μ := μ), map_add,
          ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.compLpL₂_apply_apply,
          map_add])
      (fun c f g => by
        rw [← integral_smul]
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only
        rw [map_smul, ← ContinuousLinearMap.compLpL₂_apply_apply (p := 1) (μ := μ), map_smul,
          ContinuousLinearMap.compLpL₂_apply_apply, map_smul]))
    1 fun f g => by simpa using α.norm_integral_op_mul_translateLp_le N hN_norm f g

private theorem convolutionL1Op_apply
    (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ)
    (hN_cont : ∀ u : Lp A 1 μ, Continuous fun r => N r u)
    (hN_norm : ∀ r, ‖N r‖ ≤ 1) (f g : Lp A 1 μ) :
    α.convolutionL1Op μ N hN_cont hN_norm f g =
      ∫ r, N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  (rfl)

private theorem convolutionL1Op_toLp_ae_eq
    (N : G → Lp A 1 μ →L[ℂ] Lp A 1 μ)
    (hN_cont : ∀ u : Lp A 1 μ, Continuous fun r => N r u)
    (hN_norm : ∀ r, ‖N r‖ ≤ 1)
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    (hN_ae : ∀ r (u : Lp A 1 μ), N r u =ᵐ[μ] fun s => M r (r⁻¹ * s) (u s))
    (f g : C_c(G, A)) {h : C_c(G, A)}
    (hh : ∀ s : G, h s = ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ) :
    α.convolutionL1Op μ N hN_cont hN_norm
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =ᵐ[μ] h := by
  set F : G → G → A := fun s r => M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s)))
  have hFc : Continuous (uncurry F) := by
    have hcoeff : Continuous fun q : G × G => f q.2 * α q.2 (g (q.2⁻¹ * q.1)) :=
      (f.continuous.comp continuous_snd).mul
        (α.continuous_apply continuous_snd
          (g.continuous.comp (continuous_snd.inv.mul continuous_fst)))
    have hM_op : ∀ v : A, Continuous fun q : G × G => M q.2 (q.2⁻¹ * q.1) v := fun v =>
      (hM_cont v).comp (continuous_snd.prodMk (continuous_snd.inv.mul continuous_fst))
    exact AddMonoidHomClass.continuous_apply_of_bound hM_op
      (fun q v => (M q.2 (q.2⁻¹ * q.1)).le_of_opNorm_le (hM_norm q.2 (q.2⁻¹ * q.1)) v) hcoeff
  have hFsupp (s r : G) (hsr : F s r ≠ 0) : r ∈ tsupport f ∧ r⁻¹ * s ∈ tsupport g := by
    refine ⟨subset_tsupport _ fun hf0 => hsr ?_, subset_tsupport _ fun hg0 => hsr ?_⟩
    · simp [F, hf0]
    · simp [F, hg0]
  have hFs : HasCompactSupport (uncurry F) :=
    hasCompactSupport_uncurry_of_inv_mul_mem f.hasCompactSupport g.hasCompactSupport hFsupp
  refine (L1.integrable_coeFn _).ae_eq_of_forall_setIntegral_eq _ _ h.integrable fun s _ hμs => ?_
  have hinner (r : G) :
      ∫ x in s, (N r ((ContinuousLinearMap.mul ℂ A (f r)).compLp
        (α.translateLp μ 1 r (CompactlySupportedContinuousMap.toLp 1 μ ℂ g))) : G → A) x ∂μ =
      ∫ x in s, F x r ∂μ := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hN_ae r _,
      (ContinuousLinearMap.mul ℂ A (f r)).coeFn_compLp
        (α.translateLp μ 1 r (CompactlySupportedContinuousMap.toLp 1 μ ℂ g)),
      α.coeFn_translateLp r (CompactlySupportedContinuousMap.toLp 1 μ ℂ g),
      (measurePreserving_mul_left μ r⁻¹).quasiMeasurePreserving.ae
        (CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ g)] with x h₀ h₁ h₂ h₃
    rw [h₀, h₁, ContinuousLinearMap.mul_apply', h₂, h₃]
  rw [← Set.setIntegralLp_apply (𝕜 := ℂ) s hμs, convolutionL1Op_apply,
    ← (Set.setIntegralLp (𝕜 := ℂ) s hμs).integral_comp_comm
      (α.integrable_op_mul_translateLp N hN_cont hN_norm (L1.integrable_coeFn _) _)]
  simp_rw [Set.setIntegralLp_apply, hh]
  refine (integral_congr_ae ?_).trans
    (integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := μ.restrict s)
      (f := fun r x => F x r) (hFc.comp continuous_swap)
      (hFs.comp_homeomorph (Homeomorph.prodComm G G)))
  filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ f] with r hr
  rw [hr, hinner r]

variable (μ) in
/-- **Twisted `L¹` convolution** for a C⋆-dynamical system, defined as the continuous bilinear map
`Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ` sending `(f, g)` to the `Lp A 1 μ`-valued Bochner integral
`∫ r, (f r) • (α.translateLp μ 1 r g) ∂μ`. -/
def convolutionL1 : Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  α.convolutionL1Op μ (fun _ => .id ℂ (Lp A 1 μ)) (fun _ => continuous_const)
    (fun _ => ContinuousLinearMap.norm_id_le)

/-- The defining `Lp A 1 μ`-valued Bochner integral for twisted `L¹` convolution. -/
theorem convolutionL1_apply (f g : Lp A 1 μ) :
    α.convolutionL1 μ f g =
      ∫ r, (ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g) ∂μ :=
  (rfl)

/-- Twisted `L¹` convolution of the `L¹` class of an integrable function `f` with `g`. -/
theorem convolutionL1_toL1 {f : G → A} (hf : Integrable f μ) (g : Lp A 1 μ) :
    α.convolutionL1 μ (hf.toL1 f) g =
      ∫ r, (ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g) ∂μ := by
  rw [convolutionL1_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with r hr
  rw [hr]

/-- **Submultiplicativity of twisted `L¹` convolution**: `‖f ⋆_α g‖₁ ≤ ‖f‖₁ * ‖g‖₁`. -/
theorem norm_convolutionL1_apply_le (f g : Lp A 1 μ) :
    ‖α.convolutionL1 μ f g‖ ≤ ‖f‖ * ‖g‖ :=
  α.norm_integral_op_mul_translateLp_le (fun _ => .id ℂ (Lp A 1 μ))
    (fun _ => ContinuousLinearMap.norm_id_le) f g

/-- Twisted `L¹` convolution has operator norm at most `1` as a bilinear map, including zero
algebras and the zero measure. -/
theorem norm_convolutionL1_le : ‖α.convolutionL1 μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f g => by
    simpa using α.norm_convolutionL1_apply_le f g

/-- On compactly supported continuous coefficient functions, `convolutionL1` is represented almost
everywhere by the pointwise twisted convolution integral `s ↦ ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ`. -/
theorem convolutionL1_toLp_ae_eq (f g : C_c(G, A)) :
    α.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =ᵐ[μ]
      α.convolution μ f g :=
  α.convolutionL1Op_toLp_ae_eq (fun _ => .id ℂ (Lp A 1 μ)) (fun _ => continuous_const)
    (fun _ => ContinuousLinearMap.norm_id_le) (fun _ _ => .id ℂ A) (fun _ => continuous_const)
    (fun _ _ => ContinuousLinearMap.norm_id_le) (fun _ _ => ae_of_all _ fun _ => rfl) f g
    (α.convolution_apply μ f g)

@[simp]
theorem convolutionL1_toLp (f g : C_c(G, A)) :
    α.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (α.convolution μ f g) :=
  Lp.ext ((α.convolutionL1_toLp_ae_eq f g).trans
    (CompactlySupportedContinuousMap.coeFn_toLp ℂ (α.convolution μ f g)).symm)

variable {α} in
/-- `CompactlySupportedL1.toL1 ℂ` turns the convolution product into `CStarAction.convolutionL1`. -/
@[simp]
theorem ConvolutionAlgebra.toL1_mul (f g : ConvolutionAlgebra α μ) :
    CompactlySupportedL1.toL1 ℂ (f * g) =
      α.convolutionL1 μ (CompactlySupportedL1.toL1 ℂ f) (CompactlySupportedL1.toL1 ℂ g) := by
  rw [CompactlySupportedL1.toL1_eq_toLp ℂ, CompactlySupportedL1.toL1_eq_toLp ℂ,
    CompactlySupportedL1.toL1_eq_toLp ℂ]
  simpa only [toFun_mul] using (α.convolutionL1_toLp (μ := μ) f.toFun g.toFun).symm

/-- Pointwise left coefficient multiplication is a left multiplier of twisted `L¹` convolution. -/
theorem compLp_mul_convolutionL1 (a : A) (f g : Lp A 1 μ) :
    (ContinuousLinearMap.mul ℂ A a).compLp (α.convolutionL1 μ f g) =
      α.convolutionL1 μ ((ContinuousLinearMap.mul ℂ A a).compLp f) g := by
  have hmul (b : A) (u : Lp A 1 μ) :
      (ContinuousLinearMap.mul ℂ A a).compLp ((ContinuousLinearMap.mul ℂ A b).compLp u) =
        (ContinuousLinearMap.mul ℂ A (a * b)).compLp u := by
    refine Lp.ext ?_
    filter_upwards [(ContinuousLinearMap.mul ℂ A a).coeFn_compLp
        ((ContinuousLinearMap.mul ℂ A b).compLp u),
      (ContinuousLinearMap.mul ℂ A b).coeFn_compLp u,
      (ContinuousLinearMap.mul ℂ A (a * b)).coeFn_compLp u] with s h₁ h₂ h₃
    rw [h₁, h₂, h₃, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.mul_apply', mul_assoc]
  let L : Lp A 1 μ →L[ℂ] Lp A 1 μ := (ContinuousLinearMap.mul ℂ A).compLpL₂ 1 μ a
  calc
    (ContinuousLinearMap.mul ℂ A a).compLp (α.convolutionL1 μ f g) =
        ∫ r, L ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ := by
      simpa only [L, convolutionL1_apply, ContinuousLinearMap.compLpL₂_apply_apply] using
        (L.integral_comp_comm (α.integrable_mul_translateLp (L1.integrable_coeFn f) g)).symm
    _ = α.convolutionL1 μ ((ContinuousLinearMap.mul ℂ A a).compLp f) g := by
      rw [convolutionL1_apply]
      refine integral_congr_ae ?_
      filter_upwards [(ContinuousLinearMap.mul ℂ A a).coeFn_compLp f] with r hr
      rw [ContinuousLinearMap.compLpL₂_apply_apply, hmul, hr, ContinuousLinearMap.mul_apply']

/-- Twisted left translation is a left multiplier of twisted `L¹` convolution. -/
theorem translateLp_convolutionL1 (r : G) (f g : Lp A 1 μ) :
    α.translateLp μ 1 r (α.convolutionL1 μ f g) =
      α.convolutionL1 μ (α.translateLp μ 1 r f) g := by
  let L : Lp A 1 μ →L[ℂ] Lp A 1 μ := (α.translateLp μ 1 r).toContinuousLinearEquiv
  calc
    α.translateLp μ 1 r (α.convolutionL1 μ f g) =
        ∫ s, L ((ContinuousLinearMap.mul ℂ A (f s)).compLp (α.translateLp μ 1 s g)) ∂μ := by
      simpa only [L, convolutionL1_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
        (L.integral_comp_comm (α.integrable_mul_translateLp (L1.integrable_coeFn f) g)).symm
    _ = ∫ s, (ContinuousLinearMap.mul ℂ A (α r (f (r⁻¹ * (r * s))))).compLp
          (α.translateLp μ 1 (r * s) g) ∂μ := by
      refine integral_congr_ae (.of_forall fun s => ?_)
      have hmul : α.translateLp μ 1 r (α.translateLp μ 1 s g) = α.translateLp μ 1 (r * s) g := by
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
      simp only [L, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        α.translateLp_compLp_mul, hmul, inv_mul_cancel_left]
    _ = ∫ t, (ContinuousLinearMap.mul ℂ A (α r (f (r⁻¹ * t)))).compLp
          (α.translateLp μ 1 t g) ∂μ :=
      integral_mul_left_eq_self
        (fun t => (ContinuousLinearMap.mul ℂ A (α r (f (r⁻¹ * t)))).compLp (α.translateLp μ 1 t g))
        r
    _ = α.convolutionL1 μ (α.translateLp μ 1 r f) g := by
      rw [convolutionL1_apply]
      refine integral_congr_ae ?_
      filter_upwards [α.coeFn_translateLp r f] with t ht
      rw [ht]

/-- Twisted `L¹` convolution is associative on `Lp A 1 μ`. -/
theorem convolutionL1_assoc (f g h : Lp A 1 μ) :
    α.convolutionL1 μ (α.convolutionL1 μ f g) h =
      α.convolutionL1 μ f (α.convolutionL1 μ g h) := by
  let R : Lp A 1 μ →L[ℂ] Lp A 1 μ := (α.convolutionL1 μ).flip h
  calc
    α.convolutionL1 μ (α.convolutionL1 μ f g) h =
        ∫ r, R ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ := by
      simpa only [R, convolutionL1_apply, ContinuousLinearMap.flip_apply] using
        (R.integral_comp_comm (α.integrable_mul_translateLp (L1.integrable_coeFn f) g)).symm
    _ = α.convolutionL1 μ f (α.convolutionL1 μ g h) := by
      rw [convolutionL1_apply]
      refine integral_congr_ae (.of_forall fun r => ?_)
      simp only [R, ContinuousLinearMap.flip_apply, ← α.compLp_mul_convolutionL1,
        ← α.translateLp_convolutionL1]

/-- For the trivial action on `ℂ`, `convolutionL1` coincides with the scalar group convolution
`MeasureTheory.Lp.convolutionL`. -/
@[simp]
theorem convolutionL1_trivial (f g : Lp ℂ 1 μ) :
    (trivial (G := G) (A := ℂ)).convolutionL1 μ f g =
      Lp.convolutionL μ 1 ENNReal.one_ne_top f g := by
  rw [convolutionL1_apply, Lp.convolutionL_apply]
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only
  rw [translateLp_trivial]
  refine Lp.ext ?_
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ (f r)).coeFn_compLp (Lp.leftTranslation μ 1 ℂ r g),
    Lp.coeFn_smul (f r) (Lp.leftTranslation μ 1 ℂ r g)] with s hs₁ hs₂
  rw [hs₁, ContinuousLinearMap.mul_apply', hs₂, Pi.smul_apply, smul_eq_mul]

end ConvolutionL1

section ConvolutionL1With

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
private def mulOp (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (r : G) : Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
    (fun v => (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
    ⟨1, fun _ => hM_norm _ _⟩

omit [μ.IsMulLeftInvariant] in
private theorem continuous_mulOp_apply
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (u : Lp A 1 μ) :
    Continuous fun r => mulOp μ M hM_cont hM_norm r u := by
  let F : G → G → A →L[ℂ] A := fun r s => M r (r⁻¹ * s)
  have hF : ∀ v : A, Continuous fun q : G × G => F q.1 q.2 v := fun v =>
    (hM_cont v).comp (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd))
  exact Lp.continuous_strongOperatorMultiplication_apply μ ENNReal.one_ne_top F hF
    (fun _ _ => hM_norm _ _) u

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
private theorem norm_mulOp_le
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (r : G) :
    ‖mulOp μ M hM_cont hM_norm r‖ ≤ 1 :=
  Lp.norm_strongOperatorMultiplication_le μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
    (fun v => (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
    ⟨1, fun _ => hM_norm _ _⟩ zero_le_one fun _ => hM_norm _ _

/-- The `Lp A 1 μ`-valued integrand of `CStarAction.convolutionL1With` is Bochner integrable on
a weakly locally compact topological group against any left-invariant Borel measure finite on
compact sets and inner regular on finite-measure sets. -/
theorem integrable_mul_translateLpWith
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) {f : G → A} (hf : Integrable f μ) (g : Lp A 1 μ) :
    Integrable
      (fun r =>
        Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
          (fun v =>
            (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
          ⟨1, fun _ => hM_norm _ _⟩
          ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) μ :=
  α.integrable_op_mul_translateLp (mulOp μ M hM_cont hM_norm)
    (continuous_mulOp_apply M hM_cont hM_norm) (norm_mulOp_le M hM_cont hM_norm) hf g

variable (μ) in
/-- **Twisted `L¹` convolution modulated by a contractive strongly continuous operator field**:
for `M : G → G → A →L[ℂ] A` strongly continuous on `G × G` with `‖M r t‖ ≤ 1`, this is the
continuous bilinear map `Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ` integrating
`r ↦ M_r ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))`, where `M_r` acts
pointwise almost everywhere on `Lp A 1 μ` by `u ↦ (s ↦ M r (r⁻¹ * s) (u s))` (via
`Lp.strongOperatorMultiplication`) and `(ContinuousLinearMap.mul ℂ A (f r)).compLp` is pointwise
left multiplication by `f r` in `A`. -/
def convolutionL1With
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) :
    Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  α.convolutionL1Op μ (mulOp μ M hM_cont hM_norm)
    (continuous_mulOp_apply M hM_cont hM_norm) (norm_mulOp_le M hM_cont hM_norm)

/-- The defining `Lp A 1 μ`-valued Bochner integral for `CStarAction.convolutionL1With`. -/
theorem convolutionL1With_apply
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ) :
    α.convolutionL1With μ M hM_cont hM_norm f g =
      ∫ r, Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
          (fun v =>
            (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
          ⟨1, fun _ => hM_norm _ _⟩
          ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  (rfl)

/-- Representative-independent Bochner integral formula for `CStarAction.convolutionL1With`:
if `f =ᵐ[μ] f₀`, `f` may be replaced by `f₀` in the outer integral. -/
theorem convolutionL1With_eq_integral_of_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) {f₀ : G → A} {f g : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) :
    α.convolutionL1With μ M hM_cont hM_norm f g =
      ∫ r, Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
          (fun v =>
            (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
          ⟨1, fun _ => hM_norm _ _⟩
          ((ContinuousLinearMap.mul ℂ A (f₀ r)).compLp (α.translateLp μ 1 r g)) ∂μ := by
  rw [convolutionL1With_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf₀] with r hr
  rw [hr]

/-- `CStarAction.convolutionL1With` applied to the `L¹` class of an integrable function `f₀`. -/
theorem convolutionL1With_toL1
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) {f₀ : G → A} (hf₀ : Integrable f₀ μ) (g : Lp A 1 μ) :
    α.convolutionL1With μ M hM_cont hM_norm (hf₀.toL1 f₀) g =
      ∫ r, Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
          (fun v =>
            (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
          ⟨1, fun _ => hM_norm _ _⟩
          ((ContinuousLinearMap.mul ℂ A (f₀ r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  α.convolutionL1With_eq_integral_of_ae_eq M hM_cont hM_norm hf₀.coeFn_toL1

/-- Submultiplicativity for `CStarAction.convolutionL1With`:
`‖α.convolutionL1With μ M ... f g‖₁ ≤ ‖f‖₁ * ‖g‖₁`. -/
theorem norm_convolutionL1With_apply_le
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ) :
    ‖α.convolutionL1With μ M hM_cont hM_norm f g‖ ≤ ‖f‖ * ‖g‖ :=
  α.norm_integral_op_mul_translateLp_le (mulOp μ M hM_cont hM_norm)
    (norm_mulOp_le M hM_cont hM_norm) f g

/-- `CStarAction.convolutionL1With` has operator norm at most `1` as a bilinear map. -/
theorem norm_convolutionL1With_le
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) :
    ‖α.convolutionL1With μ M hM_cont hM_norm‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun f g => by
    simpa using α.norm_convolutionL1With_apply_le M hM_cont hM_norm f g

/-- If `h : C_c(G, A)` realizes the pointwise integral
`h s = ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ` for every `s`, then
`α.convolutionL1With μ M hM_cont hM_norm` applied to the Bochner `L¹` classes of `f, g : C_c(G, A)`
is almost everywhere equal to `h`. -/
theorem convolutionL1With_toLp_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    (f g : C_c(G, A)) {h : C_c(G, A)}
    (hh : ∀ s : G, h s = ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ) :
    α.convolutionL1With μ M hM_cont hM_norm
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =ᵐ[μ] h :=
  α.convolutionL1Op_toLp_ae_eq (mulOp μ M hM_cont hM_norm)
    (continuous_mulOp_apply M hM_cont hM_norm) (norm_mulOp_le M hM_cont hM_norm) M hM_cont
    hM_norm (fun _ u => Lp.strongOperatorMultiplication_ae μ ENNReal.one_ne_top _ _ _ u) f g hh

/-- Specializing `CStarAction.convolutionL1With` to the identity operator field recovers
`CStarAction.convolutionL1`. -/
@[simp]
theorem convolutionL1With_id (f g : Lp A 1 μ) :
    α.convolutionL1With μ (fun _ _ => .id ℂ A) (fun _ => continuous_const)
      (fun _ _ => ContinuousLinearMap.norm_id_le) f g = α.convolutionL1 μ f g := by
  rw [convolutionL1With_apply, convolutionL1_apply]
  refine integral_congr_ae (.of_forall fun r => Lp.ext ?_)
  filter_upwards [Lp.strongOperatorMultiplication_ae (𝕜 := ℂ) (E := A) (E' := A) μ
    ENNReal.one_ne_top _ _ _
    ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))] with s hs
  rw [hs]
  rfl

end ConvolutionL1With

section CompletionMul

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

/-- `completionEquivL1` intertwines multiplication in the abstract `L¹` completion with
`CStarAction.convolutionL1` on `Lp A 1 μ`. -/
@[simp]
theorem ConvolutionAlgebra.completionEquivL1_mul
    (x y : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ (x * y) =
      α.convolutionL1 μ (CompactlySupportedL1.completionEquivL1 α A μ ℂ x)
        (CompactlySupportedL1.completionEquivL1 α A μ ℂ y) := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f g =>
    rw [← Completion.coe_mul', CompactlySupportedL1.completionEquivL1_coe,
      CompactlySupportedL1.completionEquivL1_coe, CompactlySupportedL1.completionEquivL1_coe,
      toL1_mul]

@[simp]
theorem ConvolutionAlgebra.completionEquivL1_symm_convolutionL1 (f g : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm (α.convolutionL1 μ f g) =
      (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm f *
        (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm g := by
  apply (CompactlySupportedL1.completionEquivL1 α A μ ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_mul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end CompletionMul

section InvolutionL1

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

/-- **Twisted `L¹` involution** on `Lp A 1 μ`, transported from the isometric `⋆`-operation on
`Completion (ConvolutionAlgebra α μ)` across `completionEquivL1`. -/
def twistedInvolutionL1 : Lp A 1 μ ≃ₗᵢ⋆[ℂ] Lp A 1 μ :=
  ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm.trans (starₗᵢ ℂ)).trans
    (CompactlySupportedL1.completionEquivL1 α A μ ℂ)

variable {μ}

section
variable {α}

@[simp]
theorem ConvolutionAlgebra.completionEquivL1_star (x : Completion (ConvolutionAlgebra α μ)) :
    CompactlySupportedL1.completionEquivL1 α A μ ℂ (star x) =
      α.twistedInvolutionL1 μ (CompactlySupportedL1.completionEquivL1 α A μ ℂ x) := by
  simp only [twistedInvolutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

@[simp]
theorem ConvolutionAlgebra.completionEquivL1_symm_twistedInvolutionL1 (f : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm (α.twistedInvolutionL1 μ f) =
      star ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm f) := by
  simp only [twistedInvolutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

@[simp]
theorem ConvolutionAlgebra.toL1_star (f : ConvolutionAlgebra α μ) :
    CompactlySupportedL1.toL1 ℂ (star f) =
      α.twistedInvolutionL1 μ (CompactlySupportedL1.toL1 ℂ f) := by
  rw [← CompactlySupportedL1.completionEquivL1_coe, Completion.coe_star,
    completionEquivL1_star, CompactlySupportedL1.completionEquivL1_coe]

end

@[simp]
theorem twistedInvolutionL1_toLp (f : C_c(G, A)) :
    α.twistedInvolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (α.twistedInvolution f) := by
  simpa only [CompactlySupportedL1.toL1_eq_toLp, CompactlySupportedL1.toFun_ofFun,
    ConvolutionAlgebra.toFun_star] using
    (ConvolutionAlgebra.toL1_star (α := α) (μ := μ) (CompactlySupportedL1.ofFun f)).symm

@[simp]
theorem twistedInvolutionL1_twistedInvolutionL1 (f : Lp A 1 μ) :
    α.twistedInvolutionL1 μ (α.twistedInvolutionL1 μ f) = f := by
  simp only [twistedInvolutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply, star_star,
    LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem twistedInvolutionL1_symm :
    (α.twistedInvolutionL1 μ).symm = α.twistedInvolutionL1 μ :=
  LinearIsometryEquiv.ext fun f =>
    (LinearIsometryEquiv.symm_apply_eq _).2 (α.twistedInvolutionL1_twistedInvolutionL1 f).symm

/-- The twisted `L¹` involution reverses twisted `L¹` convolution. -/
theorem twistedInvolutionL1_convolutionL1 (f g : Lp A 1 μ) :
    α.twistedInvolutionL1 μ (α.convolutionL1 μ f g) =
      α.convolutionL1 μ (α.twistedInvolutionL1 μ g) (α.twistedInvolutionL1 μ f) := by
  apply (CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm.injective
  simp only [ConvolutionAlgebra.completionEquivL1_symm_twistedInvolutionL1,
    ConvolutionAlgebra.completionEquivL1_symm_convolutionL1]
  exact star_mul ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm f)
    ((CompactlySupportedL1.completionEquivL1 α A μ ℂ).symm g)

end InvolutionL1

section ActionPointwise

variable {G A : Type*} [Group G] [TopologicalSpace G] [R1Space G] [MeasurableSpace G]
  [BorelSpace G] [NonUnitalCStarAlgebra A] (α : CStarAction G A)

private theorem integrable_action_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (u : Lp A 1 μ) : Integrable (fun s => α s (u s)) μ :=
  (L1.integrable_coeFn u).mono
    (α.aestronglyMeasurable_apply (L1.integrable_coeFn u).aefinStronglyMeasurable)
    (.of_forall fun s => (StarAlgEquiv.norm_map (α s) (u s)).le)

private def actionPointwiseL1 {μ : Measure G} [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ →ₗᵢ[ℂ] Lp A 1 μ where
  toFun u := (α.integrable_action_apply u).toL1 _
  map_add' u v := by
    refine Lp.ext ?_
    filter_upwards [(α.integrable_action_apply (u + v)).coeFn_toL1,
      Lp.coeFn_add ((α.integrable_action_apply u).toL1 _)
        ((α.integrable_action_apply v).toL1 _),
      (α.integrable_action_apply u).coeFn_toL1,
      (α.integrable_action_apply v).coeFn_toL1,
      Lp.coeFn_add u v] with s h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, map_add]
  map_smul' c u := by
    simp only [RingHom.id_apply]
    refine Lp.ext ?_
    filter_upwards [(α.integrable_action_apply (c • u)).coeFn_toL1,
      Lp.coeFn_smul c ((α.integrable_action_apply u).toL1 _),
      (α.integrable_action_apply u).coeFn_toL1,
      Lp.coeFn_smul c u] with s h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply, h₃, h₄, Pi.smul_apply, map_smul]
  norm_map' u := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [(α.integrable_action_apply u).coeFn_toL1] with s hs
    rw [hs, StarAlgEquiv.norm_map]

private theorem coeFn_actionPointwiseL1 {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (u : Lp A 1 μ) :
    α.actionPointwiseL1 u =ᵐ[μ] fun s => α s (u s) :=
  (α.integrable_action_apply u).coeFn_toL1

end ActionPointwise

section RegularHaar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  (α : CStarAction G A) {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

private theorem twistedInvolutionL1_toL1 (g : ConvolutionAlgebra α μ) :
    α.twistedInvolutionL1 μ (CompactlySupportedL1.toL1 ℂ g) =
      α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g))) := by
  rw [← ConvolutionAlgebra.toL1_star]
  refine Lp.ext ?_
  filter_upwards [CompactlySupportedL1.coeFn_toL1 ℂ (star g),
    α.coeFn_actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g))),
    Lp.coeFn_star (Lp.modularInversion μ 1 ℝ (CompactlySupportedL1.toL1 ℂ g)),
    Lp.coeFn_modularInversion (𝕜 := ℝ) (CompactlySupportedL1.toL1 ℂ g),
    (Measure.quasiMeasurePreserving_inv_of_regular μ).ae (CompactlySupportedL1.coeFn_toL1 ℂ g)]
    with s h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂, h₃, Pi.star_apply, h₄, h₅]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, star_smul, star_trivial]
  have hstar : (star g).toFun s = α.twistedInvolution g.toFun s :=
    congrArg (fun φ : C_c(G, A) => φ s) (ConvolutionAlgebra.toFun_star g)
  rw [twistedInvolution_apply, ← map_smul, Complex.coe_smul] at hstar
  exact hstar

private theorem twistedInvolutionL1_eq_actionPointwiseL1 (f : Lp A 1 μ) :
    α.twistedInvolutionL1 μ f = α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ f)) := by
  have hc₁ : Continuous (α.twistedInvolutionL1 μ) := (α.twistedInvolutionL1 μ).continuous
  have hc₂ : Continuous fun u : Lp A 1 μ =>
      α.actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ u)) :=
    α.actionPointwiseL1.continuous.comp
      (continuous_star.comp (Lp.modularInversion μ 1 ℝ).continuous)
  refine congrFun ((CompactlySupportedL1.denseRange_toL1 ℂ
    (tag := α) (E := A) (μ := μ)).equalizer hc₁ hc₂ ?_) f
  ext g : 1
  exact α.twistedInvolutionL1_toL1 g

/-- For a regular Haar measure, the twisted `L¹` involution is represented almost everywhere by
`s ↦ (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹))`. -/
theorem coeFn_twistedInvolutionL1 (f : Lp A 1 μ) :
    α.twistedInvolutionL1 μ f =ᵐ[μ]
      fun s => (Measure.modularCharacter s : ℝ) • α s (star (f s⁻¹)) := by
  rw [α.twistedInvolutionL1_eq_actionPointwiseL1 f]
  filter_upwards [α.coeFn_actionPointwiseL1 (star (Lp.modularInversion μ 1 ℝ f)),
    Lp.coeFn_star (Lp.modularInversion μ 1 ℝ f),
    Lp.coeFn_modularInversion (𝕜 := ℝ) f] with s h₁ h₂ h₃
  rw [h₁, h₂, Pi.star_apply, h₃]
  simp only [ENNReal.toReal_one, inv_one, Real.rpow_one, star_smul, star_trivial]
  rw [← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- For the trivial action and a regular Haar measure, `twistedInvolutionL1` is pointwise `star`
composed with `MeasureTheory.Lp.modularInversion`. -/
@[simp]
theorem twistedInvolutionL1_trivial (f : Lp A 1 μ) :
    (trivial (G := G) (A := A)).twistedInvolutionL1 μ f =
      star (Lp.modularInversion μ 1 ℂ f) := by
  refine Lp.ext ?_
  filter_upwards [(trivial (G := G) (A := A)).coeFn_twistedInvolutionL1 f,
    Lp.coeFn_star (Lp.modularInversion μ 1 ℂ f),
    Lp.coeFn_modularInversion (𝕜 := ℂ) f] with s h₁ h₂ h₃
  rw [h₁, trivial_apply, h₂, Pi.star_apply, h₃]
  simp [ENNReal.toReal_one, star_smul]

section PointwiseConvolution

variable [T2Space G]

omit [μ.IsHaarMeasure] in
/-- Simultaneously enclose three `Lp A 1 μ` functions inside one σ-compact open subgroup outside
which all three vanish `μ`-almost everywhere. -/
private theorem exists_openSubgroup_isSigmaCompact_triple (f g h : Lp A 1 μ) :
    ∃ H : OpenSubgroup G, IsSigmaCompact (H : Set G) ∧
      (f : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 ∧
      (g : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 ∧
      (h : G → A) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
  let F : Fin 3 → G → ℝ := fun i x =>
    match i with
    | 0 => ‖f x‖
    | 1 => ‖g x‖
    | 2 => ‖h x‖
  have hF (i : Fin 3) : AEFinStronglyMeasurable (F i) μ := by
    fin_cases i
    · exact (L1.integrable_coeFn f).norm.aefinStronglyMeasurable
    · exact (L1.integrable_coeFn g).norm.aefinStronglyMeasurable
    · exact (L1.integrable_coeFn h).norm.aefinStronglyMeasurable
  obtain ⟨H, hH, hFH⟩ := exists_openSubgroup_isSigmaCompact_forall_ae_eq_zero hF
  refine ⟨H, hH, ?_, ?_, ?_⟩
  · filter_upwards [hFH 0] with x hx
    exact norm_eq_zero.1 hx
  · filter_upwards [hFH 1] with x hx
    exact norm_eq_zero.1 hx
  · filter_upwards [hFH 2] with x hx
    exact norm_eq_zero.1 hx

/-- **Pointwise representation of `CStarAction.convolutionL1With` on regular Haar groups.**
On a locally compact Hausdorff group with a regular Haar measure `μ` (without σ-compactness or
second countability), for any strongly continuous contractive operator field
`M : G → G → A →L[ℂ] A` and `f, g : Lp A 1 μ`, `α.convolutionL1With μ M hM_cont hM_norm f g`
agrees `μ`-almost everywhere with the pointwise integral
`s ↦ ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ`. -/
theorem coeFn_convolutionL1With
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1) (f g : Lp A 1 μ) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f r * α r (g (r⁻¹ * s))) ∂μ := by
  obtain ⟨H, hH, hf_off, hg_off, hconv_off⟩ :=
    exists_openSubgroup_isSigmaCompact_triple (μ := μ) f g
      (α.convolutionL1With μ M hM_cont hM_norm f g)
  have hH_meas : MeasurableSet (H : Set G) := H.isOpen.measurableSet
  have _ : SigmaCompactSpace H := isSigmaCompact_iff_sigmaCompactSpace.1 hH
  let ν : Measure H := μ.comap ((↑) : H → G)
  have _ : SigmaFinite ν := H.sigmaFinite_comap μ hH
  have hf_sub : Integrable (fun r : H => f (r : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hf_off).1 (L1.integrable_coeFn f)
  have hg_sub : Integrable (fun x : H => g (x : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hg_off).1 (L1.integrable_coeFn g)
  have hconv_sub : Integrable
      (fun x : H => (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) (x : G)) ν :=
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hH_meas hconv_off).1 (L1.integrable_coeFn _)
  -- Product integrand `(x, r) ↦ M r (r⁻¹ * x) (f r * α r (g (r⁻¹ * x)))` on `H × H`.
  let G₂ : H × H → A := fun q =>
    M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)
      (f (q.2 : G) * α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G)))
  have hG₂_int {s₀ : Set H} (hνs₀ : ν s₀ < ∞) :
      Integrable G₂ ((ν.restrict s₀).prod ν) := by
    let u : H × H → A × A := fun q => (f (q.2 : G), g ((q.2⁻¹ * q.1 : H) : G))
    have hu₁ : AEStronglyMeasurable (fun q : H × H => f (q.2 : G)) ((ν.restrict s₀).prod ν) :=
      hf_sub.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hu₂ : AEStronglyMeasurable (fun q : H × H => g ((q.2⁻¹ * q.1 : H) : G))
        ((ν.restrict s₀).prod ν) :=
      hg_sub.aestronglyMeasurable.comp_inv_mul_swap_prod
    have hu : AEStronglyMeasurable u ((ν.restrict s₀).prod ν) := hu₁.prodMk hu₂
    let Φ : H × H → A × A → A := fun q ab =>
      M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G) (ab.1 * α (q.2 : G) ab.2)
    have hΦ_meas (ab : A × A) : AEStronglyMeasurable (fun q : H × H => Φ q ab)
        ((ν.restrict s₀).prod ν) := by
      refine (Continuous.stronglyMeasurable_prod_of_sigmaCompact ?_).aestronglyMeasurable
      have h1 : Continuous fun q : H × H => (q.2 : G) :=
        continuous_subtypeVal.comp continuous_snd
      have h2 : Continuous fun q : H × H => ((q.2⁻¹ * q.1 : H) : G) :=
        continuous_subtypeVal.comp (continuous_snd.inv.mul continuous_fst)
      have h3 : Continuous fun q : H × H => ab.1 * α (q.2 : G) ab.2 :=
        continuous_const.mul ((α.continuous_orbit ab.2).comp h1)
      have hM_op : ∀ v : A, Continuous fun q : H × H => M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G) v :=
        fun v => (hM_cont v).comp (h1.prodMk h2)
      exact AddMonoidHomClass.continuous_apply_of_bound hM_op
        (fun q v => (M _ _).le_of_opNorm_le (hM_norm _ _) v) h3
    have hΦ_cont (q : H × H) : ContinuousAt (Φ q) (u q) := by
      refine Continuous.continuousAt ?_
      have hlin : Continuous fun ab : A × A => ab.1 * α (q.2 : G) ab.2 :=
        continuous_fst.mul ((StarAlgEquiv.isometry (α (q.2 : G))).continuous.comp continuous_snd)
      exact (M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)).continuous.comp hlin
    have hG₂_meas : AEStronglyMeasurable G₂ ((ν.restrict s₀).prod ν) :=
      hu.apply_of_forall_of_continuousAt hΦ_meas (.of_forall hΦ_cont)
    have hnorm : Integrable (fun q : H × H => ‖f (q.2 : G)‖ * ‖g ((q.2⁻¹ * q.1 : H) : G)‖)
        ((ν.restrict s₀).prod ν) :=
      Integrable.smul_comp_inv_mul_swap_restrict_prod (𝕜 := ℝ) (E := ℝ)
        hf_sub.norm (memLp_one_iff_integrable.2 hg_sub.norm) hνs₀
    refine hnorm.mono' hG₂_meas (.of_forall fun q => ?_)
    calc
      ‖G₂ q‖ ≤ 1 * ‖f (q.2 : G) * α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G))‖ := by
        simpa only [one_mul] using
          (M (q.2 : G) ((q.2⁻¹ * q.1 : H) : G)).le_of_opNorm_le (hM_norm _ _) _
      _ ≤ ‖f (q.2 : G)‖ * ‖α (q.2 : G) (g ((q.2⁻¹ * q.1 : H) : G))‖ := by
        rw [one_mul]
        exact norm_mul_le _ _
      _ = ‖f (q.2 : G)‖ * ‖g ((q.2⁻¹ * q.1 : H) : G)‖ := by rw [StarAlgEquiv.norm_map]
  -- Helper: pointwise convolution integrand vanishes a.e. outside `H`, so its integral on `G`
  -- equals its integral on `(H, ν)` at every `x : H`.
  have houter (x : H) :
      ∫ r : G, M r (r⁻¹ * (x : G)) (f r * α r (g (r⁻¹ * (x : G)))) ∂μ =
        ∫ r : H, G₂ (x, r) ∂ν := by
    have hx_off : (fun r : G => M r (r⁻¹ * (x : G))
        (f r * α r (g (r⁻¹ * (x : G))))) =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
      filter_upwards [hf_off] with r hr
      simp [hr]
    rw [integral_eq_subtype_comap_of_ae_eq_zero hH_meas hx_off]
    rfl
  -- Helper: set integrals of functions over `s₀ ⊆ H` match set integrals over `s = (↑) '' s₀ ⊆ G`.
  have hset_int {s₀ : Set H} (hs₀ : MeasurableSet s₀) (F : G → A) :
      ∫ x in ((↑) : H → G) '' s₀, F x ∂μ = ∫ x in s₀, F (x : G) ∂ν := by
    let s : Set G := ((↑) : H → G) '' s₀
    have hs_meas : MeasurableSet s := H.measurableEmbedding_coe.measurableSet_image.2 hs₀
    have hs_sub : s ⊆ (H : Set G) := Subtype.coe_image_subset (H : Set G) s₀
    have hind : s.indicator F =ᵐ[μ.restrict (H : Set G)ᶜ] 0 := by
      filter_upwards [ae_restrict_mem hH_meas.compl] with x hx
      exact Set.indicator_of_notMem (fun hys => hx (hs_sub hys)) F
    rw [← integral_indicator hs_meas, integral_eq_subtype_comap_of_ae_eq_zero hH_meas hind,
      ← integral_indicator hs₀]
    congr 1 with x
    simp [s, Set.indicator_image Subtype.coe_injective]
    rfl
  -- Compare on `H` by set integrals over finite-measure subsets, and show both vanish on `Hᶜ`.
  refine ae_of_ae_restrict_of_ae_restrict_compl (H : Set G) ?_ ?_
  · refine (ae_restrict_iff_subtype hH_meas).2 ?_
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun s₀ _ _ => hconv_sub.integrableOn)
      (fun s₀ _ hνs₀ => ((hG₂_int hνs₀).integral_prod_left).congr
        (.of_forall fun x => (houter x).symm))
      fun s₀ hs₀ hνs₀ => ?_
    let s : Set G := ((↑) : H → G) '' s₀
    have hs_meas : MeasurableSet s := H.measurableEmbedding_coe.measurableSet_image.2 hs₀
    have hs_sub : s ⊆ (H : Set G) := Subtype.coe_image_subset (H : Set G) s₀
    have hμs : μ s < ∞ := by
      have hμ_eq : μ s = ν s₀ := by
        rw [← Set.inter_eq_left.2 hs_sub, ← Measure.restrict_apply hs_meas,
          ← map_comap_subtypeVal hH_meas]
        exact (Measure.map_apply H.measurableEmbedding_coe.measurable hs_meas).trans
          (congrArg ν (Subtype.val_injective.preimage_image s₀))
      exact hμ_eq ▸ hνs₀
    let S := Set.setIntegralLp (𝕜 := ℝ) (F := A) (p := 1) s hμs
    have hint := α.integrable_mul_translateLpWith M hM_cont hM_norm (L1.integrable_coeFn f) g
    have hS : ∫ r : G, ∫ x in s, M r (r⁻¹ * x) (f r * α r (g (r⁻¹ * x))) ∂μ ∂μ =
        ∫ r : H, ∫ x in s, M (r : G) ((r : G)⁻¹ * x)
          (f (r : G) * α (r : G) (g ((r : G)⁻¹ * x))) ∂μ ∂ν := by
      refine integral_eq_subtype_comap_of_ae_eq_zero hH_meas ?_
      filter_upwards [hf_off] with r hr
      simp [hr]
    calc
      ∫ x in s₀, (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) (x : G) ∂ν
          = ∫ x in s, (α.convolutionL1With μ M hM_cont hM_norm f g : G → A) x ∂μ :=
            (hset_int hs₀ _).symm
      _ = S (α.convolutionL1With μ M hM_cont hM_norm f g) := (Set.setIntegralLp_apply s hμs _).symm
      _ = ∫ r : G, S (Lp.strongOperatorMultiplication μ ENNReal.one_ne_top (fun s => M r (r⁻¹ * s))
            (fun v =>
              (hM_cont v).comp (continuous_const.prodMk (continuous_const.inv.mul continuous_id)))
            ⟨1, fun _ => hM_norm _ _⟩
            ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) ∂μ := by
          rw [α.convolutionL1With_apply, ← S.integral_comp_comm hint]
      _ = ∫ r : G, ∫ x in s, M r (r⁻¹ * x) (f r * α r (g (r⁻¹ * x))) ∂μ ∂μ := by
          refine integral_congr_ae (.of_forall fun r => ?_)
          dsimp only [S]
          rw [Set.setIntegralLp_apply]
          refine integral_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [Lp.strongOperatorMultiplication_ae (𝕜 := ℂ) (E := A) (E' := A) μ
              ENNReal.one_ne_top _ _ _
              ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)),
            (ContinuousLinearMap.mul ℂ A (f r)).coeFn_compLp (α.translateLp μ 1 r g),
            α.coeFn_translateLp r g] with x h₀ h₁ h₂
          rw [h₀, h₁, ContinuousLinearMap.mul_apply', h₂]
      _ = ∫ r : H, ∫ x in s, M (r : G) ((r : G)⁻¹ * x)
            (f (r : G) * α (r : G) (g ((r : G)⁻¹ * x))) ∂μ ∂ν := hS
      _ = ∫ r : H, ∫ x in s₀, G₂ (x, r) ∂ν ∂ν := by
          refine integral_congr_ae (.of_forall fun r => ?_)
          exact hset_int hs₀ _
      _ = ∫ x in s₀, ∫ r : H, G₂ (x, r) ∂ν ∂ν :=
          (integral_integral_swap (hG₂_int hνs₀)).symm
      _ = ∫ x in s₀, ∫ r : G, M r (r⁻¹ * (x : G))
            (f r * α r (g (r⁻¹ * (x : G)))) ∂μ ∂ν := by
          refine integral_congr_ae (.of_forall fun x => (houter x).symm)
  · filter_upwards [hconv_off, ae_restrict_mem hH_meas.compl] with x hx₁ hxH
    rw [hx₁, Pi.zero_apply]
    symm
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(ae_restrict_iff' hH_meas.compl).1 hf_off,
      (Measure.quasiMeasurePreserving_inv_mul_of_regular μ x).ae
        ((ae_restrict_iff' hH_meas.compl).1 hg_off)] with r hfr hgr
    by_cases hr : r ∈ (H : Set G)
    · have hrx : r⁻¹ * x ∉ (H : Set G) := fun h => hxH (by simpa using H.mul_mem hr h)
      simp [hgr hrx]
    · simp [hfr hr]

/-- Representative-independent almost-everywhere formula for `CStarAction.convolutionL1With` against
a regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1With_of_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    {f₀ g₀ : G → A} {f g : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    α.convolutionL1With μ M hM_cont hM_norm f g =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ := by
  filter_upwards [α.coeFn_convolutionL1With M hM_cont hM_norm f g] with s hs
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [hf₀, (Measure.quasiMeasurePreserving_inv_mul_of_regular μ s).ae hg₀]
    with r hrf hrg
  rw [hrf, hrg]

/-- Almost-everywhere formula for `CStarAction.convolutionL1With` applied to the `L¹` classes of two
integrable functions `f₀` and `g₀` against a regular Haar measure on a locally compact Hausdorff
group. -/
theorem convolutionL1With_toL1_ae_eq
    (M : G → G → A →L[ℂ] A)
    (hM_cont : ∀ v : A, Continuous fun q : G × G => M q.1 q.2 v)
    (hM_norm : ∀ r t, ‖M r t‖ ≤ 1)
    {f₀ g₀ : G → A} (hf₀ : Integrable f₀ μ) (hg₀ : Integrable g₀ μ) :
    α.convolutionL1With μ M hM_cont hM_norm (hf₀.toL1 f₀) (hg₀.toL1 g₀) =ᵐ[μ] fun s =>
      ∫ r, M r (r⁻¹ * s) (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ :=
  α.coeFn_convolutionL1With_of_ae_eq M hM_cont hM_norm hf₀.coeFn_toL1 hg₀.coeFn_toL1

/-- **Pointwise representation of `CStarAction.convolutionL1` on regular Haar groups.**
On a locally compact Hausdorff group with a regular Haar measure `μ`, for `f, g : Lp A 1 μ`,
`α.convolutionL1 μ f g` agrees `μ`-almost everywhere with the pointwise twisted convolution
integral `s ↦ ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ`. -/
theorem coeFn_convolutionL1 (f g : Lp A 1 μ) :
    α.convolutionL1 μ f g =ᵐ[μ] fun s => ∫ r, f r * α r (g (r⁻¹ * s)) ∂μ := by
  simpa [convolutionL1With_id] using
    α.coeFn_convolutionL1With (fun _ _ => .id ℂ A) (fun _ => continuous_const)
      (fun _ _ => ContinuousLinearMap.norm_id_le) f g

/-- Representative-independent almost-everywhere formula for `CStarAction.convolutionL1` against a
regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1_of_ae_eq {f₀ g₀ : G → A} {f g : Lp A 1 μ}
    (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    α.convolutionL1 μ f g =ᵐ[μ] fun s => ∫ r, f₀ r * α r (g₀ (r⁻¹ * s)) ∂μ := by
  simpa [convolutionL1With_id] using
    α.coeFn_convolutionL1With_of_ae_eq (fun _ _ => .id ℂ A) (fun _ => continuous_const)
      (fun _ _ => ContinuousLinearMap.norm_id_le) hf₀ hg₀

/-- Almost-everywhere formula for `CStarAction.convolutionL1` applied to the `L¹` classes of two
integrable functions `f₀` and `g₀` against a regular Haar measure on a locally compact Hausdorff
group. -/
theorem convolutionL1_toL1_ae_eq {f₀ g₀ : G → A} (hf₀ : Integrable f₀ μ)
    (hg₀ : Integrable g₀ μ) :
    α.convolutionL1 μ (hf₀.toL1 f₀) (hg₀.toL1 g₀) =ᵐ[μ] fun s =>
      ∫ r, f₀ r * α r (g₀ (r⁻¹ * s)) ∂μ :=
  α.coeFn_convolutionL1_of_ae_eq hf₀.coeFn_toL1 hg₀.coeFn_toL1

end PointwiseConvolution

end RegularHaar

end CStarAction

end TauCeti
