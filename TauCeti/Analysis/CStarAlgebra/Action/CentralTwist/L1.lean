/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Algebra
public import TauCeti.Analysis.CStarAlgebra.Action.Convolution.L1

/-!
# Realizing the cocycle-twisted `L¹` Banach ⋆-algebra in Bochner `L¹`

Let `α : CStarAction G A` be a point-norm continuous action of a topological group `G` on a
possibly nonunital complex C⋆-algebra `A`, and let `ω : CentralCocycle α` be a normalized
continuous central multiplier cocycle. By `TauCeti.CompactlySupportedL1`, when `G` is a weakly
locally compact `R₁` Borel space and `μ` is finite on compact sets and inner regular for compact
sets on sets of finite measure (`IsFiniteMeasureOnCompacts μ` and `μ.InnerRegularCompactLTTop`),
`CompactlySupportedL1.completionEquivL1 ω A μ ℂ` identifies the abstract completion
`UniformSpace.Completion (TwistedConvolutionAlgebra ω μ)` isometrically with Bochner `Lp A 1 μ`.

Here we construct the concrete cocycle-twisted operations on `Lp A 1 μ` and prove that they match
multiplication and star on `Completion (TwistedConvolutionAlgebra ω μ)` across `completionEquivL1`:

* `CentralCocycle.convolutionModulationOp` and `CentralCocycle.convolutionL1`: cocycle-twisted
  `L¹` convolution on `Lp A 1 μ`, defined for any left-invariant Borel measure finite on compact
  sets and inner regular on finite-measure sets on a weakly locally compact topological group
  (without `LocallyCompactSpace` or Haar full support) by specializing
  `CStarAction.convolutionL1With` to `(r, t) ↦ (ω.value r t : 𝓜(ℂ, A)).snd`. We also provide
  representative-independent formulas (`convolutionL1_eq_integral_of_ae_eq`, `convolutionL1_toL1`,
  `convolutionL1_toLp_ae_eq`), associativity, submultiplicativity, the trivial-cocycle reduction
  `one_convolutionL1`, and—for regular Haar measures on locally compact Hausdorff groups—pointwise
  a.e. convolution formulas for arbitrary `L¹` classes and integrable representatives
  (`coeFn_convolutionL1`, `coeFn_convolutionL1_of_ae_eq`, `convolutionL1_toL1_ae_eq`).
* `CentralCocycle.invFstOp` and `CentralCocycle.involutionL1`: cocycle-twisted `L¹` involution on
  `Lp A 1 μ` as a conjugate-linear isometric equivalence for locally compact `G` with a
  left-invariant Borel measure finite on compact sets and inner regular for compact sets on
  finite-measure sets (`IsFiniteMeasureOnCompacts μ`, `μ.InnerRegularCompactLTTop`,
  `μ.IsMulLeftInvariant`), reversing `convolutionL1`, agreeing with `star` on
  `Completion (TwistedConvolutionAlgebra ω μ)` and `C_c(G, A)`, reducing to
  `CStarAction.twistedInvolutionL1` at `ω = 1`, factoring via `invFstOp` over
  `α.twistedInvolutionL1` (`involutionL1_eq_invFstOp_twistedInvolutionL1`,
  `coeFn_involutionL1_eq_twistedInvolutionL1`), and represented almost everywhere for a regular
  Haar measure by `s ↦ c(s) • (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹)))`
  (`coeFn_involutionL1`, `coeFn_involutionL1_of_ae_eq`, `involutionL1_toL1_ae_eq`).

## References

* Judith A. Packer and Iain Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc.
  Cambridge Philos. Soc. 106 (1989), 293–311, Section 2.
* Dana P. Williams, *Crossed Products of C*-Algebras*, Mathematical Surveys and Monographs,
  vol. 134, American Mathematical Society (2007), Chapter 2.
-/

public section

noncomputable section

open Filter Function MeasureTheory UniformSpace
open scoped ENNReal CompactlySupported MultiplierAlgebra

namespace TauCeti.CStarAction

section ConvolutionL1

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} (ω : CentralCocycle α) {μ : Measure G}
  [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

namespace CentralCocycle

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- Pointwise left multiplication on `Lp A 1 μ` by the cocycle modulation slice
`s ↦ (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd`. -/
def convolutionModulationOp (μ : Measure G) [μ.InnerRegularCompactLTTop] (r : G) :
    Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  Lp.modulationOp μ ENNReal.one_ne_top (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) r

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- `CentralCocycle.convolutionModulationOp` acts almost everywhere by
`s ↦ (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (u s)`. -/
theorem coeFn_convolutionModulationOp (μ : Measure G) [μ.InnerRegularCompactLTTop] (r : G)
    (u : Lp A 1 μ) :
    ω.convolutionModulationOp μ r u =ᵐ[μ] fun s => (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (u s) :=
  Lp.coeFn_modulationOp μ ENNReal.one_ne_top (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) r u

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- `CentralCocycle.convolutionModulationOp` preserves the `L¹` norm of every element. -/
@[simp]
theorem norm_convolutionModulationOp_apply (μ : Measure G) [μ.InnerRegularCompactLTTop] (r : G)
    (u : Lp A 1 μ) :
    ‖ω.convolutionModulationOp μ r u‖ = ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [ω.coeFn_convolutionModulationOp μ r u] with s hs
  rw [hs, DoubleCentralizer.norm_unitary_snd]

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- Each operator `CentralCocycle.convolutionModulationOp μ r` has operator norm at most `1`. -/
theorem norm_convolutionModulationOp_le (μ : Measure G) [μ.InnerRegularCompactLTTop] (r : G) :
    ‖ω.convolutionModulationOp μ r‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [ω.norm_convolutionModulationOp_apply μ r u, one_mul]

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- For the trivial cocycle `1`, `CentralCocycle.convolutionModulationOp` is the identity operator
on `Lp A 1 μ`. -/
@[simp]
theorem one_convolutionModulationOp (μ : Measure G) [μ.InnerRegularCompactLTTop] (r : G) :
    (1 : CentralCocycle α).convolutionModulationOp μ r = .id ℂ (Lp A 1 μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(1 : CentralCocycle α).coeFn_convolutionModulationOp μ r u] with s hs
  simpa using hs

omit [WeaklyLocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- At `r = 1`, `CentralCocycle.convolutionModulationOp` reduces to the identity operator on
`Lp A 1 μ`. -/
@[simp]
theorem convolutionModulationOp_one (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    ω.convolutionModulationOp μ 1 = .id ℂ (Lp A 1 μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [ω.coeFn_convolutionModulationOp μ 1 u] with s hs
  simpa using hs

/-- The `Lp A 1 μ`-valued integrand of cocycle-twisted `L¹` convolution is Bochner integrable on
a weakly locally compact topological group against any left-invariant Borel measure finite on
compact sets and inner regular on finite-measure sets, without `LocallyCompactSpace` or Haar full
support. -/
theorem integrable_mul_translateLp {f : G → A} (hf : Integrable f μ) (g : Lp A 1 μ) :
    Integrable (fun r => ω.convolutionModulationOp μ r
      ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g))) μ :=
  α.integrable_mul_translateLpWith (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf g

variable (μ) in
/-- **Cocycle-twisted `L¹` convolution** on `Lp A 1 μ`, defined as the continuous bilinear map
`Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ` integrating the cocycle-twisted left translates. -/
def convolutionL1 : Lp A 1 μ →L[ℂ] Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  α.convolutionL1With μ (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _)

/-- The defining `Lp A 1 μ`-valued Bochner integral for cocycle-twisted `L¹` convolution. -/
theorem convolutionL1_apply (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g =
      ∫ r, ω.convolutionModulationOp μ r
        ((ContinuousLinearMap.mul ℂ A (f r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  α.convolutionL1With_apply (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) f g

/-- Representative-independent Bochner integral formula for cocycle-twisted `L¹` convolution:
if `f =ᵐ[μ] f₀`, `f` may be replaced by `f₀` in the outer integral. -/
theorem convolutionL1_eq_integral_of_ae_eq {f₀ : G → A} {f g : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) :
    ω.convolutionL1 μ f g =
      ∫ r, ω.convolutionModulationOp μ r
        ((ContinuousLinearMap.mul ℂ A (f₀ r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  α.convolutionL1With_eq_integral_of_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf₀

/-- Cocycle-twisted `L¹` convolution of the `L¹` class of an integrable function `f₀` with `g`. -/
theorem convolutionL1_toL1 {f₀ : G → A} (hf₀ : Integrable f₀ μ) (g : Lp A 1 μ) :
    ω.convolutionL1 μ (hf₀.toL1 f₀) g =
      ∫ r, ω.convolutionModulationOp μ r
        ((ContinuousLinearMap.mul ℂ A (f₀ r)).compLp (α.translateLp μ 1 r g)) ∂μ :=
  ω.convolutionL1_eq_integral_of_ae_eq hf₀.coeFn_toL1

/-- **Submultiplicativity of cocycle-twisted `L¹` convolution**:
`‖f ⋆_{α, ω} g‖₁ ≤ ‖f‖₁ * ‖g‖₁`. -/
theorem norm_convolutionL1_apply_le (f g : Lp A 1 μ) :
    ‖ω.convolutionL1 μ f g‖ ≤ ‖f‖ * ‖g‖ :=
  α.norm_convolutionL1With_apply_le (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) f g

/-- Cocycle-twisted `L¹` convolution has operator norm at most `1` as a bilinear map, including
zero algebras and the zero measure. -/
theorem norm_convolutionL1_le : ‖ω.convolutionL1 μ‖ ≤ 1 :=
  α.norm_convolutionL1With_le (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _)

/-- On compactly supported continuous coefficient functions, `convolutionL1` is represented almost
everywhere by the pointwise twisted convolution integral
`s ↦ ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s))) ∂μ`. -/
theorem convolutionL1_toLp_ae_eq (f g : C_c(G, A)) :
    ω.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =ᵐ[μ]
      ω.convolution μ f g :=
  α.convolutionL1With_toLp_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) f g (ω.convolution_apply μ f g)

/-- On compactly supported continuous functions, `CentralCocycle.convolutionL1` agrees with
`CentralCocycle.convolution` after passing to Bochner `L¹` classes via `toLp`. -/
@[simp]
theorem convolutionL1_toLp (f g : C_c(G, A)) :
    ω.convolutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f)
        (CompactlySupportedContinuousMap.toLp 1 μ ℂ g) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.convolution μ f g) :=
  Lp.ext ((ω.convolutionL1_toLp_ae_eq f g).trans
    (CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ
      (ω.convolution μ f g)).symm)

end CentralCocycle

namespace TwistedConvolutionAlgebra

/-- `CompactlySupportedL1.toL1 ℂ` turns the cocycle-twisted convolution product into
`CentralCocycle.convolutionL1`. -/
@[simp]
theorem toL1_mul (f g : TwistedConvolutionAlgebra ω μ) :
    CompactlySupportedL1.toL1 ℂ (f * g) =
      ω.convolutionL1 μ (CompactlySupportedL1.toL1 ℂ f) (CompactlySupportedL1.toL1 ℂ g) := by
  rw [CompactlySupportedL1.toL1_eq_toLp ℂ, CompactlySupportedL1.toL1_eq_toLp ℂ,
    CompactlySupportedL1.toL1_eq_toLp ℂ]
  simpa only [toFun_mul] using (ω.convolutionL1_toLp (μ := μ) f.toFun g.toFun).symm

/-- `completionEquivL1` intertwines multiplication in the abstract cocycle-twisted `L¹` completion
with `CentralCocycle.convolutionL1` on `Lp A 1 μ`. -/
@[simp]
theorem completionEquivL1_mul (x y : Completion (TwistedConvolutionAlgebra ω μ)) :
    CompactlySupportedL1.completionEquivL1 ω A μ ℂ (x * y) =
      ω.convolutionL1 μ (CompactlySupportedL1.completionEquivL1 ω A μ ℂ x)
        (CompactlySupportedL1.completionEquivL1 ω A μ ℂ y) := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih f g =>
    rw [← Completion.coe_mul', CompactlySupportedL1.completionEquivL1_coe,
      CompactlySupportedL1.completionEquivL1_coe, CompactlySupportedL1.completionEquivL1_coe,
      toL1_mul]

/-- `(completionEquivL1 ω A μ ℂ).symm` sends `CentralCocycle.convolutionL1` on `Lp A 1 μ` to
multiplication in `Completion (TwistedConvolutionAlgebra ω μ)`. -/
@[simp]
theorem completionEquivL1_symm_convolutionL1 (f g : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm (ω.convolutionL1 μ f g) =
      (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm f *
        (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm g := by
  apply (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, completionEquivL1_mul,
    LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

end TwistedConvolutionAlgebra

namespace CentralCocycle

/-- Cocycle-twisted `L¹` convolution is associative on `Lp A 1 μ`. -/
theorem convolutionL1_assoc (f g h : Lp A 1 μ) :
    ω.convolutionL1 μ (ω.convolutionL1 μ f g) h =
      ω.convolutionL1 μ f (ω.convolutionL1 μ g h) := by
  apply (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm.injective
  simp only [TwistedConvolutionAlgebra.completionEquivL1_symm_convolutionL1, mul_assoc]

/-- For the trivial cocycle `1`, `CentralCocycle.convolutionL1` coincides with
`CStarAction.convolutionL1`. -/
@[simp]
theorem one_convolutionL1 (f g : Lp A 1 μ) :
    (1 : CentralCocycle α).convolutionL1 μ f g = α.convolutionL1 μ f g := by
  rw [convolutionL1]
  convert α.convolutionL1With_id f g

end CentralCocycle

end ConvolutionL1

section InvolutionL1

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} (ω : CentralCocycle α) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]

namespace CentralCocycle

/-- **Cocycle-twisted `L¹` involution** on `Lp A 1 μ`, transported from the isometric `⋆`-operation
on `Completion (TwistedConvolutionAlgebra ω μ)` across `completionEquivL1`. -/
def involutionL1 : Lp A 1 μ ≃ₗᵢ⋆[ℂ] Lp A 1 μ :=
  ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm.trans (starₗᵢ ℂ)).trans
    (CompactlySupportedL1.completionEquivL1 ω A μ ℂ)

end CentralCocycle

variable {μ}

namespace TwistedConvolutionAlgebra

/-- `completionEquivL1` intertwines `star` on `Completion (TwistedConvolutionAlgebra ω μ)` with
`CentralCocycle.involutionL1` on `Lp A 1 μ`. -/
@[simp]
theorem completionEquivL1_star (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    CompactlySupportedL1.completionEquivL1 ω A μ ℂ (star x) =
      ω.involutionL1 μ (CompactlySupportedL1.completionEquivL1 ω A μ ℂ x) := by
  simp only [CentralCocycle.involutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

/-- `(completionEquivL1 ω A μ ℂ).symm` sends `CentralCocycle.involutionL1` on `Lp A 1 μ` to `star`
in `Completion (TwistedConvolutionAlgebra ω μ)`. -/
@[simp]
theorem completionEquivL1_symm_involutionL1 (f : Lp A 1 μ) :
    (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm (ω.involutionL1 μ f) =
      star ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm f) := by
  simp only [CentralCocycle.involutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply]

/-- `CompactlySupportedL1.toL1 ℂ` intertwines `star` on `TwistedConvolutionAlgebra ω μ` with
`CentralCocycle.involutionL1` on `Lp A 1 μ`. -/
@[simp]
theorem toL1_star (f : TwistedConvolutionAlgebra ω μ) :
    CompactlySupportedL1.toL1 ℂ (star f) =
      ω.involutionL1 μ (CompactlySupportedL1.toL1 ℂ f) := by
  rw [← CompactlySupportedL1.completionEquivL1_coe, Completion.coe_star,
    completionEquivL1_star, CompactlySupportedL1.completionEquivL1_coe]

end TwistedConvolutionAlgebra

namespace CentralCocycle

omit [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
variable (μ) in
/-- Left-multiplication operator on `Lp A 1 μ` for the cocycle involution twist
`s ↦ (ω⁻¹.value s s⁻¹ : 𝓜(ℂ, A)).fst`. -/
def invFstOp : Lp A 1 μ →L[ℂ] Lp A 1 μ :=
  Lp.strongOperatorMultiplication μ ENNReal.one_ne_top
    (fun s => (ω⁻¹.value s s⁻¹ : 𝓜(ℂ, A)).fst)
    (fun _ => ω⁻¹.continuous_fst_apply continuous_id continuous_inv continuous_const)
    ⟨1, fun _ => DoubleCentralizer.norm_unitary_fst_le_one _⟩

omit [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- `CentralCocycle.invFstOp` acts almost everywhere by
`s ↦ (ω⁻¹.value s s⁻¹ : 𝓜(ℂ, A)).fst (u s)`. -/
theorem coeFn_invFstOp (u : Lp A 1 μ) :
    ω.invFstOp μ u =ᵐ[μ] fun s => (ω⁻¹.value s s⁻¹ : 𝓜(ℂ, A)).fst (u s) :=
  Lp.strongOperatorMultiplication_ae μ ENNReal.one_ne_top _ _ _ u

omit [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- `CentralCocycle.invFstOp` preserves the `L¹` norm of every element. -/
@[simp]
theorem norm_invFstOp_apply (u : Lp A 1 μ) :
    ‖ω.invFstOp μ u‖ = ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [ω.coeFn_invFstOp u] with s hs
  rw [hs, DoubleCentralizer.norm_unitary_fst]

omit [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- Each operator `CentralCocycle.invFstOp μ` has operator norm at most `1`. -/
theorem norm_invFstOp_le (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    ‖ω.invFstOp μ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [ω.norm_invFstOp_apply u, one_mul]

omit [LocallyCompactSpace G] [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] in
/-- For the trivial cocycle `1`, `CentralCocycle.invFstOp` is the identity operator on `Lp A 1 μ`.
-/
@[simp]
theorem one_invFstOp (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    (1 : CentralCocycle α).invFstOp μ = .id ℂ (Lp A 1 μ) := by
  ext1 u
  refine Lp.ext ?_
  filter_upwards [(1 : CentralCocycle α).coeFn_invFstOp u] with s hs
  simpa using hs

/-- On compactly supported continuous functions, `CentralCocycle.involutionL1` agrees with
`CentralCocycle.involution` after passing to Bochner `L¹` classes via `toLp`. -/
@[simp]
theorem involutionL1_toLp (f : C_c(G, A)) :
    ω.involutionL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      CompactlySupportedContinuousMap.toLp 1 μ ℂ (ω.involution f) := by
  simpa only [CompactlySupportedL1.toL1_eq_toLp, CompactlySupportedL1.toFun_ofFun,
    TwistedConvolutionAlgebra.toFun_star] using
    (TwistedConvolutionAlgebra.toL1_star (ω := ω) (μ := μ) (CompactlySupportedL1.ofFun f)).symm

/-- Cocycle-twisted `L¹` involution is involutive on `Lp A 1 μ`. -/
@[simp]
theorem involutionL1_involutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ (ω.involutionL1 μ f) = f := by
  simp only [involutionL1, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, starₗᵢ_apply, star_star,
    LinearIsometryEquiv.apply_symm_apply]

/-- `ω.involutionL1 μ` is its own inverse as a conjugate-linear isometric equivalence. -/
@[simp]
theorem involutionL1_symm :
    (ω.involutionL1 μ).symm = ω.involutionL1 μ :=
  LinearIsometryEquiv.ext fun f =>
    (LinearIsometryEquiv.symm_apply_eq _).2 (ω.involutionL1_involutionL1 f).symm

/-- The cocycle-twisted `L¹` involution reverses cocycle-twisted `L¹` convolution. -/
theorem involutionL1_convolutionL1 (f g : Lp A 1 μ) :
    ω.involutionL1 μ (ω.convolutionL1 μ f g) =
      ω.convolutionL1 μ (ω.involutionL1 μ g) (ω.involutionL1 μ f) := by
  apply (CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm.injective
  simp only [TwistedConvolutionAlgebra.completionEquivL1_symm_involutionL1,
    TwistedConvolutionAlgebra.completionEquivL1_symm_convolutionL1]
  exact star_mul ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm f)
    ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm g)

/-- On `Lp A 1 μ`, `ω.involutionL1` factors through `ω.invFstOp μ` composed with
`α.twistedInvolutionL1 μ`, without requiring Haar full support or regularity. -/
theorem involutionL1_eq_invFstOp_twistedInvolutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f = ω.invFstOp μ (α.twistedInvolutionL1 μ f) := by
  have hc₁ : Continuous (ω.involutionL1 μ) := (ω.involutionL1 μ).continuous
  have hc₂ : Continuous fun u : Lp A 1 μ => ω.invFstOp μ (α.twistedInvolutionL1 μ u) :=
    (ω.invFstOp μ).continuous.comp (α.twistedInvolutionL1 μ).continuous
  refine congrFun ((CompactlySupportedL1.denseRange_toL1 ℂ
    (tag := ω) (E := A) (μ := μ)).equalizer hc₁ hc₂ ?_) f
  ext g : 1
  dsimp only [Function.comp_apply]
  rw [CompactlySupportedL1.toL1_eq_toLp ℂ, ω.involutionL1_toLp, α.twistedInvolutionL1_toLp]
  refine Lp.ext ?_
  filter_upwards [CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ
      (ω.involution g.toFun),
    ω.coeFn_invFstOp (CompactlySupportedContinuousMap.toLp 1 μ ℂ (α.twistedInvolution g.toFun)),
    CompactlySupportedContinuousMap.coeFn_toLp (p := 1) (μ := μ) ℂ
      (α.twistedInvolution g.toFun)] with s h₁ h₂ h₃
  rw [h₁, h₂, h₃, ω.involution_apply, α.twistedInvolution_apply, ω.coe_inv_value, map_smul]

/-- Without Haar regularity or full support, `ω.involutionL1 μ f` is represented almost everywhere
by `s ↦ (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst ((α.twistedInvolutionL1 μ f) s)`. -/
theorem coeFn_involutionL1_eq_twistedInvolutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f =ᵐ[μ]
      fun s => (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst ((α.twistedInvolutionL1 μ f) s) := by
  rw [ω.involutionL1_eq_invFstOp_twistedInvolutionL1 f]
  filter_upwards [ω.coeFn_invFstOp (α.twistedInvolutionL1 μ f)] with s hs
  simpa only [ω.coe_inv_value] using hs

/-- For the trivial cocycle `1`, `CentralCocycle.involutionL1` coincides with
`CStarAction.twistedInvolutionL1`. -/
@[simp]
theorem one_involutionL1 (f : Lp A 1 μ) :
    (1 : CentralCocycle α).involutionL1 μ f = α.twistedInvolutionL1 μ f := by
  refine Lp.ext ?_
  filter_upwards [(1 : CentralCocycle α).coeFn_involutionL1_eq_twistedInvolutionL1 f] with s hs
  simpa using hs

end CentralCocycle

end InvolutionL1

section RegularHaar

variable {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra A]
  {α : CStarAction G A} (ω : CentralCocycle α) {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]

namespace CentralCocycle

/-- For a regular Haar measure, the cocycle-twisted `L¹` involution is represented almost
everywhere by
`s ↦ ((Measure.modularCharacter s : ℝ) : ℂ) • (star (ω.value s s⁻¹)).fst (α s (star (f s⁻¹)))`. -/
theorem coeFn_involutionL1 (f : Lp A 1 μ) :
    ω.involutionL1 μ f =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f s⁻¹))) := by
  filter_upwards [ω.coeFn_involutionL1_eq_twistedInvolutionL1 f,
    α.coeFn_twistedInvolutionL1 f] with s h₁ h₂
  rw [h₁, h₂, ← Complex.coe_smul, map_smul]

/-- Representative-independent almost-everywhere formula for `ω.involutionL1 μ f` against a
regular Haar measure. -/
theorem coeFn_involutionL1_of_ae_eq {f₀ : G → A} {f : Lp A 1 μ} (hf₀ : f =ᵐ[μ] f₀) :
    ω.involutionL1 μ f =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f₀ s⁻¹))) := by
  filter_upwards [ω.coeFn_involutionL1 f,
    (Measure.quasiMeasurePreserving_inv_of_regular μ).ae hf₀] with s h₁ h₂
  rw [h₁, h₂]

/-- Almost-everywhere formula for `ω.involutionL1` applied to the `L¹` class of an integrable
function `f₀` against a regular Haar measure. -/
theorem involutionL1_toL1_ae_eq {f₀ : G → A} (hf₀ : Integrable f₀ μ) :
    ω.involutionL1 μ (hf₀.toL1 f₀) =ᵐ[μ] fun s =>
      ((Measure.modularCharacter s : ℝ) : ℂ) •
        (star (ω.value s s⁻¹ : 𝓜(ℂ, A))).fst (α s (star (f₀ s⁻¹))) :=
  ω.coeFn_involutionL1_of_ae_eq hf₀.coeFn_toL1

section PointwiseConvolution

variable [T2Space G]

/-- **Pointwise representation of `CentralCocycle.convolutionL1` on regular Haar groups.**
On a locally compact Hausdorff group with a regular Haar measure `μ` (without σ-compactness or
second countability), for `f, g : Lp A 1 μ`, `ω.convolutionL1 μ f g` agrees `μ`-almost everywhere
with the pointwise cocycle-twisted convolution integral
`s ↦ ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s))) ∂μ`. -/
theorem coeFn_convolutionL1 (f g : Lp A 1 μ) :
    ω.convolutionL1 μ f g =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f r * α r (g (r⁻¹ * s))) ∂μ :=
  α.coeFn_convolutionL1With (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) f g

/-- Representative-independent almost-everywhere formula for `ω.convolutionL1 μ f g` against a
regular Haar measure on a locally compact Hausdorff group. -/
theorem coeFn_convolutionL1_of_ae_eq {f₀ g₀ : G → A} {f g : Lp A 1 μ}
    (hf₀ : f =ᵐ[μ] f₀) (hg₀ : g =ᵐ[μ] g₀) :
    ω.convolutionL1 μ f g =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ :=
  α.coeFn_convolutionL1With_of_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf₀ hg₀

/-- Almost-everywhere formula for `ω.convolutionL1` applied to the `L¹` classes of two integrable
functions `f₀` and `g₀` against a regular Haar measure on a locally compact Hausdorff group. -/
theorem convolutionL1_toL1_ae_eq {f₀ g₀ : G → A} (hf₀ : Integrable f₀ μ)
    (hg₀ : Integrable g₀ μ) :
    ω.convolutionL1 μ (hf₀.toL1 f₀) (hg₀.toL1 g₀) =ᵐ[μ] fun s =>
      ∫ r, (ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (f₀ r * α r (g₀ (r⁻¹ * s))) ∂μ :=
  α.convolutionL1With_toL1_ae_eq (fun r t => (ω.value r t : 𝓜(ℂ, A)).snd)
    (fun _ => ω.continuous_snd_apply continuous_fst continuous_snd continuous_const)
    (fun _ _ => DoubleCentralizer.norm_unitary_snd_le_one _) hf₀ hg₀

end PointwiseConvolution

end CentralCocycle

end RegularHaar

end TauCeti.CStarAction
