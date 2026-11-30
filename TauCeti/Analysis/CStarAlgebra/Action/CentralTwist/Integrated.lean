/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Completion
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Covariant
public import TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.L1
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.L1
public import TauCeti.Analysis.CStarAlgebra.Action.Covariant.Star

/-!
# Integrated L¹ representations of twisted covariant pairs

For a point-norm continuous action `α` of a topological group `G` on a C⋆-algebra `A` and a
normalized continuous central multiplier cocycle `ω : CentralCocycle α`, the vector-valued
integrated form `P.integratedOperator μ` of a twisted covariant pair
`P : CentralCovariantPair H α ω` extends to contractive maps on
`TwistedConvolutionAlgebra ω μ` and its `L¹` completion
`UniformSpace.Completion (TwistedConvolutionAlgebra ω μ)`:

* `CentralCovariantPair.integratedOperatorCLM`: contractive continuous linear map on
  `TwistedConvolutionAlgebra ω μ` for any `[OpensMeasurableSpace G]` and
  `[IsFiniteMeasureOnCompacts μ]` (without topological-group continuity of multiplication,
  left invariance, or local compactness).
* `CentralCovariantPair.integratedNonUnitalAlgHom` and
  `CentralCovariantPair.integratedOperatorL1`: contractive nonunital algebra homomorphisms on
  `TwistedConvolutionAlgebra ω μ` and its completion when `G` is a topological group with
  `[MeasurableMul G]` and `[μ.IsMulLeftInvariant]`.
* `CentralCovariantPair.integratedOperatorBochnerL1`: contractive vector-valued `L¹` integrated form
  directly on Bochner `Lp A 1 μ` for any `[R1Space G] [BorelSpace G] [μ.InnerRegularCompactLTTop]`
  (delegated to `NonUnitalStarAlgHom.integratedOperatorBochnerL1`, without left invariance,
  finiteness on compact sets, or local compactness); under
  `[IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [BorelSpace G]` and
  `[IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop] [μ.IsMulLeftInvariant]`, it agrees
  with `P.integratedOperatorL1 μ` across `CompactlySupportedL1.completionEquivL1` and respects
  `CentralCocycle.convolutionL1`
  (`CentralCovariantPair.integratedOperatorBochnerL1_completionEquivL1`,
  `CentralCovariantPair.integratedOperatorL1_completionEquivL1_symm_apply`,
  `CentralCovariantPair.integratedOperatorBochnerL1_convolutionL1`), and under
  `[LocallyCompactSpace G]` it sends `CentralCocycle.involutionL1` to the operator adjoint
  (`CentralCovariantPair.integratedOperatorBochnerL1_involutionL1`).
* `CentralCovariantPair.integratedStarAlgHom` and
  `CentralCovariantPair.integratedStarAlgHomL1`: contractive complex nonunital `⋆`-algebra
  homomorphisms when `G` is additionally locally compact and Borel (`[LocallyCompactSpace G]`,
  `[BorelSpace G]`).
* `CentralCovariantPair.equivCovariantRepresentation_integratedOperatorBochnerL1`,
  `CentralCovariantPair.equivCovariantRepresentation_integratedOperatorCLM`,
  `CentralCovariantPair.equivCovariantRepresentation_integratedOperatorL1`, and
  `CentralCovariantPair.equivCovariantRepresentation_integratedStarAlgHomL1` (and their reverse
  `.symm` forms): comparison identities at `ω = 1` identifying the direct Bochner `L¹` maps and
  intertwining the compact-support and `L¹` integrated homomorphisms across
  `CentralCovariantPair.equivCovariantRepresentation` and `TwistedConvolutionAlgebra.untwistLIE` /
  `untwistRingEquiv` / `untwistRingEquivL1` / `untwistStarAlgEquiv` / `untwistStarAlgEquivL1`
  (the `L¹` untwisting equivalences live in
  `TauCeti.Analysis.CStarAlgebra.Action.CentralTwist.Completion`).

## References

* J. Packer and I. Raeburn, *Twisted crossed products of C*-algebras*, Math. Proc. Cambridge
  Philos. Soc. 106 (1989), 293–311, Section 2.
* D. P. Williams, *Crossed Products of C*-Algebras*, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory UniformSpace
open scoped CompactlySupported CStarAlgebra InnerProductSpace MultiplierAlgebra

namespace TauCeti.CStarAction

namespace CentralCovariantPair

variable {G A H : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} {ω : CentralCocycle α} (P : CentralCovariantPair H α ω)

section Normed

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G)
  [IsFiniteMeasureOnCompacts μ]

/-- The integrated form bundled as a contractive continuous linear map on
`TwistedConvolutionAlgebra ω μ`. -/
def integratedOperatorCLM : TwistedConvolutionAlgebra ω μ →L[ℂ] (H →L[ℂ] H) :=
  P.pi.integratedOperatorCLM ω P.strong_continuous μ P.norm_unitaryMap_le_one

@[simp] theorem integratedOperatorCLM_apply (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedOperatorCLM μ f = P.integratedOperator μ f.toFun := by
  rw [integratedOperatorCLM, NonUnitalStarAlgHom.integratedOperatorCLM_apply,
    P.integratedOperator_eq_pi]

/-- The operator norm of `P.integratedOperatorCLM μ` is at most `1`. -/
theorem norm_integratedOperatorCLM_le : ‖P.integratedOperatorCLM μ‖ ≤ 1 :=
  P.pi.norm_integratedOperatorCLM_le ω P.strong_continuous μ P.norm_unitaryMap_le_one zero_le_one

section Multiplication

variable [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The integrated form as a nonunital algebra homomorphism on `TwistedConvolutionAlgebra ω μ`. -/
def integratedNonUnitalAlgHom : TwistedConvolutionAlgebra ω μ →ₙₐ[ℂ] (H →L[ℂ] H) :=
  (P.integratedOperatorCLM μ).toNonUnitalAlgHomOfMul fun f g => by simp

@[simp] theorem integratedNonUnitalAlgHom_apply (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedNonUnitalAlgHom μ f = P.integratedOperator μ f.toFun := by
  rw [integratedNonUnitalAlgHom, ContinuousLinearMap.toNonUnitalAlgHomOfMul_apply,
    integratedOperatorCLM_apply]

@[fun_prop] theorem continuous_integratedNonUnitalAlgHom :
    Continuous (P.integratedNonUnitalAlgHom μ) :=
  (P.integratedOperatorCLM μ).continuous_toNonUnitalAlgHomOfMul _

/-- Extension by continuity of the integrated form to
`Completion (TwistedConvolutionAlgebra ω μ)`. -/
def integratedOperatorL1 :
    Completion (TwistedConvolutionAlgebra ω μ) →ₙₐ[ℂ] (H →L[ℂ] H) :=
  (P.integratedNonUnitalAlgHom μ).fromCompletion (P.continuous_integratedNonUnitalAlgHom μ)

@[simp] theorem integratedOperatorL1_coe (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedOperatorL1 μ f = P.integratedOperator μ f.toFun := by
  rw [integratedOperatorL1, NonUnitalAlgHom.fromCompletion_apply_coe,
    integratedNonUnitalAlgHom_apply]

@[fun_prop] theorem continuous_integratedOperatorL1 : Continuous (P.integratedOperatorL1 μ) :=
  NonUnitalAlgHom.continuous_fromCompletion _ _

/-- The `L¹` integrated form is a contraction: `‖P.integratedOperatorL1 μ x‖ ≤ ‖x‖`. -/
theorem norm_integratedOperatorL1_le (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    ‖P.integratedOperatorL1 μ x‖ ≤ ‖x‖ := by
  rw [integratedOperatorL1]
  simpa only [one_mul] using
    (P.integratedNonUnitalAlgHom μ).norm_fromCompletion_le
      (P.continuous_integratedNonUnitalAlgHom μ) (C := 1)
      (fun f => by
        simpa only [integratedNonUnitalAlgHom, ContinuousLinearMap.toNonUnitalAlgHomOfMul_apply]
          using (P.integratedOperatorCLM μ).le_of_opNorm_le (P.norm_integratedOperatorCLM_le μ) f)
      x

end Multiplication

end Normed

section BochnerL1

variable [R1Space G] [MeasurableSpace G] [BorelSpace G]

/-- For a Bochner-integrable coefficient function `f : G → A` against an inner-regular Borel
measure on an `R₁` space, `g ↦ P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v)` is Bochner
integrable. -/
theorem integrable_integrand_of_integrable {μ : Measure G} [μ.InnerRegularCompactLTTop]
    {f : G → A} (hf : Integrable f μ) (v : H) :
    Integrable (fun g => P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v)) μ :=
  P.pi.integrable_integrand_of_integrable P.strong_continuous P.exists_norm_unitaryMap_le hf v

/-- **Vector-valued `L¹` integrated form** of a twisted covariant pair directly on Bochner
`Lp A 1 μ`, sending `f` to `v ↦ ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ`, without
requiring left invariance, finiteness on compact sets, or local compactness. -/
def integratedOperatorBochnerL1 (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    Lp A 1 μ →L[ℂ] (H →L[ℂ] H) :=
  P.pi.integratedOperatorBochnerL1 (fun g => (P.unitaryMap g : H →L[ℂ] H)) P.strong_continuous
    P.exists_norm_unitaryMap_le μ

/-- Defining Hilbert-space vector integral for `CentralCovariantPair.integratedOperatorBochnerL1`.
-/
theorem integratedOperatorBochnerL1_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) (v : H) :
    P.integratedOperatorBochnerL1 μ f v =
      ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ :=
  P.pi.integratedOperatorBochnerL1_apply P.strong_continuous P.exists_norm_unitaryMap_le μ f v

@[simp]
theorem integratedOperatorBochnerL1_toL1_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    {f : G → A} (hf : Integrable f μ) (v : H) :
    P.integratedOperatorBochnerL1 μ (hf.toL1 f) v =
      ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ :=
  P.pi.integratedOperatorBochnerL1_toL1_apply P.strong_continuous P.exists_norm_unitaryMap_le hf v

/-- The `L¹` integrated form is a contraction on each element:
`‖P.integratedOperatorBochnerL1 μ f‖ ≤ ‖f‖`. -/
theorem norm_integratedOperatorBochnerL1_apply_le {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) : ‖P.integratedOperatorBochnerL1 μ f‖ ≤ ‖f‖ := by
  simpa only [integratedOperatorBochnerL1, one_mul] using
    P.pi.norm_integratedOperatorBochnerL1_apply_le P.strong_continuous P.exists_norm_unitaryMap_le
      P.norm_unitaryMap_le_one f

/-- The operator norm of `P.integratedOperatorBochnerL1 μ` is at most `1`, including zero algebras
and zero Hilbert spaces. -/
theorem norm_integratedOperatorBochnerL1_le (μ : Measure G) [μ.InnerRegularCompactLTTop] :
    ‖P.integratedOperatorBochnerL1 μ‖ ≤ 1 :=
  P.pi.norm_integratedOperatorBochnerL1_le P.strong_continuous P.exists_norm_unitaryMap_le μ
    zero_le_one P.norm_unitaryMap_le_one

/-- **Integrated operator of an integrable coefficient function**: for every Bochner-integrable
`f : G → A`, the vector integrals
`ξ ↦ ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) ξ) ∂μ` assemble to a bounded operator on `H`
of norm at most `∫ g, ‖f g‖ ∂μ`. -/
theorem exists_integratedOperator (μ : Measure G) [μ.InnerRegularCompactLTTop]
    (f : G → A) (hf : Integrable f μ) :
    ∃ T : H →L[ℂ] H,
      (∀ ξ, T ξ = ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) ξ) ∂μ) ∧
        ‖T‖ ≤ ∫ g, ‖f g‖ ∂μ := by
  simpa only [one_mul] using
    P.pi.exists_integratedOperator P.strong_continuous P.norm_unitaryMap_le_one μ f hf

/-- Matrix coefficients of `P.integratedOperatorBochnerL1 μ f` are integrals of pointwise matrix
coefficients. -/
theorem inner_integratedOperatorBochnerL1_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) (w v : H) :
    ⟪w, P.integratedOperatorBochnerL1 μ f v⟫_ℂ =
      ∫ g, ⟪w, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v)⟫_ℂ ∂μ :=
  P.pi.inner_integratedOperatorBochnerL1_apply P.strong_continuous P.exists_norm_unitaryMap_le
    μ f w v

/-- A represented coefficient on the right moves inside the `L¹` vector integral with the action
twist. -/
theorem integratedOperatorBochnerL1_pi_apply {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (f : Lp A 1 μ) (a : A) (v : H) :
    P.integratedOperatorBochnerL1 μ f (P.pi a v) =
      ∫ g, P.pi (f g * α g a) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ :=
  P.pi.integratedOperatorBochnerL1_apply_apply P.strong_continuous P.exists_norm_unitaryMap_le μ
    (fun g => P.unitaryMap_apply_pi_apply g a v) f

/-- `P.integratedOperatorBochnerL1 μ` intertwines pointwise left coefficient multiplication on
`Lp A 1 μ` with `P.pi`. -/
@[simp]
theorem integratedOperatorBochnerL1_compLp_mul {μ : Measure G} [μ.InnerRegularCompactLTTop]
    (a : A) (f : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ ((ContinuousLinearMap.mul ℂ A a).compLp f) =
      P.pi a * P.integratedOperatorBochnerL1 μ f :=
  P.pi.integratedOperatorBochnerL1_compLp_mul P.strong_continuous P.exists_norm_unitaryMap_le μ a f

/-- `P.integratedOperatorBochnerL1 μ` intertwines the cocycle-modulated twisted left translation
`ω.convolutionModulationOp μ r ∘ α.translateLp μ 1 r` on `Lp A 1 μ` with the projective unitary
`P.unitaryMap r`. -/
@[simp]
theorem integratedOperatorBochnerL1_convolutionModulationOp_translateLp
    [IsTopologicalGroup G] [MeasurableMul G] {μ : Measure G} [μ.InnerRegularCompactLTTop]
    [μ.IsMulLeftInvariant] (r : G) (f : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ (ω.convolutionModulationOp μ r (α.translateLp μ 1 r f)) =
      (P.unitaryMap r : H →L[ℂ] H) * P.integratedOperatorBochnerL1 μ f := by
  ext v
  calc
    P.integratedOperatorBochnerL1 μ (ω.convolutionModulationOp μ r (α.translateLp μ 1 r f)) v
        = ∫ s, P.pi ((ω.value r (r⁻¹ * s) : 𝓜(ℂ, A)).snd (α r (f (r⁻¹ * s))))
            ((P.unitaryMap s : H →L[ℂ] H) v) ∂μ := by
      rw [integratedOperatorBochnerL1_apply]
      refine integral_congr_ae ?_
      filter_upwards [ω.coeFn_convolutionModulationOp μ r (α.translateLp μ 1 r f),
        α.coeFn_translateLp r f] with s hs₁ hs₂
      rw [hs₁, hs₂]
    _ = ∫ t, (P.unitaryMap r : H →L[ℂ] H) (P.pi (f t) ((P.unitaryMap t : H →L[ℂ] H) v)) ∂μ := by
      rw [← integral_mul_left_eq_self _ r]
      refine integral_congr_ae (.of_forall fun t => ?_)
      have hproj : P.pi.multiplierExtension P.nondegenerate (ω.value r t : 𝓜(ℂ, A))
            ((P.unitaryMap (r * t) : H →L[ℂ] H) v) =
          (P.unitaryMap r : H →L[ℂ] H) ((P.unitaryMap t : H →L[ℂ] H) v) := by
        simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (P.projective r t).symm v
      dsimp only
      rw [inv_mul_cancel_left, ← P.pi.mul_multiplierExtension_eq_snd P.nondegenerate,
        mul_apply_eq_comp, hproj, ← P.unitaryMap_apply_pi_apply]
    _ = ((P.unitaryMap r : H →L[ℂ] H) * P.integratedOperatorBochnerL1 μ f) v := by
      rw [mul_apply_eq_comp, integratedOperatorBochnerL1_apply,
        (P.unitaryMap r : H →L[ℂ] H).integral_comp_comm
          (P.integrable_integrand_of_integrable (L1.integrable_coeFn f) v)]

/-- On compactly supported continuous coefficient functions, `P.integratedOperatorBochnerL1 μ`
agrees with `P.integratedOperator μ`. -/
@[simp]
theorem integratedOperatorBochnerL1_toLp {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] (f : C_c(G, A)) :
    P.integratedOperatorBochnerL1 μ (CompactlySupportedContinuousMap.toLp 1 μ ℂ f) =
      P.integratedOperator μ f := by
  rw [integratedOperatorBochnerL1, P.integratedOperator_eq_pi]
  exact P.pi.integratedOperatorBochnerL1_toLp P.strong_continuous P.exists_norm_unitaryMap_le μ f

@[simp]
theorem integratedOperatorBochnerL1_twistedConvolutionAlgebra_toL1 {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedOperatorBochnerL1 μ (CompactlySupportedL1.toL1 ℂ f) =
      P.integratedOperator μ f.toFun := by
  rw [integratedOperatorBochnerL1, P.integratedOperator_eq_pi]
  exact P.pi.integratedOperatorBochnerL1_compactlySupportedL1_toL1 ω P.strong_continuous
    P.exists_norm_unitaryMap_le μ f

end BochnerL1

section CompletionComparison

variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
  [μ.IsMulLeftInvariant]

/-- **Agreement of the concrete and abstract twisted `L¹` integrated forms**:
`P.integratedOperatorBochnerL1 μ` composed with `CompactlySupportedL1.completionEquivL1` equals
`P.integratedOperatorL1 μ`. -/
@[simp]
theorem integratedOperatorBochnerL1_completionEquivL1
    (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    P.integratedOperatorBochnerL1 μ (CompactlySupportedL1.completionEquivL1 ω A μ ℂ x) =
      P.integratedOperatorL1 μ x :=
  P.pi.integratedOperatorBochnerL1_completionEquivL1_eq ω P.strong_continuous
    P.exists_norm_unitaryMap_le (P.continuous_integratedOperatorL1 μ)
    (fun f => by rw [P.integratedOperatorL1_coe, P.integratedOperator_eq_pi]) x

@[simp]
theorem integratedOperatorL1_completionEquivL1_symm (f : Lp A 1 μ) :
    P.integratedOperatorL1 μ ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm f) =
      P.integratedOperatorBochnerL1 μ f :=
  P.pi.eq_integratedOperatorBochnerL1_of_completionEquivL1_symm ω P.strong_continuous
    P.exists_norm_unitaryMap_le (P.continuous_integratedOperatorL1 μ)
    (fun f => by rw [P.integratedOperatorL1_coe, P.integratedOperator_eq_pi]) f

/-- Evaluating `P.integratedOperatorL1 μ` on the completion class corresponding to a Bochner `L¹`
function `f : Lp A 1 μ` computes the Hilbert-space vector integral
`v ↦ ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ`. -/
theorem integratedOperatorL1_completionEquivL1_symm_apply (f : Lp A 1 μ) (v : H) :
    P.integratedOperatorL1 μ ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm f) v =
      ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ := by
  rw [P.integratedOperatorL1_completionEquivL1_symm, P.integratedOperatorBochnerL1_apply]

/-- Evaluating `P.integratedOperatorL1 μ` on the completion class of the `L¹` representative of
an integrable function `f : G → A` computes the vector integral
`v ↦ ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ`. -/
theorem integratedOperatorL1_completionEquivL1_symm_toL1_apply {f : G → A}
    (hf : Integrable f μ) (v : H) :
    P.integratedOperatorL1 μ ((CompactlySupportedL1.completionEquivL1 ω A μ ℂ).symm
        (hf.toL1 f)) v =
      ∫ g, P.pi (f g) ((P.unitaryMap g : H →L[ℂ] H) v) ∂μ := by
  rw [P.integratedOperatorL1_completionEquivL1_symm, P.integratedOperatorBochnerL1_toL1_apply hf]

/-- `P.integratedOperatorBochnerL1 μ` is multiplicative with respect to cocycle-twisted `L¹`
convolution `CentralCocycle.convolutionL1`. -/
@[simp]
theorem integratedOperatorBochnerL1_convolutionL1 (f g : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ (ω.convolutionL1 μ f g) =
      P.integratedOperatorBochnerL1 μ f * P.integratedOperatorBochnerL1 μ g := by
  rw [← P.integratedOperatorL1_completionEquivL1_symm,
    TwistedConvolutionAlgebra.completionEquivL1_symm_convolutionL1, map_mul]
  simp only [P.integratedOperatorL1_completionEquivL1_symm]

end CompletionComparison

section Star

variable [MeasurableSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The integrated form as a nonunital complex ⋆-algebra homomorphism on
`TwistedConvolutionAlgebra ω μ`. -/
def integratedStarAlgHom : TwistedConvolutionAlgebra ω μ →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (P.integratedOperatorCLM μ).toNonUnitalStarAlgHomOfMulStar (fun f g => by simp)
    (fun f => by simp)

/-- Forgetting the `⋆`-structure from `P.integratedStarAlgHom μ` recovers
`P.integratedNonUnitalAlgHom μ`. -/
@[simp]
theorem toNonUnitalAlgHom_integratedStarAlgHom :
    (P.integratedStarAlgHom μ).toNonUnitalAlgHom = P.integratedNonUnitalAlgHom μ := by
  ext1 f
  simp only [NonUnitalStarAlgHom.coe_toNonUnitalAlgHom, integratedStarAlgHom,
    ContinuousLinearMap.toNonUnitalStarAlgHomOfMulStar_apply, integratedOperatorCLM_apply,
    integratedNonUnitalAlgHom_apply]

@[simp] theorem integratedStarAlgHom_apply (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedStarAlgHom μ f = P.integratedOperator μ f.toFun := by
  rw [integratedStarAlgHom, ContinuousLinearMap.toNonUnitalStarAlgHomOfMulStar_apply,
    integratedOperatorCLM_apply]

/-- The integrated `⋆`-homomorphism is contractive with respect to the `L¹` norm. -/
theorem norm_integratedStarAlgHom_le_norm (f : TwistedConvolutionAlgebra ω μ) :
    ‖P.integratedStarAlgHom μ f‖ ≤ ‖f‖ := by
  rw [integratedStarAlgHom, ContinuousLinearMap.toNonUnitalStarAlgHomOfMulStar_apply]
  exact ((P.integratedOperatorCLM μ).le_of_opNorm_le (P.norm_integratedOperatorCLM_le μ) f).trans_eq
    (one_mul _)

@[fun_prop] theorem continuous_integratedStarAlgHom : Continuous (P.integratedStarAlgHom μ) :=
  (P.integratedOperatorCLM μ).continuous_toNonUnitalStarAlgHomOfMulStar _ _

/-- Extension by continuity of the integrated ⋆-representation to
`Completion (TwistedConvolutionAlgebra ω μ)`. -/
def integratedStarAlgHomL1 :
    Completion (TwistedConvolutionAlgebra ω μ) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  (P.integratedStarAlgHom μ).fromCompletion (P.continuous_integratedStarAlgHom μ)

@[simp] theorem toNonUnitalAlgHom_integratedStarAlgHomL1 :
    (P.integratedStarAlgHomL1 μ).toNonUnitalAlgHom = P.integratedOperatorL1 μ := by
  rw [integratedStarAlgHomL1, NonUnitalStarAlgHom.toNonUnitalAlgHom_fromCompletion]
  exact NonUnitalAlgHom.fromCompletion_unique _ _ (P.integratedOperatorL1 μ)
    (P.continuous_integratedOperatorL1 μ) fun f => by simp

@[simp] theorem integratedStarAlgHomL1_apply (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    P.integratedStarAlgHomL1 μ x = P.integratedOperatorL1 μ x :=
  DFunLike.congr_fun (P.toNonUnitalAlgHom_integratedStarAlgHomL1 μ) x

theorem integratedStarAlgHomL1_coe (f : TwistedConvolutionAlgebra ω μ) :
    P.integratedStarAlgHomL1 μ f = P.integratedOperator μ f.toFun := by
  rw [integratedStarAlgHomL1_apply, integratedOperatorL1_coe]

/-- The L¹ integrated form preserves the `⋆`-involution on the twisted L¹ completion. -/
@[simp] theorem integratedOperatorL1_star (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    P.integratedOperatorL1 μ (star x) = star (P.integratedOperatorL1 μ x) := by
  simpa only [integratedStarAlgHomL1_apply] using map_star (P.integratedStarAlgHomL1 μ) x

/-- For a left-invariant measure finite on compact sets and inner regular on sets of finite measure
on a locally compact topological group, `P.integratedOperatorBochnerL1 μ` sends
`CentralCocycle.involutionL1` to the operator adjoint. -/
@[simp]
theorem integratedOperatorBochnerL1_involutionL1 [μ.InnerRegularCompactLTTop] (f : Lp A 1 μ) :
    P.integratedOperatorBochnerL1 μ (ω.involutionL1 μ f) =
      star (P.integratedOperatorBochnerL1 μ f) := by
  rw [← P.integratedOperatorL1_completionEquivL1_symm μ (ω.involutionL1 μ f),
    TwistedConvolutionAlgebra.completionEquivL1_symm_involutionL1, P.integratedOperatorL1_star]
  simp only [P.integratedOperatorL1_completionEquivL1_symm]

@[fun_prop] theorem continuous_integratedStarAlgHomL1 : Continuous (P.integratedStarAlgHomL1 μ) :=
  NonUnitalStarAlgHom.continuous_fromCompletion _ _

/-- The `L¹` integrated `⋆`-homomorphism is a contraction on the twisted `L¹` completion. -/
theorem norm_integratedStarAlgHomL1_le (x : Completion (TwistedConvolutionAlgebra ω μ)) :
    ‖P.integratedStarAlgHomL1 μ x‖ ≤ ‖x‖ := by
  simpa only [integratedStarAlgHomL1_apply] using P.norm_integratedOperatorL1_le μ x

end Star

end CentralCovariantPair

section Untwisted

namespace CentralCovariantPair

section BochnerL1

variable {G A H : Type*} [Group G] [TopologicalSpace G] [R1Space G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.InnerRegularCompactLTTop]

/-- Forward comparison for `integratedOperatorBochnerL1` at `ω = 1`: under
`equivCovariantRepresentation`, the untwisted and twisted Bochner `L¹` integrated forms agree as
continuous linear maps on `Lp A 1 μ`, without requiring topological-group continuity, local
compactness, finiteness on compacts, or left invariance. -/
theorem equivCovariantRepresentation_integratedOperatorBochnerL1
    (P : CentralCovariantPair H α 1) :
    (equivCovariantRepresentation P).val.integratedOperatorBochnerL1 μ =
      P.integratedOperatorBochnerL1 μ := by
  ext f v
  simp only [CovariantRepresentation.integratedOperatorBochnerL1_apply,
    integratedOperatorBochnerL1_apply, coe_equivCovariantRepresentation_apply,
    toCovariantRepresentation_coefficient, toCovariantRepresentation_group_apply]

/-- Reverse comparison for `integratedOperatorBochnerL1` at `ω = 1`: under
`equivCovariantRepresentation.symm`, the twisted and untwisted Bochner `L¹` integrated forms agree
as continuous linear maps on `Lp A 1 μ`. -/
theorem equivCovariantRepresentation_symm_integratedOperatorBochnerL1
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate}) :
    (equivCovariantRepresentation.symm Q).integratedOperatorBochnerL1 μ =
      Q.val.integratedOperatorBochnerL1 μ := by
  ext f v
  have h := DFunLike.congr_fun (DFunLike.congr_fun
    (equivCovariantRepresentation_integratedOperatorBochnerL1 μ
      (equivCovariantRepresentation.symm Q)).symm f) v
  simpa only [CovariantRepresentation.integratedOperatorBochnerL1_apply,
    Equiv.apply_symm_apply] using h

end BochnerL1

variable {G A H : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {α : CStarAction G A} [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]

/-- Forward comparison for `integratedOperatorCLM` at `ω = 1`: applying the untwisted
`CovariantRepresentation.integratedOperatorCLM` of `equivCovariantRepresentation P` after
`TwistedConvolutionAlgebra.untwistLIE` agrees pointwise with `P.integratedOperatorCLM μ`. -/
theorem equivCovariantRepresentation_integratedOperatorCLM
    (P : CentralCovariantPair H α 1)
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    (equivCovariantRepresentation P).val.integratedOperatorCLM μ
        (TwistedConvolutionAlgebra.untwistLIE α μ f) =
      P.integratedOperatorCLM μ f := by
  simp

/-- Reverse comparison for `integratedOperatorCLM` at `ω = 1`: applying
`(equivCovariantRepresentation.symm Q).integratedOperatorCLM μ` after
`(TwistedConvolutionAlgebra.untwistLIE α μ).symm` agrees pointwise with
`Q.val.integratedOperatorCLM μ`. -/
theorem equivCovariantRepresentation_symm_integratedOperatorCLM
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate})
    (f : ConvolutionAlgebra α μ) :
    (equivCovariantRepresentation.symm Q).integratedOperatorCLM μ
        ((TwistedConvolutionAlgebra.untwistLIE α μ).symm f) =
      Q.val.integratedOperatorCLM μ f := by
  simp

section Multiplication

variable [IsTopologicalGroup G] [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- Forward comparison for `integratedNonUnitalAlgHom` at `ω = 1`: evaluating
`(equivCovariantRepresentation P).val.integratedNonUnitalAlgHom μ` after
`TwistedConvolutionAlgebra.untwistRingEquiv` agrees pointwise with
`P.integratedNonUnitalAlgHom μ`. -/
theorem equivCovariantRepresentation_integratedNonUnitalAlgHom
    (P : CentralCovariantPair H α 1)
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    (equivCovariantRepresentation P).val.integratedNonUnitalAlgHom μ
        (TwistedConvolutionAlgebra.untwistRingEquiv α μ f) =
      P.integratedNonUnitalAlgHom μ f := by
  simp

/-- Reverse comparison for `integratedNonUnitalAlgHom` at `ω = 1`: evaluating
`(equivCovariantRepresentation.symm Q).integratedNonUnitalAlgHom μ` after
`(TwistedConvolutionAlgebra.untwistRingEquiv α μ).symm` agrees pointwise with
`Q.val.integratedNonUnitalAlgHom μ`. -/
theorem equivCovariantRepresentation_symm_integratedNonUnitalAlgHom
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate})
    (f : ConvolutionAlgebra α μ) :
    (equivCovariantRepresentation.symm Q).integratedNonUnitalAlgHom μ
        ((TwistedConvolutionAlgebra.untwistRingEquiv α μ).symm f) =
      Q.val.integratedNonUnitalAlgHom μ f := by
  simp

/-- Forward comparison on `L¹` completions at `ω = 1`: evaluating
`(equivCovariantRepresentation P).val.integratedOperatorL1 μ` after
`TwistedConvolutionAlgebra.untwistRingEquivL1` agrees pointwise with `P.integratedOperatorL1 μ`. -/
theorem equivCovariantRepresentation_integratedOperatorL1
    (P : CentralCovariantPair H α 1)
    (x : Completion (TwistedConvolutionAlgebra (1 : CentralCocycle α) μ)) :
    (equivCovariantRepresentation P).val.integratedOperatorL1 μ
        (TwistedConvolutionAlgebra.untwistRingEquivL1 α μ x) =
      P.integratedOperatorL1 μ x := by
  induction x using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((CovariantRepresentation.continuous_integratedOperatorL1 _ μ).comp
        (TwistedConvolutionAlgebra.continuous_untwistRingEquivL1 α μ))
      (P.continuous_integratedOperatorL1 μ)
  | ih f =>
    simp only [TwistedConvolutionAlgebra.untwistRingEquivL1_coe,
      CovariantRepresentation.integratedOperatorL1_coe,
      TwistedConvolutionAlgebra.toFun_untwistRingEquiv,
      integratedOperatorL1_coe, coe_equivCovariantRepresentation_apply,
      toCovariantRepresentation_integratedOperator]

/-- Reverse comparison on `L¹` completions at `ω = 1`: evaluating
`(equivCovariantRepresentation.symm Q).integratedOperatorL1 μ` after
`(TwistedConvolutionAlgebra.untwistRingEquivL1 α μ).symm` agrees pointwise with
`Q.val.integratedOperatorL1 μ`. -/
theorem equivCovariantRepresentation_symm_integratedOperatorL1
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate})
    (y : Completion (ConvolutionAlgebra α μ)) :
    (equivCovariantRepresentation.symm Q).integratedOperatorL1 μ
        ((TwistedConvolutionAlgebra.untwistRingEquivL1 α μ).symm y) =
      Q.val.integratedOperatorL1 μ y := by
  have h := equivCovariantRepresentation_integratedOperatorL1 μ
    (equivCovariantRepresentation.symm Q)
    ((TwistedConvolutionAlgebra.untwistRingEquivL1 α μ).symm y)
  simpa only [Equiv.apply_symm_apply, RingEquiv.apply_symm_apply] using h.symm

end Multiplication

section Star

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [BorelSpace G] [μ.IsMulLeftInvariant]

/-- Forward bundled `⋆`-homomorphism comparison at `ω = 1`: precomposing
`(equivCovariantRepresentation P).val.integratedStarAlgHom μ` with
`TwistedConvolutionAlgebra.untwistStarAlgEquiv` equals `P.integratedStarAlgHom μ`. -/
theorem equivCovariantRepresentation_integratedStarAlgHom_comp
    (P : CentralCovariantPair H α 1) :
    ((equivCovariantRepresentation P).val.integratedStarAlgHom μ).comp
        (TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ).toNonUnitalStarAlgHom =
      P.integratedStarAlgHom μ := by
  ext1 f
  simp

/-- Reverse bundled `⋆`-homomorphism comparison at `ω = 1`: precomposing
`(equivCovariantRepresentation.symm Q).integratedStarAlgHom μ` with
`(TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ).symm` equals
`Q.val.integratedStarAlgHom μ`. -/
theorem equivCovariantRepresentation_symm_integratedStarAlgHom_comp
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate}) :
    ((equivCovariantRepresentation.symm Q).integratedStarAlgHom μ).comp
        (TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ).symm.toNonUnitalStarAlgHom =
      Q.val.integratedStarAlgHom μ := by
  ext1 f
  simp

/-- Forward pointwise comparison for `integratedStarAlgHom` at `ω = 1` across
`equivCovariantRepresentation` and `TwistedConvolutionAlgebra.untwistStarAlgEquiv`. -/
theorem equivCovariantRepresentation_integratedStarAlgHom
    (P : CentralCovariantPair H α 1)
    (f : TwistedConvolutionAlgebra (1 : CentralCocycle α) μ) :
    (equivCovariantRepresentation P).val.integratedStarAlgHom μ
        (TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ f) =
      P.integratedStarAlgHom μ f :=
  DFunLike.congr_fun (equivCovariantRepresentation_integratedStarAlgHom_comp μ P) f

/-- Reverse pointwise comparison for `integratedStarAlgHom` at `ω = 1` across
`equivCovariantRepresentation.symm` and
`(TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ).symm`. -/
theorem equivCovariantRepresentation_symm_integratedStarAlgHom
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate})
    (f : ConvolutionAlgebra α μ) :
    (equivCovariantRepresentation.symm Q).integratedStarAlgHom μ
        ((TwistedConvolutionAlgebra.untwistStarAlgEquiv α μ).symm f) =
      Q.val.integratedStarAlgHom μ f :=
  DFunLike.congr_fun (equivCovariantRepresentation_symm_integratedStarAlgHom_comp μ Q) f

/-- Forward bundled `L¹` `⋆`-homomorphism comparison at `ω = 1`: precomposing
`(equivCovariantRepresentation P).val.integratedStarAlgHomL1 μ` with
`TwistedConvolutionAlgebra.untwistStarAlgEquivL1` equals `P.integratedStarAlgHomL1 μ`. -/
theorem equivCovariantRepresentation_integratedStarAlgHomL1_comp
    (P : CentralCovariantPair H α 1) :
    ((equivCovariantRepresentation P).val.integratedStarAlgHomL1 μ).comp
        (TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ).toNonUnitalStarAlgHom =
      P.integratedStarAlgHomL1 μ := by
  ext1 x
  simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    CovariantRepresentation.integratedStarAlgHomL1_apply, integratedStarAlgHomL1_apply,
    TwistedConvolutionAlgebra.untwistStarAlgEquivL1_apply]
  exact equivCovariantRepresentation_integratedOperatorL1 μ P x

/-- Reverse bundled `L¹` `⋆`-homomorphism comparison at `ω = 1`: precomposing
`(equivCovariantRepresentation.symm Q).integratedStarAlgHomL1 μ` with
`(TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ).symm` equals
`Q.val.integratedStarAlgHomL1 μ`. -/
theorem equivCovariantRepresentation_symm_integratedStarAlgHomL1_comp
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate}) :
    ((equivCovariantRepresentation.symm Q).integratedStarAlgHomL1 μ).comp
        (TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ).symm.toNonUnitalStarAlgHom =
      Q.val.integratedStarAlgHomL1 μ := by
  ext1 y
  simp only [NonUnitalStarAlgHom.comp_apply, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    integratedStarAlgHomL1_apply, CovariantRepresentation.integratedStarAlgHomL1_apply,
    TwistedConvolutionAlgebra.untwistStarAlgEquivL1_symm_apply]
  exact equivCovariantRepresentation_symm_integratedOperatorL1 μ Q y

/-- Forward pointwise comparison for `integratedStarAlgHomL1` at `ω = 1` across
`equivCovariantRepresentation` and `TwistedConvolutionAlgebra.untwistStarAlgEquivL1`. -/
theorem equivCovariantRepresentation_integratedStarAlgHomL1
    (P : CentralCovariantPair H α 1)
    (x : Completion (TwistedConvolutionAlgebra (1 : CentralCocycle α) μ)) :
    (equivCovariantRepresentation P).val.integratedStarAlgHomL1 μ
        (TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ x) =
      P.integratedStarAlgHomL1 μ x :=
  DFunLike.congr_fun (equivCovariantRepresentation_integratedStarAlgHomL1_comp μ P) x

/-- Reverse pointwise comparison for `integratedStarAlgHomL1` at `ω = 1` across
`equivCovariantRepresentation.symm` and
`(TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ).symm`. -/
theorem equivCovariantRepresentation_symm_integratedStarAlgHomL1
    (Q : {Q : CovariantRepresentation α H // Q.coefficient.IsNondegenerate})
    (y : Completion (ConvolutionAlgebra α μ)) :
    (equivCovariantRepresentation.symm Q).integratedStarAlgHomL1 μ
        ((TwistedConvolutionAlgebra.untwistStarAlgEquivL1 α μ).symm y) =
      Q.val.integratedStarAlgHomL1 μ y :=
  DFunLike.congr_fun (equivCovariantRepresentation_symm_integratedStarAlgHomL1_comp μ Q) y

end Star

end CentralCovariantPair

end Untwisted

end TauCeti.CStarAction
