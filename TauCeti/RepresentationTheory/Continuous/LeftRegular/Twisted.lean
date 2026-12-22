/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Borel
public import TauCeti.MeasureTheory.Function.Lp.Linfty.Circle
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.GroupExtension.FactorSet
public import TauCeti.RepresentationTheory.Continuous.LeftRegular.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Twisted left translation for Borel circle multipliers

For a normalized circle-valued factor set `ω` with trivial coefficient action,
`TauCeti.FactorSet.twistedLeftRegular` acts on `L²(G, μ)` by
`λ(s) f (x) = ω(s, s⁻¹x) f(s⁻¹x)` almost everywhere. It is the product of a unitary
multiplication operator (`MeasureTheory.Lp.multiplicationStarAlgHom`) and ordinary
left translation (`MeasureTheory.Measure.leftRegular`).

The family satisfies `λ(s) λ(t) = ω(s,t) • λ(st)`. A merely Borel multiplier need not
give continuous orbits, but every matrix coefficient `s ↦ ⟪f, λ(s) g⟫` is measurable.
When `L²(G, μ)` is separable, the family is Borel into the strong unitary group.
This gives the regular example of the projective representations in Dana Williams,
*Crossed Products of C*-Algebras*,
Appendix D, Proposition D.28; see also Lemma D.43 for the coefficient criterion.
-/

public noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.FactorSet

variable {G : Type*} [Group G] [MeasurableSpace G]
  (ω : @FactorSet G Circle _ _ (trivialMulDistribMulAction G Circle))
  (hω : Measurable ω) (μ : Measure G)

section Translation

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- The projective left-regular family of a measurable circle multiplier, with the phase
acting **after** ordinary left translation. -/
def twistedLeftRegular (s : G) : StrongUnitary ℂ (Lp ℂ 2 μ) :=
  .ofUnitary (Unitary.map (StarMonoidHom.ofClass (Lp.multiplicationStarAlgHom (𝕜 := ℂ) μ ℂ))
    (Lp.unitaryOfCircle (f := fun x ↦ ω (s, s⁻¹ * x))
      (hω.comp (measurable_const.prodMk (measurable_const_mul _))).aemeasurable) *
    ⟨μ.leftRegular ℂ ℂ 2 s, μ.isUnitary_leftRegular.mem_unitary s⟩)

/-- The twisted translation formula, with the null set allowed to depend on `s` and `f`. -/
theorem coeFn_twistedLeftRegular (s : G) (f : Lp ℂ 2 μ) :
    ω.twistedLeftRegular hω μ s f =ᵐ[μ] fun x ↦ (ω (s, s⁻¹ * x) : ℂ) * f (s⁻¹ * x) := by
  simp only [twistedLeftRegular, StrongUnitary.ofUnitary_apply, Submonoid.coe_mul, Unitary.coe_map,
    StarMonoidHom.ofClass_coe, Lp.multiplicationStarAlgHom_apply, mul_apply_eq_comp]
  refine (Lp.multiplicationOperator_ae _ _).trans ?_
  simp only [smul_eq_mul]
  exact (Lp.coeFn_unitaryOfCircle _).mul (μ.coeFn_leftRegular (𝕜 := ℂ) 2 s f)

@[simp]
theorem twistedLeftRegular_one : ω.twistedLeftRegular hω μ 1 = 1 := by
  refine StrongUnitary.ext fun f ↦ Lp.ext ?_
  filter_upwards [ω.coeFn_twistedLeftRegular hω μ 1 f] with x hx
  simp [hx]

/-- Twisted left translation realizes the original multiplier, not its inverse. -/
@[simp]
theorem twistedLeftRegular_mul_twistedLeftRegular (s t : G) :
    ω.twistedLeftRegular hω μ s * ω.twistedLeftRegular hω μ t =
      ω (s, t) • ω.twistedLeftRegular hω μ (s * t) := by
  refine StrongUnitary.ext fun f ↦ ?_
  rw [StrongUnitary.mul_apply, StrongUnitary.circle_smul_apply]
  apply Lp.ext
  have ht := (measurePreserving_mul_left μ s⁻¹).quasiMeasurePreserving.ae_eq_comp
    (ω.coeFn_twistedLeftRegular hω μ t f)
  filter_upwards [ω.coeFn_twistedLeftRegular hω μ s (ω.twistedLeftRegular hω μ t f), ht,
    Lp.coeFn_smul (ω (s, t) : ℂ) (ω.twistedLeftRegular hω μ (s * t) f),
    ω.coeFn_twistedLeftRegular hω μ (s * t) f] with x hs ht hsmul hst
  simp only [Function.comp_apply] at ht
  -- Install the trivial G-action for the cocycle identity, not for the circle action above.
  let := trivialMulDistribMulAction G Circle
  have hc := congrArg (fun z : Circle ↦ (z : ℂ)) (ω.isMulCocycle₂ s t (t⁻¹ * (s⁻¹ * x)))
  simp only [trivialMulDistribMulAction_smul, mul_inv_cancel_left, Circle.coe_mul] at hc
  simp only [hs, ht, hsmul, Pi.smul_apply, smul_eq_mul, hst, mul_inv_rev, mul_assoc]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using
    congrArg (· * f (t⁻¹ * (s⁻¹ * x))) hc.symm

/-- The inverse translation carries a phase even for a normalized multiplier. -/
@[simp]
theorem inv_twistedLeftRegular (s : G) :
    (ω.twistedLeftRegular hω μ s)⁻¹ = (ω (s⁻¹, s))⁻¹ • ω.twistedLeftRegular hω μ s⁻¹ := by
  apply inv_eq_of_mul_eq_one_left
  rw [smul_mul_assoc, twistedLeftRegular_mul_twistedLeftRegular, inv_smul_smul,
    inv_mul_cancel, twistedLeftRegular_one]

attribute [local instance] trivialMulDistribMulAction in
/-- For the trivial multiplier the underlying operator is ordinary left translation. -/
@[simp]
theorem toCLM_twistedLeftRegular_trivial (s : G) :
    ((trivial G Circle).twistedLeftRegular measurable_trivial μ s).toCLM =
      μ.leftRegular ℂ ℂ 2 s := by
  refine ContinuousLinearMap.ext fun f ↦ Lp.ext ?_
  rw [StrongUnitary.toCLM_apply]
  refine EventuallyEq.trans ?_ (μ.coeFn_leftRegular (𝕜 := ℂ) 2 s f).symm
  simpa using coeFn_twistedLeftRegular (trivial G Circle) measurable_trivial μ s f

/-- On counting measure, translation sends `δₜ` to `ω(s,t) δₛₜ`. -/
@[simp]
theorem twistedLeftRegular_countHilbertBasis [MeasurableSingletonClass G] (s t : G) :
    ω.twistedLeftRegular hω Measure.count s (L2.countHilbertBasis ℂ G t) =
      (ω (s, t) : ℂ) • L2.countHilbertBasis ℂ G (s * t) := by
  apply Lp.ext
  filter_upwards [ω.coeFn_twistedLeftRegular hω Measure.count s (L2.countHilbertBasis ℂ G t),
    Lp.coeFn_smul (ω (s, t) : ℂ) (L2.countHilbertBasis ℂ G (s * t))] with x hx hsmul
  rw [hx, hsmul]
  by_cases h : x = s * t
  · simp [L2.coeFn_countHilbertBasis, h]
  · simp [L2.coeFn_countHilbertBasis, inv_mul_eq_iff_eq_mul, h]

/-- A matrix coefficient of the regular family as a scalar integral. -/
theorem inner_twistedLeftRegular (s : G) (f g : Lp ℂ 2 μ) :
    ⟪f, ω.twistedLeftRegular hω μ s g⟫_ℂ =
      ∫ x, ⟪f x, (ω (s, s⁻¹ * x) : ℂ) * g (s⁻¹ * x)⟫_ℂ ∂μ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((ω.coeFn_twistedLeftRegular hω μ s g).mono fun x hx ↦ by simp only [hx])

end Translation

variable [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulLeftInvariant]

/-- Matrix coefficients are measurable without a separability hypothesis on `L²`. -/
theorem measurable_inner_twistedLeftRegular (f g : Lp ℂ 2 μ) :
    Measurable fun s ↦ ⟪f, ω.twistedLeftRegular hω μ s g⟫_ℂ := by
  -- Use the fixed test vector to localize all the integrals to the same σ-finite set.
  have hf := MemLp.aefinStronglyMeasurable (Lp.memLp f) ENNReal.ofNat_ne_top
  have heq (s : G) : ⟪f, ω.twistedLeftRegular hω μ s g⟫_ℂ =
      ∫ x in hf.sigmaFiniteSet, ⟪f x, (ω (s, s⁻¹ * x) : ℂ) * g (s⁻¹ * x)⟫_ℂ ∂μ := by
    rw [inner_twistedLeftRegular]
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [(ae_restrict_iff' hf.measurableSet.compl).mp hf.ae_eq_zero_compl] with x hx hx'
    simp [hx hx']
  simp_rw [heq]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  have h : Measurable fun p : G × G ↦ p.1⁻¹ * p.2 := measurable_fst.inv.mul measurable_snd
  exact ((Lp.stronglyMeasurable f).comp_measurable measurable_snd).inner
    ((Circle.measurable_coe.comp (hω.comp (measurable_fst.prodMk h))).stronglyMeasurable.mul
      ((Lp.stronglyMeasurable g).comp_measurable h))

/-- The projective left-regular family is Borel in the strong operator topology when
`L²(G, μ)` is separable, in particular for Haar measure on a second-countable locally
compact Hausdorff group. -/
theorem measurable_twistedLeftRegular [SeparableSpace (Lp ℂ 2 μ)] :
    Measurable (ω.twistedLeftRegular hω μ) :=
  StrongUnitary.measurable_iff_forall_measurable_inner.mpr
    (ω.measurable_inner_twistedLeftRegular hω μ)

end TauCeti.FactorSet
