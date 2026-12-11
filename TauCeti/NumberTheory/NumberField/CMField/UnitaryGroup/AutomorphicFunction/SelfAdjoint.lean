/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Convolution
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson

/-!
# Adjoints for the Petersson product on adelic unitary groups

Let `V` be a hermitian space with an adelic frame of signs `s` over a CM field `E`, with adelic
unitary group `G(s) = G_∞(s) × G_f`. This file computes adjoints for the Petersson product
`⟨F, F'⟩ = ∫ conj F · F' dν` (`TauCeti.adelicUnitaryGroup.petersson`) over `Γ_V \ G(s)`: right
translation by `x` is adjoint to right translation by `x⁻¹`, and right convolution over the real
points with an integrable kernel `k` satisfying `k(y⁻¹) = conj k(y)`, such as an idempotent kernel,
is self-adjoint on bounded automorphic functions.

## Main results

* `TauCeti.FramedHermitianSpace.petersson_comp_mul_right`: for bounded automorphic `F`, `F'` and
  `x ∈ G(s)`, `⟨F(· x), F'⟩ = ⟨F, F'(· x⁻¹)⟩` for the cutoff measure `Γ_V.cutoffMeasure μ` of a
  right invariant, left `Γ_V`-invariant `μ` with an orbit cutoff.
* `TauCeti.adelicUnitaryGroup.petersson_infiniteConv_right`: for a finite measure `ν`, integrable
  `k` and bounded continuous `F`, `F'`, `⟨F', R(k)F⟩ = ∫ k(z) ⟨F', F(· (z, 1))⟩ dz` (Fubini).
* `TauCeti.FramedHermitianSpace.petersson_infiniteConv_comm`,
  `TauCeti.FramedHermitianSpace.peterssonForm_boundedAutomorphicInfiniteConv`: for an integrable
  `k` on `G_∞(s)` with `k(y⁻¹) = conj k(y)` and an inversion invariant measure,
  `⟨F, R(k)F'⟩ = ⟨R(k)F, F'⟩` for bounded automorphic `F`, `F'`. This applies to an idempotent
  kernel `e` through `TauCeti.IsIdempotentKernel.integrable` and
  `TauCeti.IsIdempotentKernel.apply_inv`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean`, declarations
`New.integral_mul_realConv`, `New.Space.petersson_realConv_right`,
`New.Space.integral_comp_mul_right`, `New.Space.IsAutomorphic.petersson_comp_mul_right` and
`New.Space.petersson_realConv_comm`. Here the measures are parameters, translation invariance over
`Γ_V \ G(s)` is `MeasureTheory.identDistrib_cutoffMeasure_mul_right`, and self-adjointness is
stated for every integrable `k` with `k(y⁻¹) = conj k(y)`, not only for idempotent kernels.
-/

public section

noncomputable section

open BoundedContinuousFunction MeasureTheory NumberField
open scoped BoundedContinuousFunction ComplexConjugate

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} [MeasurableSpace (adelicUnitaryGroup E s)]

namespace adelicUnitaryGroup

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]

/-- **Fubini for the Petersson product**: for a finite measure `ν` on `G(s)`, an integrable `k`
on `G_∞(s)` and bounded continuous `F`, `F'`, the convolution `R(k)F` in the right argument may be
taken out of the Petersson product: `⟨F', R(k)F⟩ = ∫ k(z) ⟨F', F(· (z, 1))⟩ dμ(z)`. -/
theorem petersson_infiniteConv_right [BorelSpace (adelicUnitaryGroup E s)]
    [MeasurableMul₂ (adelicUnitaryGroup E s)]
    [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    {ν : Measure (adelicUnitaryGroup E s)} [IsFiniteMeasure ν]
    {μ : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite μ]
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : Integrable k μ)
    (F F' : adelicUnitaryGroup E s →ᵇ ℂ) :
    petersson ν F' (infiniteConv μ k F) =
      ∫ z, k z * petersson ν F' (fun g ↦ F (g * ofInfinite E s z)) ∂μ := by
  have hint : Integrable (Function.uncurry fun g z ↦
      conj (F' g) * k z * F (g * ofInfinite E s z)) (ν.prod μ) :=
    ((((star F').integrable ν).congr (.of_forall fun g ↦ by simp) :
      Integrable (fun g ↦ conj (F' g)) ν).mul_prod hk).mul_bdd
      (F.continuous.measurable.comp (measurable_fst.mul
        ((continuous_ofInfinite s).measurable.comp measurable_snd))).aestronglyMeasurable
      (.of_forall fun _ ↦ F.norm_coe_le_norm _)
  calc petersson ν F' (infiniteConv μ k F)
      = ∫ g, ∫ z, conj (F' g) * k z * F (g * ofInfinite E s z) ∂μ ∂ν := by
        simp only [petersson_def, infiniteConv_apply, ← integral_const_mul, mul_assoc]
    _ = ∫ z, k z * petersson ν F' (fun g ↦ F (g * ofInfinite E s z)) ∂μ := by
        rw [integral_integral_swap hint]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        simp only [petersson_def, ← integral_const_mul, mul_left_comm (k z), mul_assoc]

end adelicUnitaryGroup

namespace FramedHermitianSpace

open adelicUnitaryGroup

variable {V : FramedHermitianSpace E s} [MeasurableMul₂ (adelicUnitaryGroup E s)]
  [Countable V.rationalPoints] {μ : Measure (adelicUnitaryGroup E s)} [SFinite μ]
  [μ.IsMulRightInvariant]
  [SMulInvariantMeasure V.rationalPoints (adelicUnitaryGroup E s) μ]
  [HasOrbitCutoff (Measure.count : Measure V.rationalPoints) (adelicUnitaryGroup E s)]

/-- Right translation by `x` is adjoint to right translation by `x⁻¹` for the Petersson product
over `Γ_V \ G(s)`: `⟨F(· x), F'⟩ = ⟨F, F'(· x⁻¹)⟩` for bounded automorphic `F`, `F'`, the product
taken against `Γ_V.cutoffMeasure μ` for a right invariant `μ` on `G(s)`. -/
theorem petersson_comp_mul_right [OpensMeasurableSpace (adelicUnitaryGroup E s)]
    (F F' : V.BoundedAutomorphicFunction) (x : adelicUnitaryGroup E s) :
    petersson (V.rationalPoints.cutoffMeasure μ) (fun g ↦ F (g * x)) F' =
      petersson (V.rationalPoints.cutoffMeasure μ) F (fun g ↦ F' (g * x⁻¹)) := by
  have : MeasurableSMul₂ V.rationalPoints (adelicUnitaryGroup E s) :=
    ⟨measurable_fst.subtypeVal.mul measurable_snd⟩
  have hinv (γ : V.rationalPoints) (g : adelicUnitaryGroup E s) :
      conj (F (γ • g)) * F' (γ • g * x⁻¹) = conj (F g) * F' (g * x⁻¹) := by
    simp only [Subgroup.smul_def, smul_eq_mul, mul_assoc, F.rationalPoint_mul γ.property,
      F'.rationalPoint_mul γ.property]
  simpa only [petersson_def, mul_inv_cancel_right] using
    (identDistrib_cutoffMeasure_mul_right x
      (by fun_prop : Measurable fun g ↦ conj (F g) * F' (g * x⁻¹)) hinv).integral_eq

variable [BorelSpace (adelicUnitaryGroup E s)] [IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ)]
  [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [MeasurableInv (infiniteAdelicUnitaryGroup E s)] {μ' : Measure (infiniteAdelicUnitaryGroup E s)}
  [SFinite μ'] [μ'.IsInvInvariant] {k : infiniteAdelicUnitaryGroup E s → ℂ}

/-- **Right convolution with a hermitian kernel is self-adjoint** for the Petersson product over
`Γ_V \ G(s)`: `⟨F, R(k)F'⟩ = ⟨R(k)F, F'⟩` for bounded automorphic `F`, `F'` and an integrable `k`
with `k(y⁻¹) = conj k(y)` for an inversion invariant measure `μ'` on `G_∞(s)`. An idempotent kernel
`e` is such a `k` (`IsIdempotentKernel.integrable`, `IsIdempotentKernel.apply_inv`). -/
theorem petersson_infiniteConv_comm (hk : Integrable k μ') (hk_inv : ∀ y, k y⁻¹ = conj (k y))
    (F F' : V.BoundedAutomorphicFunction) :
    petersson (V.rationalPoints.cutoffMeasure μ) F (infiniteConv μ' k F') =
      petersson (V.rationalPoints.cutoffMeasure μ) (infiniteConv μ' k F) F' := by
  set ν := V.rationalPoints.cutoffMeasure μ with hν
  calc petersson ν F (infiniteConv μ' k F')
      = ∫ y, k y * petersson ν F (fun g ↦ F' (g * ofInfinite E s y)) ∂μ' :=
        petersson_infiniteConv_right hk F'.val F.val
    _ = ∫ y, k y * petersson ν (fun g ↦ F (g * ofInfinite E s y⁻¹)) F' ∂μ' := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [hν, petersson_comp_mul_right, map_inv, inv_inv]
    _ = conj (∫ y, k y⁻¹ * petersson ν F' (fun g ↦ F (g * ofInfinite E s y⁻¹)) ∂μ') := by
        rw [← integral_conj]
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        simp only [map_mul, conj_petersson, hk_inv, Complex.conj_conj]
    _ = conj (∫ y, k y * petersson ν F' (fun g ↦ F (g * ofInfinite E s y)) ∂μ') :=
        congrArg conj (integral_inv_eq_self
          (fun y ↦ k y * petersson ν F' fun g ↦ F (g * ofInfinite E s y)) μ')
    _ = petersson ν (infiniteConv μ' k F) F' := by
        rw [← conj_petersson]
        exact congrArg conj (petersson_infiniteConv_right hk F.val F'.val).symm

/-- `R(k)` is self-adjoint for `peterssonForm` on bounded automorphic functions, for an integrable
`k` with `k(y⁻¹) = conj k(y)`, such as an idempotent kernel: `⟨F, R(k)F'⟩ = ⟨R(k)F, F'⟩`. -/
theorem peterssonForm_boundedAutomorphicInfiniteConv (hk : Integrable k μ')
    (hk_inv : ∀ y, k y⁻¹ = conj (k y)) (F F' : V.BoundedAutomorphicFunction) :
    V.peterssonForm (V.rationalPoints.cutoffMeasure μ) F
        (V.boundedAutomorphicInfiniteConv hk F') =
      V.peterssonForm (V.rationalPoints.cutoffMeasure μ)
        (V.boundedAutomorphicInfiniteConv hk F) F' := by
  have h (G : V.BoundedAutomorphicFunction) :
      ⇑(V.boundedAutomorphicInfiniteConv hk G) = infiniteConv μ' k G :=
    funext (boundedAutomorphicInfiniteConv_apply hk G)
  rw [peterssonForm_apply, peterssonForm_apply, h, h]
  exact petersson_infiniteConv_comm hk hk_inv F F'

end FramedHermitianSpace

end TauCeti
