/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending maps on finite-rank operators in Schatten norm

The finite-rank operators from `E` to `F` form a common dense domain for the Schatten
classes `S_p(E, F)` with `1 ≤ p ≤ ∞`. A bound in the extended Schatten gauge places the
images in the target class and controls the norm of the unique continuous extension.
At `p = ∞` the target consists of compact operators. For `p ≤ q`, if the underlying
operators of the two extensions agree on every finite-rank input, they agree on all of `S_p`.

The dense-domain version also applies when agreement is required on a larger domain,
such as the intersection of the Hilbert–Schmidt and Schatten classes.

## Implementation notes

The bounded extension uses Mathlib's `LinearMap.extendOfNorm`, with
`LinearMap.extendOfNorm_eq`, `LinearMap.opNorm_extendOfNorm_le` and
`LinearMap.extendOfNorm_unique` providing its three defining properties.
Endpoint compatibility uses `DenseRange.equalizer`.
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti

variable {𝕜 E F E' F' : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

section DenseRange

variable {D X : Type*} [AddCommMonoid D] [Module 𝕜 D]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (i : D →ₗ[𝕜] X) (hi : DenseRange i)
  (T : D →ₗ[𝕜] E' →L[𝕜] F') (C : ℝ≥0) (hT : ∀ A, schattenGauge p (T A) ≤ C * ‖i A‖ₑ)

private def denseExtensionWithSpec (hi : DenseRange i)
    (hT : ∀ A, schattenGauge p (T A) ≤ C * ‖i A‖ₑ) :
    {S : X →L[𝕜] SchattenClass 𝕜 p E' F' //
      ‖S‖ ≤ C ∧ (∀ A, (S (i A)).toContinuousLinearMap = T A) ∧
      ∀ R : X →L[𝕜] SchattenClass 𝕜 p E' F',
        (∀ A, (R (i A)).toContinuousLinearMap = T A) → S = R} := by
  -- `extendOfNorm` needs additive inverses on D. Scalar multiplication by -1 supplies
  -- them, with the given additive monoid as the underlying monoid.
  letI := Module.addCommMonoidToAddCommGroup 𝕜 (M := D)
  let f : D →ₗ[𝕜] SchattenClass 𝕜 p E' F' := OperatorGauge.Carrier.lift T fun A ↦ by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply]
    exact (hT A).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  have hf (A) : (f A).toContinuousLinearMap = T A := by
    simp [f]
  have hb (A) : ‖f A‖ ≤ C * ‖i A‖ := by
    have h : ‖f A‖ₑ ≤ (C : ℝ≥0∞) * ‖i A‖ₑ := by
      simpa only [SchattenClass.enorm_eq_schattenGauge, hf] using hT A
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eNorm] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h
  refine ⟨f.extendOfNorm i, LinearMap.opNorm_extendOfNorm_le hi C.coe_nonneg hb, ?_, ?_⟩
  · intro A
    rw [LinearMap.extendOfNorm_eq hi ⟨C, hb⟩, hf]
  · intro R hR
    apply LinearMap.extendOfNorm_unique hi C hb
    exact LinearMap.ext fun A ↦ OperatorGauge.Carrier.ext ((hR A).trans (hf A).symm)

/-- The continuous Schatten-valued extension of `T` along the dense linear map `i`. -/
def schattenExtensionOfDenseRange : X →L[𝕜] SchattenClass 𝕜 p E' F' :=
  (denseExtensionWithSpec p i T C hi hT).val

/-- At every point of the dense domain the extension has underlying operator `T A`. -/
@[simp]
theorem schattenExtensionOfDenseRange_apply (A : D) :
    (schattenExtensionOfDenseRange p i hi T C hT (i A)).toContinuousLinearMap = T A :=
  (denseExtensionWithSpec p i T C hi hT).property.2.1 A

/-- The extension along a dense linear map has operator norm at most the given bound. -/
theorem opNorm_schattenExtensionOfDenseRange_le :
    ‖schattenExtensionOfDenseRange p i hi T C hT‖ ≤ C :=
  (denseExtensionWithSpec p i T C hi hT).property.1

/-- Agreement on the image of the dense linear map determines the extension. -/
theorem schattenExtensionOfDenseRange_unique (R : X →L[𝕜] SchattenClass 𝕜 p E' F')
    (hR : ∀ A, (R (i A)).toContinuousLinearMap = T A) :
    schattenExtensionOfDenseRange p i hi T C hT = R :=
  (denseExtensionWithSpec p i T C hi hT).property.2.2 R hR

include hi hT in
/-- There is a unique continuous Schatten-valued map agreeing with `T` along `i`, and its
operator norm is at most `C`. -/
theorem exists_schattenExtension_of_denseRange :
    ∃ S : X →L[𝕜] SchattenClass 𝕜 p E' F',
      ‖S‖ ≤ C ∧ (∀ A, (S (i A)).toContinuousLinearMap = T A) ∧
      ∀ R : X →L[𝕜] SchattenClass 𝕜 p E' F',
        (∀ A, (R (i A)).toContinuousLinearMap = T A) → S = R :=
  ⟨schattenExtensionOfDenseRange p i hi T C hT,
    opNorm_schattenExtensionOfDenseRange_le p i hi T C hT,
    schattenExtensionOfDenseRange_apply p i hi T C hT,
    schattenExtensionOfDenseRange_unique p i hi T C hT⟩

end DenseRange

section FiniteRank

variable (T : ContinuousLinearMap.finiteRange 𝕜 E F →ₗ[𝕜] E' →L[𝕜] F')
  (C : ℝ≥0) (hT : ∀ A, schattenGauge p (T A) ≤ C * schattenGauge p A.val)

include hT in
private theorem finiteRank_extension_bound (A) :
    schattenGauge p (T A) ≤ C * ‖finiteRankToSchatten p A‖ₑ := by
  simpa only [SchattenClass.enorm_eq_schattenGauge, toContinuousLinearMap_finiteRankToSchatten]
    using hT A

/-- The bounded extension to `S_p` of an operator-valued map on the finite-rank operators. -/
def schattenExtension : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F' :=
  schattenExtensionOfDenseRange p (finiteRankToSchatten p) (denseRange_finiteRankToSchatten p) T C
    (finiteRank_extension_bound p T C hT)

/-- The extension agrees with the original map on every finite-rank input. -/
@[simp]
theorem schattenExtension_apply (A) :
    (schattenExtension p T C hT (finiteRankToSchatten p A)).toContinuousLinearMap = T A :=
  schattenExtensionOfDenseRange_apply ..

/-- The operator norm of the Schatten extension is at most the finite-rank bound. -/
theorem opNorm_schattenExtension_le : ‖schattenExtension p T C hT‖ ≤ C :=
  opNorm_schattenExtensionOfDenseRange_le ..

/-- A continuous map on `S_p` agreeing with `T` on finite-rank inputs equals its extension. -/
theorem schattenExtension_unique (R : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F')
    (hR : ∀ A, (R (finiteRankToSchatten p A)).toContinuousLinearMap = T A) :
    schattenExtension p T C hT = R :=
  schattenExtensionOfDenseRange_unique p _ _ T C _ R hR

include hT in
/-- A linear map on finite-rank operators bounded in the extended Schatten gauge has a unique
continuous extension to `S_p` with the same bound. -/
theorem exists_schattenExtension :
    ∃ S : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F',
      ‖S‖ ≤ C ∧ (∀ A, (S (finiteRankToSchatten p A)).toContinuousLinearMap = T A) ∧
      ∀ R : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F',
        (∀ A, (R (finiteRankToSchatten p A)).toContinuousLinearMap = T A) → S = R :=
  ⟨schattenExtension p T C hT, opNorm_schattenExtension_le p T C hT,
    schattenExtension_apply p T C hT, schattenExtension_unique p T C hT⟩

end FiniteRank

/-- Continuous linear maps on two ordered Schatten classes commute with inclusion when their
underlying operators agree on every finite-rank input. -/
theorem SchattenClass.inclusion_comp_eq_comp_inclusion {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (S : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F')
    (R : SchattenClass 𝕜 q E F →L[𝕜] SchattenClass 𝕜 q E' F')
    (h : ∀ A : ContinuousLinearMap.finiteRange 𝕜 E F,
      (S (finiteRankToSchatten p A)).toContinuousLinearMap =
        (R (finiteRankToSchatten q A)).toContinuousLinearMap) :
    (inclusion hpq).comp S = R.comp (inclusion hpq) := by
  apply DFunLike.coe_injective
  apply (denseRange_finiteRankToSchatten p).equalizer
    ((inclusion hpq).comp S).continuous (R.comp (inclusion hpq)).continuous
  funext A
  apply OperatorGauge.Carrier.ext
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, toContinuousLinearMap_inclusion,
    inclusion_finiteRankToSchatten] using h A

end TauCeti
