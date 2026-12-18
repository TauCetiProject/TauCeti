/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.MapNorm
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Extending maps on finite-rank operators in Schatten norm

The finite-rank operators from `E` to `F` form a common dense domain for the Schatten
classes `S_p(E, F)` with `1 ≤ p ≤ ∞`. A bound in the extended Schatten gauge places the
images in the target class and controls the norm of the unique continuous linear extension.
At `p = ∞` the target consists of compact operators. For `p ≤ q`, if the underlying
operators of the two extensions agree on every finite-rank input, they agree on all of `S_p`.

The dense-domain version also applies when agreement is required on a larger domain,
such as the intersection of the Hilbert–Schmidt and Schatten classes. A linear map
`T : S₂(E, F) → S₂(E', F')` of finite `S_p` norm `‖T‖_p` (`TauCeti.schattenMapNorm`) maps
`S₂ ∩ S_p` into `S₂ ∩ S_p`, boundedly for `‖·‖_p`. Its **bounded extension**
`LinearMap.schattenMapExtension` is the continuous linear map `S_p(E, F) → S_p(E', F')` agreeing
with `T` on `S₂ ∩ S_p` (`LinearMap.toContinuousLinearMap_schattenMapExtension`).

* Its operator norm is `‖T‖_p` (`LinearMap.enorm_schattenMapExtension`).
* It is determined by its values on finite-rank operators (`LinearMap.schattenMapExtension_unique`).
* For `p ≤ 2` it is the restriction of `T` to `S_p ⊆ S₂`
  (`LinearMap.inclusion_schattenMapExtension`), and for `2 ≤ p` it extends `T` from `S₂ ⊆ S_p`
  (`LinearMap.schattenMapExtension_inclusion`). At `p = 2` it is `T`
  (`LinearMap.schattenMapExtension_two_apply`).
* It is linear and functorial in `T` (`LinearMap.schattenMapExtension_add`,
  `LinearMap.schattenMapExtension_smul`, `LinearMap.schattenMapExtension_id`,
  `LinearMap.schattenMapExtension_comp`).
* The extension of a two-sided multiplication `A ↦ V A W` is `A ↦ V A W` on all of `S_p`
  (`ContinuousLinearMap.toContinuousLinearMap_schattenMapExtension_compCompₗ`).

## Implementation notes

The bounded extension uses Mathlib's `LinearMap.extendOfNorm`, with
`LinearMap.extendOfNorm_eq`, `LinearMap.opNorm_extendOfNorm_le` and
`LinearMap.extendOfNorm_unique` providing its three defining properties.
Endpoint compatibility uses `DenseRange.equalizer`.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3, Section 1.1, for the
  extension to `S_p` of a map on `S₂ ∩ S_p`.
-/

public section

noncomputable section

open ContinuousLinearMap LinearMap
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
  let f : D →ₗ[𝕜] SchattenClass 𝕜 p E' F' := T.liftOperatorGaugeCarrier fun A ↦ by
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

/-- The continuous linear extension of `T` from finite-rank operators to `S_p` is unique. -/
theorem schattenExtension_unique (R : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F')
    (hR : ∀ A, (R (finiteRankToSchatten p A)).toContinuousLinearMap = T A) :
    schattenExtension p T C hT = R :=
  schattenExtensionOfDenseRange_unique p _ _ T C _ R hR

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

/-! ### The bounded extension of a map on Hilbert–Schmidt operators -/

section MapExtension

variable {p}

private instance one_le_min_two : Fact (1 ≤ min p 2) :=
  ⟨le_min Fact.out one_le_two⟩

/-- An operator lying in both `S_p` and `S₂` comes from `S_{min p 2} = S₂ ∩ S_p`. -/
private theorem exists_inclusion_min_eq {A : SchattenClass 𝕜 p E F} {B : SchattenClass 𝕜 2 E F}
    (h : A.toContinuousLinearMap = B.toContinuousLinearMap) :
    ∃ C : SchattenClass 𝕜 (min p 2) E F, SchattenClass.inclusion (min_le_left p 2) C = A ∧
      SchattenClass.inclusion (min_le_right p 2) C = B := by
  have hC : schattenGauge (min p 2) A.toContinuousLinearMap < ∞ := by
    rcases min_choice p 2 with hp | hp
    · simpa only [hp, schattenOperatorGauge_apply] using A.gauge_lt_top
    · simpa only [hp, h, schattenOperatorGauge_apply] using B.gauge_lt_top
  exact ⟨⟨A.toContinuousLinearMap, OperatorGauge.mem_finiteSubmodule.2 (by simpa using hC)⟩,
    OperatorGauge.Carrier.ext (by simp), OperatorGauge.Carrier.ext (by simpa using h)⟩

/-- **The bounded extension** to `S_p` of a linear map `T` on Hilbert–Schmidt operators with
`‖T‖_p < ∞`: the continuous linear map `S_p(E, F) → S_p(E', F')` that agrees with `T` on
`S₂ ∩ S_p`. At `p = ∞` it maps compact operators to compact operators. -/
def _root_.LinearMap.schattenMapExtension
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') (hT : schattenMapNorm p T ≠ ∞) :
    SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F' :=
  schattenExtensionOfDenseRange p (SchattenClass.inclusion (min_le_left p 2)).toLinearMap
    (SchattenClass.denseRange_inclusion (min_le_left p 2))
    ((OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge 2 E' F')).toLinearMap ∘ₗ
      T ∘ₗ (SchattenClass.inclusion (min_le_right p 2)).toLinearMap)
    (schattenMapNorm p T).toNNReal fun A ↦ by
      have hA := (SchattenClass.inclusion (min_le_left p 2) A).gauge_lt_top.ne
      simpa [SchattenClass.enorm_eq_schattenGauge, ENNReal.coe_toNNReal hT] using
        schattenGauge_apply_le_schattenMapNorm_mul T
          (A := SchattenClass.inclusion (min_le_right p 2) A) (by simpa using hA)

variable (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') (hT : schattenMapNorm p T ≠ ∞)

/-- **The extension agrees with `T` on `S₂ ∩ S_p`**: if `A ∈ S_p` and `B ∈ S₂` are the same
operator, then the extension at `A` is `T B`. -/
theorem _root_.LinearMap.toContinuousLinearMap_schattenMapExtension {A : SchattenClass 𝕜 p E F}
    {B : SchattenClass 𝕜 2 E F} (h : A.toContinuousLinearMap = B.toContinuousLinearMap) :
    (schattenMapExtension T hT A).toContinuousLinearMap = (T B).toContinuousLinearMap := by
  obtain ⟨C, rfl, rfl⟩ := exists_inclusion_min_eq h
  exact (schattenExtensionOfDenseRange_apply ..).trans (by simp)

/-- The extension agrees with `T` on finite-rank operators. -/
@[simp]
theorem _root_.LinearMap.toContinuousLinearMap_schattenMapExtension_finiteRankToSchatten
    (A : ContinuousLinearMap.finiteRange 𝕜 E F) :
    (schattenMapExtension T hT (finiteRankToSchatten p A)).toContinuousLinearMap =
      (T (finiteRankToSchatten 2 A)).toContinuousLinearMap :=
  toContinuousLinearMap_schattenMapExtension T hT (by simp)

/-- **The extension has norm `‖T‖_p`.** -/
@[simp]
theorem _root_.LinearMap.enorm_schattenMapExtension :
    ‖schattenMapExtension T hT‖ₑ = schattenMapNorm p T := by
  apply le_antisymm
  · rw [← ENNReal.coe_toNNReal hT, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    exact opNorm_schattenExtensionOfDenseRange_le ..
  · refine schattenMapNorm_le fun B hB ↦ ?_
    let A : SchattenClass 𝕜 p E F := ⟨B.toContinuousLinearMap,
      OperatorGauge.mem_finiteSubmodule.2 (by simpa using hB.trans_lt ENNReal.one_lt_top)⟩
    have hA : ‖A‖ₑ ≤ 1 := by rwa [SchattenClass.enorm_eq_schattenGauge]
    rw [← toContinuousLinearMap_schattenMapExtension T hT (A := A) rfl,
      ← SchattenClass.enorm_eq_schattenGauge]
    simpa using (schattenMapExtension T hT).le_opENorm_of_le hA

/-- The operator norm of the extension is the finite real number `‖T‖_p`. -/
theorem _root_.LinearMap.norm_schattenMapExtension :
    ‖schattenMapExtension T hT‖ = (schattenMapNorm p T).toReal := by
  rw [← enorm_schattenMapExtension T hT, toReal_eNorm]

variable {T} in
/-- **Uniqueness of the extension.** A continuous linear map `S_p(E, F) → S_p(E', F')` that agrees
with `T` on finite-rank operators is the bounded extension of `T`. -/
theorem _root_.LinearMap.schattenMapExtension_unique
    {R : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F'}
    (hR : ∀ A : ContinuousLinearMap.finiteRange 𝕜 E F,
      (R (finiteRankToSchatten p A)).toContinuousLinearMap =
        (T (finiteRankToSchatten 2 A)).toContinuousLinearMap) :
    schattenMapExtension T hT = R :=
  DFunLike.coe_injective <| (denseRange_finiteRankToSchatten p).equalizer
    (schattenMapExtension T hT).continuous R.continuous <| funext fun A ↦
      OperatorGauge.Carrier.ext <| by simp [hR]

/-- For `p ≤ 2` the extension is the restriction of `T` to `S_p ⊆ S₂`. -/
@[simp]
theorem _root_.LinearMap.inclusion_schattenMapExtension (hp : p ≤ 2) (A : SchattenClass 𝕜 p E F) :
    SchattenClass.inclusion hp (schattenMapExtension T hT A) =
      T (SchattenClass.inclusion hp A) :=
  OperatorGauge.Carrier.ext <| by
    simpa using toContinuousLinearMap_schattenMapExtension T hT (A := A)
      (B := SchattenClass.inclusion hp A) (by simp)

/-- For `2 ≤ p` the extension agrees with `T` on all of `S₂ ⊆ S_p`. -/
@[simp]
theorem _root_.LinearMap.schattenMapExtension_inclusion (hp : 2 ≤ p) (B : SchattenClass 𝕜 2 E F) :
    schattenMapExtension T hT (SchattenClass.inclusion hp B) =
      SchattenClass.inclusion hp (T B) :=
  OperatorGauge.Carrier.ext <| by
    simpa using toContinuousLinearMap_schattenMapExtension T hT (B := B)
      (A := SchattenClass.inclusion hp B) (by simp)

/-- **The Hilbert–Schmidt endpoint.** At `p = 2` the extension of `T` is `T` itself. -/
@[simp]
theorem _root_.LinearMap.schattenMapExtension_two_apply (hT : schattenMapNorm 2 T ≠ ∞)
    (A : SchattenClass 𝕜 2 E F) :
    schattenMapExtension T hT A = T A :=
  OperatorGauge.Carrier.ext (toContinuousLinearMap_schattenMapExtension T hT rfl)

/-- The extension of the zero map is zero. -/
@[simp]
theorem _root_.LinearMap.schattenMapExtension_zero :
    schattenMapExtension (p := p) (0 : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
      (by simp) = 0 :=
  schattenMapExtension_unique _ fun A ↦ by simp

/-- The extension of the identity is the identity. -/
@[simp]
theorem _root_.LinearMap.schattenMapExtension_id :
    schattenMapExtension LinearMap.id schattenMapNorm_id_ne_top =
      ContinuousLinearMap.id 𝕜 (SchattenClass 𝕜 p E F) :=
  schattenMapExtension_unique _ fun A ↦ by simp

/-- The extension is additive in the map. -/
theorem _root_.LinearMap.schattenMapExtension_add
    {S T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'}
    (hS : schattenMapNorm p S ≠ ∞) (hT : schattenMapNorm p T ≠ ∞) :
    schattenMapExtension (S + T) (schattenMapNorm_add_ne_top hS hT) =
      schattenMapExtension S hS + schattenMapExtension T hT :=
  schattenMapExtension_unique _ fun A ↦ by simp

/-- The extension is homogeneous in the map. -/
theorem _root_.LinearMap.schattenMapExtension_smul (c : 𝕜) :
    schattenMapExtension (c • T) (schattenMapNorm_smul_ne_top c hT) =
      c • schattenMapExtension T hT :=
  schattenMapExtension_unique _ fun A ↦ by simp

variable {E'' F'' : Type*}
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- **Functoriality.** The extension of a composite is the composite of the extensions. -/
theorem _root_.LinearMap.schattenMapExtension_comp
    {S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F''}
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'} (hS : schattenMapNorm p S ≠ ∞)
    (hT : schattenMapNorm p T ≠ ∞) :
    schattenMapExtension (S ∘ₗ T) (schattenMapNorm_comp_ne_top hS hT) =
      (schattenMapExtension S hS).comp (schattenMapExtension T hT) :=
  schattenMapExtension_unique _ fun A ↦
    toContinuousLinearMap_schattenMapExtension S hS (by simp)

/-- **Two-sided multiplication on `S_p`.** For bounded `V` and `W`, the extension of
`A ↦ V A W` is `A ↦ V A W` on all of `S_p`. -/
@[simp]
theorem _root_.ContinuousLinearMap.toContinuousLinearMap_schattenMapExtension_compCompₗ
    (V : F →L[𝕜] F') (W : E' →L[𝕜] E) (A : SchattenClass 𝕜 p E F) :
    (schattenMapExtension (SchattenClass.compCompₗ V W)
      (V.schattenMapNorm_compCompₗ_ne_top W) A).toContinuousLinearMap =
        V ∘L A.toContinuousLinearMap ∘L W := by
  -- both sides are continuous in `A ∈ S_p` for the operator norm and agree on finite-rank `A`
  let ι := OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge (𝕜 := 𝕜) p E F)
  let ι' := OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge (𝕜 := 𝕜) p E' F')
  have hl : Continuous fun A ↦ ι' (schattenMapExtension (SchattenClass.compCompₗ V W)
      (V.schattenMapNorm_compCompₗ_ne_top W) A) := by fun_prop
  have hr : Continuous fun A ↦ V ∘L ι A ∘L W := by fun_prop
  simpa [ι, ι'] using congrFun ((denseRange_finiteRankToSchatten p).equalizer hl hr
    (funext fun B ↦ by simp [ι, ι'])) A

end MapExtension

end TauCeti
