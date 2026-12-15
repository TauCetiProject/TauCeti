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
`TauCeti.schattenMapExtension` is the continuous linear map `S_p(E, F) → S_p(E', F')` agreeing
with `T` on `S₂ ∩ S_p` (`TauCeti.toContinuousLinearMap_schattenMapExtension`).

* Its operator norm is `‖T‖_p` (`TauCeti.enorm_schattenMapExtension`).
* It is determined by its values on finite-rank operators (`TauCeti.schattenMapExtension_unique`).
* For `p ≤ 2` it is the restriction of `T` to `S_p ⊆ S₂`
  (`TauCeti.inclusion_schattenMapExtension`), and for `2 ≤ p` it extends `T` from `S₂ ⊆ S_p`
  (`TauCeti.schattenMapExtension_inclusion`).
* It is linear and functorial in `T` (`TauCeti.schattenMapExtension_add`,
  `TauCeti.schattenMapExtension_smul`, `TauCeti.schattenMapExtension_id`,
  `TauCeti.schattenMapExtension_comp`).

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

variable (𝕜 E F p) in
/-- The Hilbert–Schmidt operators of finite `p`-gauge, `S₂ ∩ S_p`, as a submodule of `S₂`. -/
private def finiteGaugeSubmodule : Submodule 𝕜 (SchattenClass 𝕜 2 E F) :=
  (schattenOperatorGauge p E F).finiteSubmodule.comap
    (OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge 2 E F)).toLinearMap

private theorem mem_finiteGaugeSubmodule {A : SchattenClass 𝕜 2 E F} :
    A ∈ finiteGaugeSubmodule 𝕜 E F p ↔ schattenGauge p A.toContinuousLinearMap < ∞ := by
  simp [finiteGaugeSubmodule]

/-- The inclusion of `S₂ ∩ S_p` into `S_p`. -/
private def finiteGaugeToSchatten : finiteGaugeSubmodule 𝕜 E F p →ₗ[𝕜] SchattenClass 𝕜 p E F :=
  ((OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge 2 E F)).toLinearMap ∘ₗ
    (finiteGaugeSubmodule 𝕜 E F p).subtype).liftOperatorGaugeCarrier fun A ↦ by
      simpa using mem_finiteGaugeSubmodule.1 A.property

private theorem toContinuousLinearMap_finiteGaugeToSchatten (A : finiteGaugeSubmodule 𝕜 E F p) :
    (finiteGaugeToSchatten A).toContinuousLinearMap = A.val.toContinuousLinearMap := by
  simp [finiteGaugeToSchatten]

/-- An element of `S_p` whose operator lies in `S₂` comes from `S₂ ∩ S_p`. -/
private theorem exists_finiteGaugeToSchatten_eq {A : SchattenClass 𝕜 p E F}
    {B : SchattenClass 𝕜 2 E F} (h : A.toContinuousLinearMap = B.toContinuousLinearMap) :
    ∃ C : finiteGaugeSubmodule 𝕜 E F p, finiteGaugeToSchatten C = A ∧ C.val = B :=
  ⟨⟨B, mem_finiteGaugeSubmodule.2 (by simpa [← h] using A.gauge_lt_top)⟩,
    OperatorGauge.Carrier.ext ((toContinuousLinearMap_finiteGaugeToSchatten _).trans h.symm), rfl⟩

private theorem denseRange_finiteGaugeToSchatten :
    DenseRange (finiteGaugeToSchatten (𝕜 := 𝕜) (E := E) (F := F) (p := p)) := by
  apply (SchattenClass.dense_setOf_schattenGauge_lt_top p 2).mono
  intro A hA
  obtain ⟨C, hC, -⟩ := exists_finiteGaugeToSchatten_eq (A := A)
    (B := ⟨A.toContinuousLinearMap, OperatorGauge.mem_finiteSubmodule.2 (by simpa using hA)⟩) rfl
  exact ⟨C, hC⟩

/-- **The bounded extension** to `S_p` of a linear map `T` on Hilbert–Schmidt operators with
`‖T‖_p < ∞`: the continuous linear map `S_p(E, F) → S_p(E', F')` that agrees with `T` on
`S₂ ∩ S_p`. At `p = ∞` it maps compact operators to compact operators. -/
def schattenMapExtension (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    (hT : schattenMapNorm p T ≠ ∞) : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F' :=
  schattenExtensionOfDenseRange p finiteGaugeToSchatten denseRange_finiteGaugeToSchatten
    ((OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge 2 E' F')).toLinearMap ∘ₗ
      T ∘ₗ Submodule.subtype _) (schattenMapNorm p T).toNNReal fun A ↦ by
    simpa [SchattenClass.enorm_eq_schattenGauge, toContinuousLinearMap_finiteGaugeToSchatten,
      ENNReal.coe_toNNReal hT] using
      schattenGauge_apply_le_schattenMapNorm_mul T (A := A.val)
        (mem_finiteGaugeSubmodule.1 A.property).ne

variable (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') (hT : schattenMapNorm p T ≠ ∞)

/-- **The extension agrees with `T` on `S₂ ∩ S_p`**: if `A ∈ S_p` and `B ∈ S₂` are the same
operator, then the extension at `A` is `T B`. -/
theorem toContinuousLinearMap_schattenMapExtension {A : SchattenClass 𝕜 p E F}
    {B : SchattenClass 𝕜 2 E F} (h : A.toContinuousLinearMap = B.toContinuousLinearMap) :
    (schattenMapExtension T hT A).toContinuousLinearMap = (T B).toContinuousLinearMap := by
  obtain ⟨C, rfl, rfl⟩ := exists_finiteGaugeToSchatten_eq h
  simp [schattenMapExtension]

/-- The extension agrees with `T` on finite-rank operators. -/
@[simp]
theorem toContinuousLinearMap_schattenMapExtension_finiteRankToSchatten
    (A : ContinuousLinearMap.finiteRange 𝕜 E F) :
    (schattenMapExtension T hT (finiteRankToSchatten p A)).toContinuousLinearMap =
      (T (finiteRankToSchatten 2 A)).toContinuousLinearMap :=
  toContinuousLinearMap_schattenMapExtension T hT (by simp)

/-- **The extension has norm `‖T‖_p`.** -/
@[simp]
theorem enorm_schattenMapExtension : ‖schattenMapExtension T hT‖ₑ = schattenMapNorm p T := by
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
theorem norm_schattenMapExtension :
    ‖schattenMapExtension T hT‖ = (schattenMapNorm p T).toReal := by
  rw [← enorm_schattenMapExtension T hT, toReal_eNorm]

variable {T} in
/-- **Uniqueness of the extension.** A continuous linear map `S_p(E, F) → S_p(E', F')` that agrees
with `T` on finite-rank operators is the bounded extension of `T`. -/
theorem schattenMapExtension_unique {R : SchattenClass 𝕜 p E F →L[𝕜] SchattenClass 𝕜 p E' F'}
    (hR : ∀ A : ContinuousLinearMap.finiteRange 𝕜 E F,
      (R (finiteRankToSchatten p A)).toContinuousLinearMap =
        (T (finiteRankToSchatten 2 A)).toContinuousLinearMap) :
    schattenMapExtension T hT = R :=
  DFunLike.coe_injective <| (denseRange_finiteRankToSchatten p).equalizer
    (schattenMapExtension T hT).continuous R.continuous <| funext fun A ↦
      OperatorGauge.Carrier.ext <| by simp [hR]

/-- For `p ≤ 2` the extension is the restriction of `T` to `S_p ⊆ S₂`. -/
@[simp]
theorem inclusion_schattenMapExtension (hp : p ≤ 2) (A : SchattenClass 𝕜 p E F) :
    SchattenClass.inclusion hp (schattenMapExtension T hT A) =
      T (SchattenClass.inclusion hp A) :=
  OperatorGauge.Carrier.ext <| by
    simpa using toContinuousLinearMap_schattenMapExtension T hT (A := A)
      (B := SchattenClass.inclusion hp A) (by simp)

/-- For `2 ≤ p` the extension agrees with `T` on all of `S₂ ⊆ S_p`. -/
@[simp]
theorem schattenMapExtension_inclusion (hp : 2 ≤ p) (B : SchattenClass 𝕜 2 E F) :
    schattenMapExtension T hT (SchattenClass.inclusion hp B) =
      SchattenClass.inclusion hp (T B) :=
  OperatorGauge.Carrier.ext <| by
    simpa using toContinuousLinearMap_schattenMapExtension T hT (B := B)
      (A := SchattenClass.inclusion hp B) (by simp)

/-- The extension of the identity is the identity. -/
@[simp]
theorem schattenMapExtension_id
    (h : schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] _) ≠ ∞) :
    schattenMapExtension LinearMap.id h = ContinuousLinearMap.id 𝕜 (SchattenClass 𝕜 p E F) :=
  schattenMapExtension_unique h fun A ↦ by simp

/-- The extension is additive in the map. -/
theorem schattenMapExtension_add {S T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'}
    (hS : schattenMapNorm p S ≠ ∞) (hT : schattenMapNorm p T ≠ ∞)
    (hST : schattenMapNorm p (S + T) ≠ ∞) :
    schattenMapExtension (S + T) hST = schattenMapExtension S hS + schattenMapExtension T hT :=
  schattenMapExtension_unique hST fun A ↦ by simp

/-- The extension is homogeneous in the map. -/
theorem schattenMapExtension_smul (c : 𝕜) (hcT : schattenMapNorm p (c • T) ≠ ∞) :
    schattenMapExtension (c • T) hcT = c • schattenMapExtension T hT :=
  schattenMapExtension_unique hcT fun A ↦ by simp

variable {E'' F'' : Type*}
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- **Functoriality.** The extension of a composite is the composite of the extensions. -/
theorem schattenMapExtension_comp {S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F''}
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'} (hS : schattenMapNorm p S ≠ ∞)
    (hT : schattenMapNorm p T ≠ ∞) (hST : schattenMapNorm p (S ∘ₗ T) ≠ ∞) :
    schattenMapExtension (S ∘ₗ T) hST =
      (schattenMapExtension S hS).comp (schattenMapExtension T hT) :=
  schattenMapExtension_unique hST fun A ↦
    toContinuousLinearMap_schattenMapExtension S hS (by simp)

end MapExtension

end TauCeti
