/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Norm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Petersson
import TauCeti.Analysis.InnerProductSpace.Gram.ChainRatio

/-!
# The Gram determinant of the lower theta-lift chain on good forms

For admissible data `D` with chain length `m = 2 ^ D.e`, the lower chain `lowerChainAtLevel` sends
principal-level forms on `Y_0 = D.gridSpace W 0 false 0 0` to algebraic modular forms on the
definite terminal space `Y_m = D.gridSpace W 0 false 0 m` of level
`J_ξ^last = D.chainLevel (D.lowerChainBlockNumber m) ξ` and character
`D.chainLevelChar (D.lowerChainBlockNumber m) ξ`.

The Petersson pairing over `Γ_{Y_0} \ G(Y_0)` is positive definite on the subspace of good forms
`D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char`
(`isPosDef_lowerChainGoodPeterssonForm`), turning it into a complex inner product space via
`LinearMap.PairingSpace`. Restricting `lowerChainAtLevel` to this inner product space defines the
chain map on good forms (`lowerChainOnGood`), whose squared norm determinant with respect to the
class-sum inner product on `Y_m` is the **chain determinant** `Z(ξ) = det (Θ_ξ* Θ_ξ)`
(`chainDeterminant`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGoodPeterssonForm`: the Petersson sesquilinear
  form on the good forms of `Y_0`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGood`: the lower chain `lowerChainAtLevel`
  restricted to the Petersson inner product space of good forms on `Y_0`.
* `TauCeti.OneSidedBound.AdmissibleData.chainDeterminant`: the Gram determinant
  `Z(ξ) = (lowerChainOnGood).normDet ^ 2` of the lower chain on good forms.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.isPosDef_lowerChainGoodPeterssonForm`: the Petersson form
  on good forms of `Y_0` is positive definite.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainOnGood_injective_iff`: `lowerChainOnGood` is
  injective iff `lowerChainUpTo` at stage `2 ^ D.e` is injective on good forms.
* `TauCeti.OneSidedBound.AdmissibleData.inner_lowerChainOnGood`: the class inner product of
  `lowerChainOnGood` in terms of the Petersson product of `lowerChainUpTo`.
* `TauCeti.OneSidedBound.AdmissibleData.chainDeterminant_pos_iff`: `chainDeterminant` is positive
  iff `lowerChainOnGood` is injective.
* `TauCeti.OneSidedBound.AdmissibleData.chainDeterminant_eq_det_gram`: `chainDeterminant` is the
  determinant of the Gram matrix of the images of any Petersson-orthonormal basis of good forms.
* `TauCeti.OneSidedBound.AdmissibleData.ofReal_chainDeterminant_eq_pow_mul_det`: when the
  Petersson pairing of `lowerChainUpTo` on good forms is `c • S`, `chainDeterminant` equals
  `((finrank ℂ W') * [K₀ : J_ξ^last] * c) ^ dim(goodForms) * S.det`.

## Provenance

Adapted from `New.Data.Θ`, `New.Data.chainDeterminant`, and `New.Data.chainDeterminant_pos` in
`src/New/Determinant/Chain/NormOfChain.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the
good forms on `Y_0` carry the Petersson inner product via `LinearMap.PairingSpace`, the archimedean
types `T` and terminal representation `π` are parameters as in `Chain/Lower/Lift.lean`, and
`chainDeterminant` is `ℝ`-valued (`normDet ^ 2`) to match `LinearMap.normDet` and the ratio
factorizations in `Analysis/InnerProductSpace/Gram/`.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing LinearMap MeasureTheory Module NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped InnerProductSpace NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-- Short-circuit for instance search over the host field. -/
private local instance instOpensMeasurableSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-- Short-circuit for instance search over the host field. -/
private local instance instBorelSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → ℤˣ) :
    BorelSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-! ### The Petersson inner product on good forms of `Y_0` -/

section GoodPetersson

variable (W : WeilData (P.hostCMType (22 * D.e)))
  {D} (T : D.TriangleTypes)
  (T_char : ∀ w : D.auxiliaryPrimePlaces,
    MulChar (AlgebraicClosure (ResidueField
      (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)

/-- The canonical inclusion of good forms on `Y_0 = D.gridSpace W 0 false 0 0` into bounded
automorphic functions on `Y_0`. -/
private def goodFormsToBounded :
    D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char →ₗ[ℂ]
      (D.gridSpace W 0 false 0 0).BoundedAutomorphicFunction :=
  ((D.gridSpace W 0 false 0 0).formsOfType (T.μ false 0 0) (T.e false 0 0)).toSubmodule.subtype ∘ₗ
    ((D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)).subtype ∘ₗ
    (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char).subtype

private theorem goodFormsToBounded_injective :
    Function.Injective (goodFormsToBounded W T T_char) :=
  Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)

/-- The Petersson sesquilinear form over `Γ_{Y_0} \ G(Y_0)` restricted to the good forms on
`Y_0 = D.gridSpace W 0 false 0 0`. -/
def lowerChainGoodPeterssonForm :
    D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char →ₗ⋆[ℂ]
      D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char →ₗ[ℂ] ℂ :=
  (((D.gridSpace W 0 false 0 0).peterssonForm (triangleMeasure W T false 0 0)).comp
    (goodFormsToBounded W T T_char)).compl₂ (goodFormsToBounded W T T_char)

/-- Evaluation of `lowerChainGoodPeterssonForm` as the Petersson integral over `Γ_{Y_0} \ G(Y_0)`.
-/
@[simp]
theorem lowerChainGoodPeterssonForm_apply
    (x y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char) :
    lowerChainGoodPeterssonForm W T T_char x y =
      adelicUnitaryGroup.petersson (triangleMeasure W T false 0 0) x.val.val.val y.val.val.val :=
  (D.gridSpace W 0 false 0 0).peterssonForm_apply _ _

/-- The Petersson form on the good forms of `Y_0` is positive definite, making
`LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char)` a complex inner product space. -/
instance isPosDef_lowerChainGoodPeterssonForm :
    (lowerChainGoodPeterssonForm W T T_char).IsPosDef where
  isSymm := ⟨fun x y ↦ by
    simpa only [lowerChainGoodPeterssonForm_apply] using
      adelicUnitaryGroup.conj_petersson (triangleMeasure W T false 0 0) x.val.val.val y.val.val.val⟩
  re_apply_self_pos v hv := by
    have hv' : goodFormsToBounded W T T_char v ≠ 0 :=
      (map_ne_zero_iff _ (goodFormsToBounded_injective W T T_char)).2 hv
    have hpos := FramedHermitianSpace.re_peterssonForm_cutoffMeasure_self_pos
      (μ := adelicUnitaryGroup.prodHaar E _ (T.μ false 0 0)) hv'
    rw [FramedHermitianSpace.peterssonForm_apply] at hpos
    rw [lowerChainGoodPeterssonForm_apply, RCLike.re_eq_complex_re]
    exact hpos

end GoodPetersson

/-! ### The lower chain on good forms and its Gram determinant -/

section ChainDeterminant

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)
  (T_char : ∀ w : D.auxiliaryPrimePlaces,
    MulChar (AlgebraicClosure (ResidueField
      (w.val.adicCompletionIntegers (P.hostField (22 * D.e))))) ℂ)
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W'] {v : W'}
  {π : ContRepresentation ℂ
    (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.gridSign false 0 0 (2 ^ D.e))) W'}
  (hπ : ∀ w : W',
    Continuous fun z : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e))
        (D.gridSign false 0 0 (2 ^ D.e)) ↦ (π z w : W'))
  (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
  (hμ : T.μ false 0 (2 ^ D.e) =
    haarProb (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.gridSign false 0 0 (2 ^ D.e))))
  (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
  {e : InfinitePlace (P.hostField (22 * D.e)) → ℤ}
  {υ : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
    (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e)))) →ₜ*
    Circle}
  (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
  (ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
  (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield (P.hostField (22 * D.e)))
      (P.hostField (22 * D.e)),
    x.val ∈ IdeleGroup.principalSubgroup (𝓞 (P.hostField (22 * D.e))) (P.hostField (22 * D.e)) →
      D.gridChar υ ξ true j r x = 1)
  (θ : ∀ j, W.spaceOfData
    (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
  (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
    ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))

/-- **The lower chain restricted to good forms (`Θ_ξ`)**: `lowerChainAtLevel` precomposed with the
inclusion of the good forms on `Y_0`, viewed on their Petersson inner product space. -/
def lowerChainOnGood :
    LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char) →ₗ[ℂ]
      (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel (A := ℂ) (W := W')
        π.toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) :=
  lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ ∘ₗ
    (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char).subtype ∘ₗ
    (LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char)).symm.toLinearMap

/-- On a good form `y` (read in the Petersson pairing space), `lowerChainOnGood` agrees with
`lowerChainAtLevel`. -/
@[simp]
theorem lowerChainOnGood_apply
    (y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char) :
    lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ
        (LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char) y) =
      lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y.val := by
  dsimp only [lowerChainOnGood, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype]
  exact congrArg (fun z ↦ lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ z.val)
    ((LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char)).symm_apply_apply y)

/-- `lowerChainOnGood` is injective if and only if `lowerChainUpTo` at stage `2 ^ D.e` is
injective on the good forms of `Y_0`. -/
theorem lowerChainOnGood_injective_iff :
    Function.Injective (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ) ↔
      Function.Injective (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) ∘ₗ
        (D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0)
          T_char).subtype) := by
  let eG := LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char)
  constructor
  · intro hinj x y hxy
    refine eG.injective (hinj ?_)
    dsimp only [eG]
    rw [lowerChainOnGood_apply, lowerChainOnGood_apply, lowerChainAtLevel_eq_iff]
    exact hxy
  · intro hinj x y hxy
    obtain ⟨x', rfl⟩ := eG.surjective x
    obtain ⟨y', rfl⟩ := eG.surjective y
    dsimp only [eG] at hxy
    rw [lowerChainOnGood_apply, lowerChainOnGood_apply, lowerChainAtLevel_eq_iff] at hxy
    exact congrArg eG (hinj hxy)

variable [Fintype (DoubleCoset.Quotient
  ((D.gridSpace W 0 false 0 (2 ^ D.e)).finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.GridIndex false 0 (2 ^ D.e))))
  (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ :
    Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.GridIndex false 0 (2 ^ D.e)))))]

/-- **Class inner product of `lowerChainOnGood`.** On the definite terminal space `Y_m`, the class
inner product of `lowerChainOnGood x` and `lowerChainOnGood y` equals
`dim(W') · [K₀ : J_ξ^last]` times the Petersson inner product of their `lowerChainUpTo` scalar
forms at stage `2 ^ D.e`. -/
theorem inner_lowerChainOnGood
    (x y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char) :
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    ⟪lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ
        (LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char) x),
      lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ
        (LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char) y)⟫_ℂ =
      (finrank ℂ W' : ℂ) *
        ((D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ).relIndex
          (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) *
        adelicUnitaryGroup.petersson (triangleMeasure W T false 0 (2 ^ D.e))
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x.val).val
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y.val).val := by
  rw [lowerChainOnGood_apply, lowerChainOnGood_apply]
  exact inner_lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x.val y.val

variable [FiniteDimensional ℂ
  (LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char))]

/-- **The chain determinant `Z(ξ) = det (Θ_ξ* Θ_ξ)`**: the squared norm determinant of
`lowerChainOnGood` from the Petersson inner product space of good forms on `Y_0` to the class-sum
inner product space of algebraic modular forms on `Y_m` of level `D.chainLevel` and character
`D.chainLevelChar`. -/
def chainDeterminant : ℝ :=
  letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ).normDet ^ 2

/-- Unfolding lemma for `chainDeterminant`. -/
theorem chainDeterminant_def :
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    chainDeterminant h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ =
      (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ).normDet ^ 2 :=
  (rfl)

/-- The chain determinant is nonnegative. -/
theorem chainDeterminant_nonneg :
    0 ≤ chainDeterminant h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ :=
  sq_nonneg _

/-- The chain determinant is positive if and only if `lowerChainOnGood` is injective. -/
theorem chainDeterminant_pos_iff :
    0 < chainDeterminant h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ ↔
      Function.Injective (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ) := by
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  rw [chainDeterminant_def, sq_pos_iff, Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]

/-- The chain determinant equals the determinant of the class-inner-product Gram matrix of the
images of any Petersson-orthonormal basis of good forms on `Y_0`. -/
theorem chainDeterminant_eq_det_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ
      (LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char))) :
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    letI := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
      (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
      (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (chainDeterminant h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ : ℂ) =
      (Matrix.gram ℂ (fun i ↦
        lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ (b i))).det := by
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  exact (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ).normDet_sq_eq_det_gram b

/-- **Determinant formula from the Petersson Gram operator.** If the Petersson pairing of
`lowerChainUpTo` at stage `2 ^ D.e` on good forms is `c` times the Petersson pairing on `Y_0` with
an endomorphism `S` of the good forms, then `chainDeterminant` (cast to `ℂ`) equals
`((finrank ℂ W') * [K₀ : J_ξ^last] * c) ^ dim(goodForms) * S.det`. -/
theorem ofReal_chainDeterminant_eq_pow_mul_det {c : ℂ}
    {S : Module.End ℂ (LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char))}
    (hS : ∀ x y : D.goodForms (D.gridSpace W 0 false 0 0) (T.μ false 0 0) (T.e false 0 0) T_char,
      adelicUnitaryGroup.petersson (triangleMeasure W T false 0 (2 ^ D.e))
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x.val).val
          (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y.val).val =
        c * ⟪LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char) x,
          S (LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char) y)⟫_ℂ) :
    (chainDeterminant h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ : ℂ) =
      ((finrank ℂ W' : ℂ) *
          ((D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ).relIndex
            (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) * c) ^
          finrank ℂ (LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char)) *
        S.det := by
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassNormedAddCommGroup π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let _ := (D.gridSpace W 0 false 0 (2 ^ D.e)).levelClassInnerProductSpace π.toRepresentation
    (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
  let eG := LinearMap.PairingSpace.equiv (lowerChainGoodPeterssonForm W T T_char)
  have hgram : ∀ x y : LinearMap.PairingSpace (lowerChainGoodPeterssonForm W T T_char),
      ⟪lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ x,
        lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ hθ y⟫_ℂ =
        ((finrank ℂ W' : ℂ) *
            ((D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ).relIndex
              (integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) : ℂ) * c) *
          ⟪x, S y⟫_ℂ := by
    intro x y
    obtain ⟨x', rfl⟩ := eG.surjective x
    obtain ⟨y', rfl⟩ := eG.surjective y
    dsimp only [eG]
    rw [inner_lowerChainOnGood, hS x' y']
    ring
  rw [chainDeterminant_def]
  exact (lowerChainOnGood h₄ h₇ W T T_char hπ hu hi hv hμ he hυ ξ hχ θ
    hθ).normDet_sq_eq_pow_mul_det_of_inner_map_map_eq hgram

end ChainDeterminant

end TauCeti.OneSidedBound.AdmissibleData
