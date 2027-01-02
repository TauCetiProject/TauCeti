/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Grading
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.ModularForms.ThetaLift.BesselPoincare
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GoodForms.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar

/-!
# The Poincaré map of an admissible datum

For an admissible datum `D`, the initial lower space `Y₀ = D.lowerChainSpace W 0` splits as the
definite source space `X₀` of rank `n₀ = 3 ^ D.e' + 1 - 2 ^ D.e` and a string of odd length
`2 ^ D.e - 1` (`D.sourceGrading W c`). This file defines the Bessel period `besselPeriod` of a
source form `φ ∈ D.sourceForms` against a bounded automorphic function on `U(Y₀)` for the additive
character `ψ(½ W.j ·)` of the Weil data `W`, and constructs the Poincaré map
`poincareAt : D.sourceForms →ₗ[ℂ] Y₀.principalForms μ k …` representing this period in the
Petersson inner product.

The archimedean type `(μ, k)` (as in `Good/Forms.lean`) and the grading constant `c` are
parameters; finite-dimensionality of `Y₀.principalForms μ k …` is a typeclass hypothesis. Here `c`
is the constant of the generic unipotent character `ψ_U(u) = ψ(½ W.j tr(𝔢 u))` (with `𝔢` the shift
of `D.sourceGrading W c`), so it enters the Bessel period and the Poincaré map although the Bessel
subgroup `R₀` does not depend on it. Once `k` is taken to be the discrete-series cusp kernel of
`2ς`, `c` is fixed to the grading constant of the chain, and `(g, t)` is chosen from the Bessel
unfolding, `poincareAt` becomes the Poincaré map `𝒫` entering the seesaw identity and the
normalised Poincaré maps.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.besselPeriod`: the Bessel period
  `∫_{[R₀]} 𝒲_φ(r) conj(y(r g)) dr` of a source form against a bounded automorphic function on `Y₀`.
* `TauCeti.OneSidedBound.AdmissibleData.poincareAt`: the Poincaré map `𝒫_{g, t}` from
  `D.sourceForms` to the forms of principal level at the auxiliary places on `Y₀`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.continuous_apply_sourceWeightRep`: `z ↦ t (ρ(z) v)` is
  continuous for every linear form `t` on the source Weyl module.
* `TauCeti.OneSidedBound.AdmissibleData.isBesselEquivariant_besselSourceFn`: `𝒲_φ` is equivariant
  on `R₀(𝔸)` for every source form `φ`.
* `TauCeti.OneSidedBound.AdmissibleData.coe_poincareAt_apply`: the underlying function of
  `𝒫_{g, t} φ` agrees with `FramedHermitianSpace.besselPoincareMap`.
* `TauCeti.OneSidedBound.AdmissibleData.eq_poincareAt_iff` and
  `TauCeti.OneSidedBound.AdmissibleData.peterssonForm_poincareAt`: `⟨y, 𝒫_{g, t} φ⟩` is the Bessel
  period of `φ` against `y`, and this uniquely determines `𝒫_{g, t}`.
* `TauCeti.OneSidedBound.AdmissibleData.poincareAt_smul`: `𝒫_{g, a t} = a 𝒫_{g, t}`.
* `TauCeti.OneSidedBound.AdmissibleData.relIndex_mul_integral_mul_poincareAt`: unfolding of
  `[J_M : J ∩ J_M] ∫_{[U(Y₀)]} z · 𝒫_{g, t} φ` against a form `z` of the conjugate type and any
  level `J`.

## Attribution

Adapted from `New.Data.isEquivariant_sourceFn`, `New.Data.besselPeriod`,
`New.Data.besselPeriod_apply`, `New.Data.poincareAt`, `New.Data.inner_poincareAt`,
`New.Data.poincareAt_smul` and `New.Data.integral_mul_poincareAt` in
`grh/src/New/UpperBound/Objects/PoincareMap.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
archimedean type and grading constant are fixed; here they are parameters, and the construction
specializes `TauCeti.FramedHermitianSpace.besselPoincareMap`.
-/

public section
noncomputable section

open LinearMap Matrix MeasureTheory NumberField Representation TauCeti.DualWeylModule
  TauCeti.GlobalNumberFields TauCeti.integralAdelicUnitaryGroup
open scoped ComplexConjugate NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "n₀" => (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)
local notation "X₀" => FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n₀)

/-! ### The Bessel period -/

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT (3 ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- Matrix coefficients `z ↦ t (D.sourceWeightRep z v)` of the source weight representation are
continuous for every linear form `t` on the source Weyl module. -/
theorem continuous_apply_sourceWeightRep
    (t : WeylCoord (fun _ : InfinitePlace E ↦ n₀) D.sourceWeightDiagram →ₗ[ℂ] ℂ)
    (v : WeylCoord (fun _ : InfinitePlace E ↦ n₀) D.sourceWeightDiagram) :
    Continuous fun z ↦ t (D.sourceWeightRep z v) :=
  t.continuous_of_finiteDimensional.comp
    ((P.hostCMType (22 * D.e)).continuous_schurWeightRep_apply n₀ D.sourceWeightDiagram 0 v)

variable (W : WeilData (P.hostCMType (22 * D.e))) (c : P.hostField (22 * D.e))

/-- For every source form `φ`, the Bessel source function `𝒲_φ` on `R₀(𝔸)` is continuous, left
invariant under `R₀(E)`, and transforms on the unipotent subgroup by
`𝒲_φ(u r) = ψ_U(u) 𝒲_φ(r)` with `ψ_U(u) = ψ(½ W.j tr(𝔢 u))`, where `𝔢` is the shift of
`D.sourceGrading W c`. -/
theorem isBesselEquivariant_besselSourceFn
    (t : WeylCoord (fun _ : InfinitePlace E ↦ n₀) D.sourceWeightDiagram →ₗ[ℂ] ℂ)
    (φ : D.sourceForms) :
    (D.lowerChainSpace W 0).IsBesselEquivariant (D.sourceGrading W c)
      (Circle.coeHom.compAddChar ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))))
      ((D.lowerChainSpace W 0).besselSourceFn (D.sourceGrading W c)
        (Circle.coeHom.compAddChar ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))))
        (adelicFunction D.sourceWeightRep t φ.val.val)) :=
  (D.lowerChainSpace W 0).isBesselEquivariant_besselSourceFn_adelicFunction (D.sourceGrading W c)
    D.sourceWeightRep t (D.continuous_apply_sourceWeightRep t) φ.val.property
    ((FramedHermitianSpace.standard E (Fin n₀)).isLocallyConstant_val_of_mem_algebraicModularForms
      D.sourceWeightRep
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1 φ.property))
    D.odd_lowerChainStringLength_zero (Nat.cast_ne_zero.mpr D.prime_N.ne_zero) _
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))

variable [MeasurableSpace ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))]
  [BorelSpace ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))]
  (η : Measure ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))) [η.IsHaarMeasure]
  (t : WeylCoord (fun _ : InfinitePlace (P.hostField (22 * D.e)) ↦ 3 ^ D.e' + 1 - 2 ^ D.e)
    D.sourceWeightDiagram →ₗ[ℂ] ℂ)
  (g : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))

/-- **The Bessel period** `∫_{[R₀]} 𝒲_φ(r) conj(y(r g)) dr` of a source form `φ ∈ D.sourceForms`
against a bounded automorphic function `y` on `Y₀ = D.lowerChainSpace W 0`, at an archimedean
point `g`, grading constant `c`, and linear form `t` on the source Weyl module. -/
def besselPeriod : D.sourceForms →ₗ[ℂ]
    (D.lowerChainSpace W 0).BoundedAutomorphicFunction →ₗ⋆[ℂ] ℂ :=
  ((D.lowerChainSpace W 0).besselPeriod (D.sourceGrading W c) η D.odd_lowerChainStringLength_zero
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
    (D.continuous_apply_sourceWeightRep t) g).comp
    (Submodule.inclusion
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1))

/-- The Bessel period of a source form `φ` against `y` is
`∫_{[R₀]} 𝒲_φ(r) conj(y(r g)) dr`. -/
@[simp]
theorem besselPeriod_apply (φ : D.sourceForms)
    (y : (D.lowerChainSpace W 0).BoundedAutomorphicFunction) :
    D.besselPeriod W c η t g φ y =
      ∫ r : (D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c),
        (D.lowerChainSpace W 0).besselSourceFn (D.sourceGrading W c)
            (Circle.coeHom.compAddChar
              ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))))
            (adelicFunction D.sourceWeightRep t φ.val.val) r *
          conj (y (r * adelicUnitaryGroup.ofInfinite E (D.lowerChainSign 0) g))
        ∂(((D.lowerChainSpace W 0).besselRationalPoints (D.sourceGrading W c)).subgroupOf
          ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))).cutoffMeasure η :=
  (D.lowerChainSpace W 0).besselPeriod_apply (D.sourceGrading W c) η
    D.odd_lowerChainStringLength_zero
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
    (D.continuous_apply_sourceWeightRep t) g
    (Submodule.inclusion
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1) φ) y

/-! ### The Poincaré map -/

variable [MeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e))
    (D.lowerChainSign 0))]
  [OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e))
    (D.lowerChainSign 0))]
  (μ : Measure (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0)))
  (k : infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0) → ℂ)
  [MeasurableSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  [BorelSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  (ν : Measure (adelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0)))
  [ν.IsHaarMeasure]

variable [Module.Finite ℂ ((D.lowerChainSpace W 0).principalForms μ k
    (fun w : D.auxiliaryPrimePlaces ↦ w.val))]

omit [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT (3 ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
  [MeasurableSpace ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))]
  [BorelSpace ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))]
  [η.IsHaarMeasure]
  [MeasurableSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  [BorelSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) (D.lowerChainSign 0))]
  [ν.IsHaarMeasure] in
/-- Finite-dimensionality of `principalForms` transfers to `formsOfTypeOfLevel` at the principal
residue level via `principalFormsEquiv`. -/
local instance finiteDimensional_formsOfTypeOfLevel_auxiliaryPrimePlaces :
    FiniteDimensional ℂ ((D.lowerChainSpace W 0).formsOfTypeOfLevel μ k
      (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)) :=
  Module.Finite.equiv
    ((D.lowerChainSpace W 0).principalFormsEquiv μ k (fun w : D.auxiliaryPrimePlaces ↦ w.val))

/-- **The Poincaré map** `𝒫_{g, t} : D.sourceForms → 𝒜(Y₀)` at an archimedean point `g` of
`U(Y₀)`, grading constant `c`, and linear form `t` on the source Weyl module: the form
`𝒫_{g, t} φ` of archimedean type `k` and principal level at the auxiliary places represents the
Bessel period of `φ` in the Petersson product over `Γ_{Y₀} \ U(Y₀)(𝔸)`
(`peterssonForm_poincareAt`). -/
def poincareAt : D.sourceForms →ₗ[ℂ]
    (D.lowerChainSpace W 0).principalForms μ k (fun w : D.auxiliaryPrimePlaces ↦ w.val) :=
  ((D.lowerChainSpace W 0).principalFormsEquiv μ k
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)).symm.toLinearMap ∘ₗ
    (D.lowerChainSpace W 0).besselPoincareMap (D.sourceGrading W c) η
      D.odd_lowerChainStringLength_zero
      (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
      (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
      (D.continuous_apply_sourceWeightRep t) g μ k
      (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν ∘ₗ
    Submodule.inclusion
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1)

/-- The underlying bounded automorphic function of `D.poincareAt … φ` agrees with that of
`FramedHermitianSpace.besselPoincareMap`. -/
theorem coe_poincareAt_apply (φ : D.sourceForms) :
    (D.poincareAt W c η t g μ k ν φ).val.val =
      ((D.lowerChainSpace W 0).besselPoincareMap (D.sourceGrading W c) η
        D.odd_lowerChainStringLength_zero
        (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
        (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
        (D.continuous_apply_sourceWeightRep t) g μ k
        (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν
        (Submodule.inclusion
          ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
            D.sourceWeightRep 1) φ)).val := by
  dsimp only [poincareAt, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact FramedHermitianSpace.coe_principalFormsEquiv_symm_apply _

/-- **The defining property of the Poincaré map.** For a form `y` of archimedean type `k` and
principal level at the auxiliary places on `Y₀`, the Petersson product `⟨y, 𝒫_{g, t} φ⟩` is the
Bessel period of `φ` against `y`. -/
theorem peterssonForm_poincareAt (φ : D.sourceForms)
    (y : (D.lowerChainSpace W 0).principalForms μ k (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.lowerChainSpace W 0).peterssonForm ((D.lowerChainSpace W 0).rationalPoints.cutoffMeasure ν)
        y.val.val (D.poincareAt W c η t g μ k ν φ).val.val =
      D.besselPeriod W c η t g φ y.val.val := by
  let y' := (D.lowerChainSpace W 0).principalFormsEquiv μ k
    (fun w : D.auxiliaryPrimePlaces ↦ w.val) y
  have hy' : y'.val = y.val.val := FramedHermitianSpace.coe_principalFormsEquiv_apply y
  rw [D.coe_poincareAt_apply W c η t g μ k ν φ, ← hy']
  exact (D.lowerChainSpace W 0).peterssonForm_besselPoincareMap (D.sourceGrading W c) η
    D.odd_lowerChainStringLength_zero
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
    (D.continuous_apply_sourceWeightRep t) g μ k
    (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν
    (Submodule.inclusion
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1) φ) y'

/-- The Poincaré map is the unique linear map `Q` from `D.sourceForms` to the forms of principal
level on `Y₀` such that `⟨y, Q φ⟩` is the Bessel period of `φ` against `y`. -/
theorem eq_poincareAt_iff
    (Q : D.sourceForms →ₗ[ℂ]
      (D.lowerChainSpace W 0).principalForms μ k (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    Q = D.poincareAt W c η t g μ k ν ↔
      ∀ φ (y : (D.lowerChainSpace W 0).principalForms μ k
        (fun w : D.auxiliaryPrimePlaces ↦ w.val)),
        (D.lowerChainSpace W 0).peterssonForm
            ((D.lowerChainSpace W 0).rationalPoints.cutoffMeasure ν) y.val.val (Q φ).val.val =
          D.besselPeriod W c η t g φ y.val.val := by
  let eP := (D.lowerChainSpace W 0).principalFormsEquiv μ k
    (fun w : D.auxiliaryPrimePlaces ↦ w.val)
  refine (LinearMap.ext_iff.trans <| forall_congr' fun φ ↦ ?_)
  have hP : eP (D.poincareAt W c η t g μ k ν φ) =
      (D.lowerChainSpace W 0).besselPoincareMap (D.sourceGrading W c) η
        D.odd_lowerChainStringLength_zero
        (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
        (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
        (D.continuous_apply_sourceWeightRep t) g μ k
        (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν
        (Submodule.inclusion
          ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
            D.sourceWeightRep 1) φ) :=
    Subtype.ext ((FramedHermitianSpace.coe_principalFormsEquiv_apply _).trans
      (D.coe_poincareAt_apply W c η t g μ k ν φ))
  refine eP.injective.eq_iff.symm.trans ?_
  refine (congrArg (eP (Q φ) = ·) hP).to_iff.trans ?_
  refine ((D.lowerChainSpace W 0).eq_besselPoincareMap_apply_iff (D.sourceGrading W c) η
    D.odd_lowerChainStringLength_zero
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
    (D.continuous_apply_sourceWeightRep t) g μ k
    (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν _ _).trans
    (eP.surjective.forall.trans (forall_congr' fun y ↦ ?_))
  have hy : (eP y).val = y.val.val := FramedHermitianSpace.coe_principalFormsEquiv_apply y
  have hQ : (eP (Q φ)).val = (Q φ).val.val :=
    FramedHermitianSpace.coe_principalFormsEquiv_apply (Q φ)
  rw [hy, hQ]
  rfl

/-- **Scaling the linear form scales the Poincaré map**: `𝒫_{g, a t} = a 𝒫_{g, t}`. -/
theorem poincareAt_smul (a : ℂ) :
    D.poincareAt W c η (a • t) g μ k ν = a • D.poincareAt W c η t g μ k ν := by
  unfold poincareAt
  rw [(D.lowerChainSpace W 0).besselPoincareMap_smul (D.sourceGrading W c) η
      D.odd_lowerChainStringLength_zero
      (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
      (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
      (D.continuous_apply_sourceWeightRep t) g μ k
      (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν a,
    LinearMap.smul_comp, LinearMap.comp_smul]

/-- **The Poincaré map against forms of any level.** Let `z` be a form on `Y₀` of the conjugate
type `star k` and of level `J`, and let `γ` be coset representatives of `J_M / (J ∩ J_M)`. Then

`[J_M : J ∩ J_M] ∫_{Γ_{Y₀} \ U(Y₀)(𝔸)} z · 𝒫_{g, t} φ = ∑ i, ∫_{[R₀]} 𝒲_φ(r) z(r g γ_i) dr`. -/
theorem relIndex_mul_integral_mul_poincareAt (φ : D.sourceForms)
    {J : Subgroup (finiteAdelicUnitaryGroup E (D.LowerChainIndex 0))}
    {z : (D.lowerChainSpace W 0).BoundedAutomorphicFunction}
    (hz : z ∈ (D.lowerChainSpace W 0).formsOfTypeOfLevel μ (star k) J)
    {α : Type*} [Fintype α]
    (γ : α → residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥)
    (hγ : Function.Bijective fun i ↦
      (γ i : residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥ ⧸
        J.subgroupOf _)) :
    (J.relIndex (residueLevel E (D.LowerChainIndex 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) : ℂ) *
        ∫ x, z x * (D.poincareAt W c η t g μ k ν φ).val.val x
          ∂(D.lowerChainSpace W 0).rationalPoints.cutoffMeasure ν =
      ∑ i, ∫ r : (D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c),
          (D.lowerChainSpace W 0).besselSourceFn (D.sourceGrading W c)
              (Circle.coeHom.compAddChar
                ((adeleAddChar E).mulShift (algebraMap E 𝔸[E] (W.j / 2))))
              (adelicFunction D.sourceWeightRep t φ.val.val) r *
            z (r * (adelicUnitaryGroup.ofInfinite E (D.lowerChainSign 0) g *
              adelicUnitaryGroup.ofFinite E (D.lowerChainSign 0) (γ i)))
        ∂(((D.lowerChainSpace W 0).besselRationalPoints (D.sourceGrading W c)).subgroupOf
          ((D.lowerChainSpace W 0).besselGroup (D.sourceGrading W c))).cutoffMeasure η := by
  rw [D.coe_poincareAt_apply W c η t g μ k ν φ]
  exact (D.lowerChainSpace W 0).relIndex_mul_integral_mul_besselPoincareMap (D.sourceGrading W c) η
    D.odd_lowerChainStringLength_zero
    (continuous_coeHom_compAddChar_adeleAddChar_mulShift (algebraMap E 𝔸[E] (W.j / 2)))
    (coeHom_compAddChar_adeleAddChar_mulShift_algebraMap (W.j / 2))
    (D.continuous_apply_sourceWeightRep t) g μ k
    (residueLevel E (D.LowerChainIndex 0) (fun w : D.auxiliaryPrimePlaces ↦ w.val) ⊥) ν
    (Submodule.inclusion
      ((X₀).algebraicModularFormsOfLevel_le_algebraicModularForms
        D.sourceWeightRep 1) φ) hz γ hγ

end TauCeti.OneSidedBound.AdmissibleData
