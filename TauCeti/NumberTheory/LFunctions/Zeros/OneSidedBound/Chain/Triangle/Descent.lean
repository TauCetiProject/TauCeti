/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Lift
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Step
import TauCeti.NumberTheory.ModularForms.ThetaLift.PointDatum.Action
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar.Unimodular
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus

/-!
# The transposed lifts (descents) of the triangles of the theta chain

For each step `(i, n) → (i, n + 1)` of a triangle `z` of the theta chain, `triangleLift` lifts
forms of type `T.e z i n` to forms of type `T.e z i (n + 1)` using `triangleKernel` and
`triangleDatum`. This file defines the **transposed lift** (descent) `transposedTriangleLift` in the
opposite direction, from forms of the conjugate type `star (T.e z i (n + 1))` (`ConjTriangleForm`)
to forms of the conjugate type `star (T.e z i n)`, using the swapped kernel `(triangleKernel).swap`
and the same datum.

When `triangleDatum` is an arrow for the swapped kernel, `transposedTriangleLift` is given by the
theta integral against `triangleDatum` (`transposedTriangleLift_apply`). When it is an arrow both
ways, `triangleLift` and `transposedTriangleLift` are transposes of each other under integration
against the quotient measures (`integral_mul_triangleLift`).

When the splitting character `υ` has weight one and trivial tame part, the finite points of the
principal level `K(𝔪)` of the triangle modulus `𝔪 = D.triangleModulus z ξ` fix `triangleDatum`
under the pair Weil representation (`pairWeilRep_triangleDatum_of_mem_principalUnitaryLevel`): their
reductions modulo `𝔪Ô` are `1`, so they fix the point datum, and their determinants lie in the
kernel of the edge character. Consequently, `transposedTriangleLift` lands in the forms of level
`K(𝔪)` (`toRepresentation_transposedTriangleLift_of_mem_principalUnitaryLevel`,
`transposedTriangleLift_mem_formsOfTypeOfLevel`). For `z = false` and `i = 0`, these are the
unnormalized descents along the lower chain `Y_0 → Y_1 → ⋯ → Y_m`; the normalized lower-chain
descent carries in addition the source level-index factor recorded in the attribution below, as in
`triangleLift` of `Chain/Triangle/Lift.lean`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.ConjTriangleForm`: forms of the conjugate type at a node of
  a triangle.
* `TauCeti.OneSidedBound.AdmissibleData.transposedTriangleLift`: the transposed lift from
  `(i, n + 1)` to `(i, n)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.transposedTriangleLift_of_isArrow`,
  `TauCeti.OneSidedBound.AdmissibleData.transposedTriangleLift_of_not_isArrow`,
  `TauCeti.OneSidedBound.AdmissibleData.transposedTriangleLift_apply`: evaluation of the transposed
  lift as a theta integral.
* `TauCeti.OneSidedBound.AdmissibleData.integral_mul_triangleLift`: transposition of `triangleLift`
  and `transposedTriangleLift`.
* `TauCeti.OneSidedBound.AdmissibleData.pairWeilRep_triangleDatum_of_mem_principalUnitaryLevel`:
  elements of the principal level of the triangle modulus fix `triangleDatum`.
* `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_transposedTriangleLift_of_mem_principalUnitaryLevel`,
  `TauCeti.OneSidedBound.AdmissibleData.transposedTriangleLift_mem_formsOfTypeOfLevel`: the
  transposed lift is right invariant under the principal level of the triangle modulus.

## Attribution

Adapted from `New.Data.ConjFormY`, `New.Data.transposedLiftY`, `New.Data.transposedLiftY_apply`,
`New.Data.integral_mul_liftY`, `New.Data.twistedPairWeil_datumY_of_mem_levelY` and
`New.Data.hasLevel_transposedLiftY` in `grh/src/New/UpperBound/Seesaw/SeesawIdentity.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC). There the
lifts are on the lower chain `Y_j` and carry the level-index factor `[K° : J_ϑ(Y_j)]`; here they
are the unnormalized triangle lifts of `Chain/Triangle/Lift.lean` for any triangle `z` and row `i`.
-/

public section

noncomputable section

open MeasureTheory IsDedekindDomain NumberField Ideal TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

variable [IsCMField (P.hostField (22 * D.e))]

/-- The forms of the conjugate type `star (T.e z i n)` at the node `(i, n)` of the triangle `z`,
paired against `TriangleForm W T z i n`. -/
abbrev ConjTriangleForm (W : WeilData (P.hostCMType (22 * D.e))) (T : D.TriangleTypes)
    (z : Bool) (i n : ℕ) : Type :=
  ((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (star (T.e z i n))).toSubmodule

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- **Principal-level invariance of `triangleDatum`.** If `υ` has weight one and trivial tame part,
then every `u` in the principal level of `D.triangleModulus z ξ` fixes `triangleDatum` under the
pair Weil action of `(ofFinite u, 1)`. -/
theorem pairWeilRep_triangleDatum_of_mem_principalUnitaryLevel {m : ℕ} {z : Bool} {i n : ℕ}
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {u : finiteAdelicUnitaryGroup E (D.GridIndex z 0 n)}
    (hu : u ∈ principalUnitaryLevel E (D.GridIndex z 0 n) (D.triangleModulus z ξ)) :
    W.pairWeilRep (D.gridSign z i 0 n) (D.gridSign z i 0 (n + 1))
        (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
        (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
        h₄ h₇ (adelicUnitaryGroup.ofFinite E _ u, 1) (triangleDatum W z i n ξ) =
      triangleDatum W z i n ξ := by
  classical
  have hu₀ : u ∈ integralAdelicUnitaryGroup E (D.GridIndex z 0 n) :=
    principalUnitaryLevel_le_integralAdelicUnitaryGroup E _ _ hu
  have h1 : (1 : finiteAdelicUnitaryGroup E (D.GridIndex z 0 (n + 1))) ∈
      integralAdelicUnitaryGroup E (D.GridIndex z 0 (n + 1)) :=
    one_mem _
  have hred_u : integralAdelicUnitaryReduction E _ (D.triangleRayModulus z ξ).finitePart
      ⟨u, hu₀⟩ = 1 :=
    integralAdelicUnitaryReduction_eq_one_iff.2 (by rw [D.triangleRayModulus_finitePart]; exact hu)
  have hred_1 : integralAdelicUnitaryReduction E _ (D.triangleRayModulus z ξ).finitePart
      ⟨1, h1⟩ = 1 :=
    map_one _
  have hact := W.pairWeilRep_ofFinite_modDatum_pointDatum
    (s := D.gridSign z i 0 n) (s' := D.gridSign z i 0 (n + 1))
    (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
    (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
    h₄ h₇ (D.isConjFree_triangleRayModulus z ξ) hu₀ h1
    (ThetaLift.GridIndex.castSucc z _ _ 0 n) (by rw [hred_u, hred_1]; simp)
    (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)))
  rw [map_one] at hact
  refine hact.trans ?_
  -- The pair character at `(ofFinite u, 1)` evaluates the second edge character on
  -- `det (ofFinite u)`, which is `1` because `u` lies in the principal level of `triangleModulus`.
  set S : Finset (HeightOneSpectrum (𝓞 E)) := D.auxiliaryPrimePlaces ∪ (bif z then 1 else ξ).modulus
  have hwt := D.hasWeightTamePart_gridChar ξ hυ (!z) (n + i)
    (Fintype.card (D.GridIndex z 0 (n + 1))) (S := S) Finset.subset_union_left (by
      cases z <;> simp [S])
  have hS : ∀ v : S, D.gridTamePart ξ (!z) (n + i) S v ≠ 1 →
      D.triangleModulus z ξ ≤ v.val.asIdeal := fun v _ ↦ by
    have hv : v.val ∈ (D.triangleRayModulus z ξ).support :=
      (D.mem_support_triangleRayModulus_iff z ξ v.val).2 (Finset.mem_union.1 v.property)
    exact Ideal.le_of_dvd (by simpa [D.triangleRayModulus_finitePart] using
      (Modulus.mem_support_iff _ _).1 hv)
  have hchar : D.gridChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1)))
      (adelicUnitaryGroup.det E (D.gridSign z i 0 n) (adelicUnitaryGroup.ofFinite E _ u)) = 1 :=
    hwt.apply_det_ofFinite_eq_one_of_mem_principalUnitaryLevel (D.gridSign z i 0 n) hS hu
  have hpair : WeilData.pairCharacter (D.gridSign z i 0 n) (D.gridSign z i 0 (n + 1))
      (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
      (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
      (adelicUnitaryGroup.ofFinite E _ u, 1) = 1 := by
    apply Units.ext
    simp only [WeilData.pairCharacter_apply, Units.val_inv_eq_inv_val, Units.val_one, map_one,
      one_mul, inv_eq_one, gridAutChar_def, circleNormOneAutomorphicCharacter_apply, hchar]
  rw [hpair, Units.val_one, one_smul]

variable (T : D.TriangleTypes)

/-- **The transposed lift (descent) of the triangle**, from conjugate forms at `(i, n + 1)` to
conjugate forms at `(i, n)`: the `arrowLift` of the swapped theta kernel `(triangleKernel).swap`
with the same datum `triangleDatum`, integrated against `triangleMeasure` at `(i, n + 1)`. It is
`IsArrow.formLift` when `triangleDatum` is an arrow for the swapped kernel
(`transposedTriangleLift_of_isArrow`), and `0` otherwise. -/
def transposedTriangleLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :
    ConjTriangleForm W T z i (n + 1) →ₗ[ℂ] ConjTriangleForm W T z i n :=
  (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.arrowLift (triangleMeasure W T z i (n + 1))
    (T.μ z i (n + 1)) (T.μ z i n) (star (T.e z i (n + 1))) (star (T.e z i n))
    (triangleDatum W z i n ξ)

/-- If the datum of the triangle is an arrow for the swapped kernel, the transposed lift is
`IsArrow.formLift` by it. -/
@[simp]
theorem transposedTriangleLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z i n)
      (star (T.e z i (n + 1))) (star (T.e z i n)) (triangleDatum W z i n ξ)) :
    transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum of the triangle is not an arrow for the swapped kernel, the transposed lift is
`0`. -/
@[simp]
theorem transposedTriangleLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_arr : ¬(triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z i n)
      (star (T.e z i (n + 1))) (star (T.e z i n)) (triangleDatum W z i n ξ)) :
    transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- **The descent as a theta integral.** When `triangleDatum` is an arrow for the swapped kernel,
evaluating `transposedTriangleLift` on a conjugate form `F` at `(i, n + 1)` integrates `F` against
the theta kernel of `triangleDatum` over the quotient measure at `(i, n + 1)`. -/
theorem transposedTriangleLift_apply {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z i n)
      (star (T.e z i (n + 1))) (star (T.e z i n)) (triangleDatum W z i n ξ))
    (F : ConjTriangleForm W T z i (n + 1))
    (g : adelicUnitaryGroup E (D.gridSign z i 0 n)) :
    (transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ F).val g =
      ∫ h, θ (W.pairWeilRep (D.gridSign z i 0 n) (D.gridSign z i 0 (n + 1))
          (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
          (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _))
          h₄ h₇ (g, h) (triangleDatum W z i n ξ)) * F.val h ∂triangleMeasure W T z i (n + 1) := by
  rw [transposedTriangleLift_of_isArrow h₄ h₇ W T h_arr, h_arr.coe_formLift,
    FramedHermitianSpace.ThetaKernel.lift_def]
  simp only [FramedHermitianSpace.ThetaKernel.swap_theta,
    FramedHermitianSpace.ThetaKernel.swap_omega_apply, triangleKernel,
    WeilData.pairThetaKernel_theta, WeilData.pairThetaKernel_omega]

/-- **Transposition of lift and descent.** When `triangleDatum` is an arrow both ways, integrating a
conjugate form `F` at `(i, n + 1)` against `triangleLift f` equals integrating
`transposedTriangleLift F` against `f` at `(i, n)`. -/
theorem integral_mul_triangleLift {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_up : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ))
    (h_down : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
      (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z i n)
      (star (T.e z i (n + 1))) (star (T.e z i n)) (triangleDatum W z i n ξ))
    (F : ConjTriangleForm W T z i (n + 1)) (f : TriangleForm W T z i n) :
    ∫ h, F.val h * (triangleLift h₄ h₇ W T z i n υ ξ hχ hθ f).val h
        ∂triangleMeasure W T z i (n + 1) =
      ∫ g, (transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ F).val g * f.val g
        ∂triangleMeasure W T z i n := by
  rw [triangleLift_of_isArrow h₄ h₇ W T h_up, transposedTriangleLift_of_isArrow h₄ h₇ W T h_down,
    h_up.integral_mul_formLift_swap h_down f F]
  exact integral_congr_ae (.of_forall fun g ↦ mul_comm _ _)

/-- **Right invariance of the descent under the principal level.** If `υ` has weight one and trivial
tame part, then every `u` in the principal level of `D.triangleModulus z ξ` fixes
`transposedTriangleLift F`. -/
theorem toRepresentation_transposedTriangleLift_of_mem_principalUnitaryLevel {m : ℕ} {z : Bool}
    {i n : ℕ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {u : finiteAdelicUnitaryGroup E (D.GridIndex z 0 n)}
    (hu : u ∈ principalUnitaryLevel E (D.GridIndex z 0 n) (D.triangleModulus z ξ))
    (F : ConjTriangleForm W T z i (n + 1)) :
    ((D.gridSpace W i z 0 n).formsOfType (T.μ z i n) (star (T.e z i n))).toRepresentation u
        (transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ F) =
      transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ F := by
  by_cases h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).swap.IsArrow
    (triangleMeasure W T z i (n + 1)) (T.μ z i (n + 1)) (T.μ z i n)
    (star (T.e z i (n + 1))) (star (T.e z i n)) (triangleDatum W z i n ξ)
  swap
  · simp [transposedTriangleLift_of_not_isArrow h₄ h₇ W T h_arr]
  rw [transposedTriangleLift_of_isArrow h₄ h₇ W T h_arr]
  have h := h_arr.toRepresentation_formLift_of_eq_smul h_arr 1 u 1 (by
    simp only [FramedHermitianSpace.ThetaKernel.swap_omega_apply, map_one, one_smul,
      triangleKernel, WeilData.pairThetaKernel_omega]
    exact pairWeilRep_triangleDatum_of_mem_principalUnitaryLevel h₄ h₇ W (i := i) (hχ := hχ)
      hυ hu) F
  simpa using h

/-- The transposed lift lands in the forms of conjugate type and level
`principalUnitaryLevel E (D.GridIndex z 0 n) (D.triangleModulus z ξ)`. -/
theorem transposedTriangleLift_mem_formsOfTypeOfLevel {m : ℕ} {z : Bool} {i n : ℕ}
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (F : ConjTriangleForm W T z i (n + 1)) :
    (transposedTriangleLift h₄ h₇ W T z i n υ ξ hχ hθ F).val ∈
      (D.gridSpace W i z 0 n).formsOfTypeOfLevel (T.μ z i n) (star (T.e z i n))
        (principalUnitaryLevel E (D.GridIndex z 0 n) (D.triangleModulus z ξ)) :=
  (FramedHermitianSpace.val_mem_formsOfTypeOfLevel_iff _ _).2 fun _ hu ↦
    toRepresentation_transposedTriangleLift_of_mem_principalUnitaryLevel h₄ h₇ W T hυ hu F

end TauCeti.OneSidedBound.AdmissibleData
