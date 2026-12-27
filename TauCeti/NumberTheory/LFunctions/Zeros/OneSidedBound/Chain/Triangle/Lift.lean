/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.PolynomialVector
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Forms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Modulus
public import TauCeti.NumberTheory.ModularForms.ThetaLift.PointDatum.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.OrbitCutoff
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FiniteVolume
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Arrow
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange

/-!
# The lifts of the triangles of the theta chain

Along the row `i` of the triangle `z`, the forms at the node `(i, n)` are lifted to the node
`(i, n + 1)` by a theta kernel (`triangleLift`): the lift `ThetaKernel.arrowLift` of forms of the
types `T.e z i n` and `T.e z i (n + 1)`, with

* the measure `triangleMeasure`: the cutoff measure of `Γ \ G` for the rational points of the
  source space and the product Haar measure of `T.μ z i n` on the infinite group;
* the kernel `triangleKernel`: the pair theta kernel `W.pairThetaKernel` of the edge characters
  `gridChar υ ξ (!z) (n + i)` at the ranks of the two nodes, read as automorphic characters of
  `U(1)` (`gridAutChar`), for a lattice invariant functional `θ`;
* the datum `triangleDatum`: the datum modulo the triangle modulus (`triangleRayModulus`) whose
  finite part is the point datum of the embedding `ThetaLift.GridIndex.castSucc` of the node
  `(0, n)` into `(0, n + 1)` and whose real part is the polynomial vector of the harmonic
  `gridHarmonic`.

The lift is the lift of forms `IsArrow.formLift` when the datum is an arrow for these types
(`triangleLift_of_isArrow`), and `0` otherwise; this file does not show that it is an arrow.

The section `HostInstances` provides instances over the host field `E = P.hostField (22 e)`
directly, since searching for them through the generic instances exceeds the default size bound.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.gridAutChar`: the edge character as an automorphic
  character.
* `TauCeti.OneSidedBound.AdmissibleData.triangleMeasure`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleDatum`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleKernel`: the measure, datum and kernel of a lift.
* `TauCeti.OneSidedBound.AdmissibleData.triangleLift`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleDatumLift`: the lift of the triangle, for the point
  datum and for an arbitrary finite datum modulo the triangle modulus.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.triangleLift_of_isArrow`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleLift_of_not_isArrow`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleDatumLift_of_isArrow`,
  `TauCeti.OneSidedBound.AdmissibleData.triangleDatumLift_of_not_isArrow`: for an arrow, the lift
  is `IsArrow.formLift`, and otherwise it is `0`.
* `TauCeti.OneSidedBound.AdmissibleData.triangleLift_eq_triangleDatumLift`: `triangleLift` is
  `triangleDatumLift` at `ThetaLift.pointDatum`.

## Provenance

Adapted from `New.Data.triangleLift`, `New.Data.triangleDatumLift` and `New.Data.triangleKernel` in
`src/New/Determinant/Chain/TriangleLifts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open MeasureTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Ideal
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

variable [IsCMField (P.hostField (22 * D.e))]

section HostInstances

variable {D}

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Short-circuit for instance search, whose problems over the host field exceed the default
size bound. -/
instance instOpensMeasurableSpaceAdelicUnitaryGroupHost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℤˣ) : OpensMeasurableSpace (adelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

omit [IsCMField (P.hostField (22 * D.e))] in
/-- Short-circuit for instance search over the host field. -/
instance instMeasurableMul₂AdelicUnitaryGroupHost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ι → ℤˣ) : MeasurableMul₂ (adelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-- Short-circuit for instance search over the host field. -/
instance instHasOrbitCutoffRationalPointsHost {ι : Type*} [Fintype ι] [DecidableEq ι]
    {t : ι → ℤˣ} (T : FramedHermitianSpace (P.hostField (22 * D.e)) t) :
    HasOrbitCutoff (Measure.count : Measure T.rationalPoints)
      (adelicUnitaryGroup (P.hostField (22 * D.e)) t) :=
  FramedHermitianSpace.hasOrbitCutoff_rationalPoints T

/-- Short-circuit for instance search over the host field. -/
instance instIsFiniteMeasureCutoffMeasureHost {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℤˣ} (V : FramedHermitianSpace (P.hostField (22 * D.e)) s)
    (μ : Measure (adelicUnitaryGroup (P.hostField (22 * D.e)) s)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] : IsFiniteMeasure (V.rationalPoints.cutoffMeasure μ) :=
  FramedHermitianSpace.isFiniteMeasure_cutoffMeasure_rationalPoints V μ

end HostInstances

/-- The edge character `gridChar` read as an automorphic character of `U(1)`, given that it is
trivial on the principal norm-one ideles. -/
def gridAutChar {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool)
    (l r : ℕ) (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ c l r x = 1) :
    normOneAutomorphicCharacters E :=
  circleNormOneAutomorphicCharacter (D.gridChar υ ξ c l r) h

/-- Unfolding lemma for `gridAutChar`. -/
theorem gridAutChar_def {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (c : Bool) (l r : ℕ) (h : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ c l r x = 1) :
    D.gridAutChar υ ξ c l r h = circleNormOneAutomorphicCharacter (D.gridChar υ ξ c l r) h :=
  (rfl)

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- The quotient measure at the node `(i, n)` of the triangle `z`: the cutoff measure of
`Γ \ G` for the rational points of `gridSpace i z 0 n` and the product Haar measure `prodHaar`
of the measure `T.μ z i n` on the infinite group. It is finite
(`isFiniteMeasure_cutoffMeasure_rationalPoints`). -/
abbrev triangleMeasure (z : Bool) (i n : ℕ) :
    Measure (adelicUnitaryGroup E (D.gridSign z i 0 n)) :=
  (D.gridSpace W i z 0 n).rationalPoints.cutoffMeasure
    (adelicUnitaryGroup.prodHaar E _ (T.μ z i n))

/-- The datum of the lift of the triangle from the node `(i, n)` to `(i, n + 1)` of the triangle
`z`, for the twist `ξ`: the datum modulo the triangle modulus whose finite part is the point datum
of `ThetaLift.GridIndex.castSucc` and whose real part is the polynomial vector of `gridHarmonic`.
-/
abbrev triangleDatum {m : ℕ} (z : Bool) (i n : ℕ) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) :=
  W.modDatum (D.isConjFree_triangleRayModulus z ξ)
    (ThetaLift.pointDatum _ (ThetaLift.GridIndex.castSucc z _ _ 0 n))
    (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1)))

/-- The theta kernel of the lift of the triangle from the node `(i, n)` to `(i, n + 1)` of the
triangle `z`: the pair kernel of the characters `gridChar υ ξ (!z) (n + i)` at the ranks of the two
nodes, for a lattice invariant functional `θ`. -/
abbrev triangleKernel {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :=
  W.pairThetaKernel (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 n)) (hχ _))
    (D.gridAutChar υ ξ (!z) (n + i) (Fintype.card (D.GridIndex z 0 (n + 1))) (hχ _)) h₄ h₇ hθ

/-- **The lift of the triangle** from the node `(i, n)` to `(i, n + 1)` of the triangle `z`, for the
twist `ξ`, the splitting character `υ` and a lattice invariant functional `θ` of the pair: the lift
`arrowLift` by the kernel `triangleKernel` of the datum `triangleDatum`, with the quotient measure
`triangleMeasure` on the source. It is `IsArrow.formLift` when the datum is an arrow for these
types (`triangleLift_of_isArrow`), and `0` otherwise. -/
def triangleLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :
    TriangleForm W T z i n →ₗ[ℂ] TriangleForm W T z i (n + 1) :=
  (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).arrowLift (triangleMeasure W T z i n)
    (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)

/-- If the datum of the triangle is an arrow, the lift of the triangle is the lift of forms
`IsArrow.formLift` by it. -/
@[simp]
theorem triangleLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)) :
    triangleLift h₄ h₇ W T z i n υ ξ hχ hθ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum of the triangle is not an arrow, the lift of the triangle is `0`. -/
@[simp]
theorem triangleLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    (h_arr : ¬(triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)) :
    triangleLift h₄ h₇ W T z i n υ ξ hχ hθ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- **The lift of the triangle with an arbitrary finite datum `Ψ`** from the node `(i, n)` to
`(i, n + 1)` of the triangle `z`, modulo the triangle ray modulus. When `Ψ` is the point datum
`ThetaLift.pointDatum`, this is `triangleLift` (`triangleLift_eq_triangleDatumLift`). -/
def triangleDatumLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ)
    (Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ) :
    TriangleForm W T z i n →ₗ[ℂ] TriangleForm W T z i (n + 1) :=
  (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).arrowLift (triangleMeasure W T z i n)
    (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
    (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
      (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))

/-- If the datum is an arrow, `triangleDatumLift` is `IsArrow.formLift`. -/
@[simp]
theorem triangleDatumLift_of_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
        (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))) :
    triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ Ψ = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- If the datum is not an arrow, `triangleDatumLift` is `0`. -/
@[simp]
theorem triangleDatumLift_of_not_isArrow {m : ℕ} {z : Bool} {i n : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ}
    {Ψ : (D.GridIndex z 0 (n + 1) × D.GridIndex z 0 n →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.triangleRayModulus z ξ).finitePart) → ℂ}
    (h_arr : ¬(triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1))
      (W.modDatum (D.isConjFree_triangleRayModulus z ξ) Ψ
        (Fock.polyVector _ (D.gridHarmonic i false (!z) (n + i) z 0 n 0 (n + 1))))) :
    triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ Ψ = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- `triangleLift` is `triangleDatumLift` at the point datum `ThetaLift.pointDatum`. -/
theorem triangleLift_eq_triangleDatumLift {m : ℕ} (z : Bool) (i n : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ (!z) (n + i) r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign z i 0 (n + 1)) (D.gridSign z i 0 n)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W i z 0 n).hom (D.gridSpace W i z 0 (n + 1))).rationalVectors θ) :
    triangleLift h₄ h₇ W T z i n υ ξ hχ hθ =
      triangleDatumLift h₄ h₇ W T z i n υ ξ hχ hθ
        (ThetaLift.pointDatum _ (ThetaLift.GridIndex.castSucc z _ _ 0 n)) := by
  by_cases h_arr : (triangleKernel h₄ h₇ W z i n υ ξ hχ hθ).IsArrow (triangleMeasure W T z i n)
      (T.μ z i n) (T.μ z i (n + 1)) (T.e z i n) (T.e z i (n + 1)) (triangleDatum W z i n ξ)
  · rw [triangleLift_of_isArrow _ _ _ _ h_arr, triangleDatumLift_of_isArrow _ _ _ _ h_arr]
  · rw [triangleLift_of_not_isArrow _ _ _ _ h_arr, triangleDatumLift_of_not_isArrow _ _ _ _ h_arr]

end TauCeti.OneSidedBound.AdmissibleData
