/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.PathData
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame
public import TauCeti.NumberTheory.ThetaLift.Path.Tuples
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic

/-!
# Grid forms, edge moves and path periods for admissible data

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and `2 ^ D.e` lifts,
and let `ξ` be an `m`-fold twist at level `D.p₀ * D.p₁ * D.N`. On the two grids of hermitian
spaces `Y^a_b = gridSpace W 0 false a b` and `Y'^b_a = gridSpace W 0 true a b`, this file defines
the forms at every node, the single-edge theta moves with point-mass finite data modulo the grid
modulus `𝔪 = ϖ ^ b · Q(ξ)`, their composition along monotone grid paths, and the diagonal and
path periods.

* `GridTypes` fixes a Haar measure and type kernel at every node `(z, a, b)` of the two grids,
  giving the form spaces `GridForm` and finite quotient measures `gridMeasure`;
  `GridTypes.ofPlaceHaar` supplies the product Haar measures.
* `GridThetaFunctionals` fixes normalized theta functionals and right-invariant quotient
  probability measures on every horizontal and vertical edge of the two grids;
  `nonempty_gridThetaFunctionals` constructs an instance from
  `WeilData.exists_isProbabilityMeasure_isThetaFunctional`.
* `gridLiftMove` and `gridTransposedMove` are the theta lift `(z, a, b) → (z, a + 1, b)` and
  transposed lift `(z, a, b + 1) → (z, a, b)` for a single matrix modulo `D.twistModulus ξ D.b`,
  mapped to the completed residue ring via `gridResidueEquiv` and `gridEdgeDatum`.
* `gridPathMap` composes `gridLiftMove` and `gridTransposedMove` along a monotone `GridPath`,
  respecting path concatenation (`gridPathMap_append`) and depending only on the matrices on the
  edges of the path (`gridPathMap_congr`).
* `diagonalPeriod` integrates a form on `Y^j_j` against a form on `Y'^j_j` translated by a real
  point and by `flipScalar ^ j` on the added line (`j ≤ 2 ^ D.e`), as a bilinear map; `gridPeriod`
  sums `Ψ S * diagonalPeriod ...` over the edge tuples `S` supported on a `TwoGridPath`.

## Attribution

Adapted from `New.Data.liftMove`, `New.Data.transposedMove`, `New.GridPath.formMap`,
`New.GridPath.formMap_append`, `New.GridPath.formMap_congr`, `New.Data.diagonalPeriodForm` and
`New.Data.gridPeriod` in `src/New/Determinant/AuxiliaryForms/PathData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the node
types and edge theta functionals are parameters (`GridTypes`, `GridThetaFunctionals`), the edge
moves use `ThetaKernel.arrowLift`, and the edge tuples live over `𝓞 E ⧸ D.twistModulus ξ D.b`.
-/

public section

noncomputable section

open Finset Function IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MeasureTheory
open NumberField NumberField.IsCMField TauCeti.GlobalNumberFields
open TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NNReal NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

variable [IsCMField (P.hostField (22 * D.e))]

/-! ### Principal-idele triviality of grid characters -/

/-- If `υ y = 1` at a principal norm-one idele `y`, then every grid edge character
`D.gridChar υ ξ c l r` takes the value `1` at `y`. -/
theorem gridChar_apply_eq_one_of_mem_principalSubgroup {m : ℕ} {υ : U →ₜ* Circle}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : Bool) (l r : ℕ)
    {y : normOneIdeles (maximalRealSubfield E) E}
    (hy : y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E) (hυ : υ y = 1) :
    D.gridChar υ ξ c l r y = 1 := by
  rw [gridChar_def, _root_.mul_apply, _root_.mul_apply, _root_.pow_apply,
    D.untwistedLiftChar_apply_eq_one_of_mem_principalSubgroup _ hy hυ, hυ, one_pow, mul_one,
    one_mul]
  cases c
  · rfl
  · exact (ξ.toTameCharacter ^ (l + 1)).apply_principal y hy

/-! ### Types, forms and edge theta functionals on the two grids -/

/-- **Types on the two grids**: a Haar measure `μ z a b` and a type kernel `e z a b` on the
archimedean unitary group of every node `(z, a, b)` of the two grids (offset `0`). -/
@[ext]
structure GridTypes where
  /-- The archimedean Haar measure at the node `(z, a, b)`. -/
  μ (z : Bool) (a b : ℕ) : Measure (infiniteAdelicUnitaryGroup E (D.gridSign z 0 a b))
  /-- The type kernel at the node `(z, a, b)`. -/
  e (z : Bool) (a b : ℕ) : infiniteAdelicUnitaryGroup E (D.gridSign z 0 a b) → ℂ
  /-- Each archimedean measure is a Haar measure. -/
  isHaarMeasure (z : Bool) (a b : ℕ) : (μ z a b).IsHaarMeasure

attribute [instance] GridTypes.isHaarMeasure

/-- **Types on the two grids with the product Haar measure**: `placeHaar` at every node and the
given type kernels `e`. -/
def GridTypes.ofPlaceHaar
    (e : ∀ (z : Bool) (a b : ℕ), infiniteAdelicUnitaryGroup E (D.gridSign z 0 a b) → ℂ) :
    D.GridTypes where
  μ _ _ _ := infiniteAdelicUnitaryGroup.placeHaar E _
  e := e
  isHaarMeasure _ _ _ := inferInstance

/-- The measures of `GridTypes.ofPlaceHaar` are `placeHaar`. -/
@[simp]
theorem GridTypes.ofPlaceHaar_μ
    (e : ∀ (z : Bool) (a b : ℕ), infiniteAdelicUnitaryGroup E (D.gridSign z 0 a b) → ℂ)
    (z : Bool) (a b : ℕ) :
    (GridTypes.ofPlaceHaar D e).μ z a b = infiniteAdelicUnitaryGroup.placeHaar E _ :=
  (rfl)

/-- The kernels of `GridTypes.ofPlaceHaar` are the given ones. -/
@[simp]
theorem GridTypes.ofPlaceHaar_e
    (e : ∀ (z : Bool) (a b : ℕ), infiniteAdelicUnitaryGroup E (D.gridSign z 0 a b) → ℂ)
    (z : Bool) (a b : ℕ) :
    (GridTypes.ofPlaceHaar D e).e z a b = e z a b :=
  (rfl)

/-- Normalized theta functionals and right-invariant quotient probability measures on every
horizontal edge `(z, a, b) → (z, a + 1, b)` and every vertical edge `(z, a, b) → (z, a, b + 1)`
of the two grids. -/
@[ext]
structure GridThetaFunctionals (W : WeilData (P.hostCMType (22 * D.e))) where
  /-- The quotient probability measure on the horizontal edge `(z, a, b) → (z, a + 1, b)`. -/
  horMeasure (z : Bool) (a b : ℕ) :
    Measure (((D.GridIndex z (a + 1) b × D.GridIndex z a b → InfiniteAdeleRing E) ×
        (D.GridIndex z (a + 1) b × D.GridIndex z a b → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z (a + 1) b)).rationalVectors.range)
  /-- The quotient probability measure on the vertical edge `(z, a, b) → (z, a, b + 1)`. -/
  verMeasure (z : Bool) (a b : ℕ) :
    Measure (((D.GridIndex z a (b + 1) × D.GridIndex z a b → InfiniteAdeleRing E) ×
        (D.GridIndex z a (b + 1) × D.GridIndex z a b → 𝔸ᶠ[E])) ⧸
      ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z a (b + 1))).rationalVectors.range)
  /-- The theta functional on the horizontal edge `(z, a, b) → (z, a + 1, b)`. -/
  hor (z : Bool) (a b : ℕ) :
    W.spaceOfData (pairSigns (D.gridSign z 0 (a + 1) b) (D.gridSign z 0 a b)) →L[ℂ] ℂ
  /-- The theta functional on the vertical edge `(z, a, b) → (z, a, b + 1)`. -/
  ver (z : Bool) (a b : ℕ) :
    W.spaceOfData (pairSigns (D.gridSign z 0 a (b + 1)) (D.gridSign z 0 a b)) →L[ℂ] ℂ
  /-- Each horizontal edge measure is a probability measure. -/
  isProbabilityMeasure_horMeasure (z : Bool) (a b : ℕ) : IsProbabilityMeasure (horMeasure z a b)
  /-- Each horizontal edge measure is right-invariant. -/
  isAddRightInvariant_horMeasure (z : Bool) (a b : ℕ) : (horMeasure z a b).IsAddRightInvariant
  /-- Each vertical edge measure is a probability measure. -/
  isProbabilityMeasure_verMeasure (z : Bool) (a b : ℕ) : IsProbabilityMeasure (verMeasure z a b)
  /-- Each vertical edge measure is right-invariant. -/
  isAddRightInvariant_verMeasure (z : Bool) (a b : ℕ) : (verMeasure z a b).IsAddRightInvariant
  /-- `hor` is a normalized theta functional for `horMeasure`. -/
  isThetaFunctional_hor (z : Bool) (a b : ℕ) :
    ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z (a + 1) b)).rationalVectors
      (horMeasure z a b) (hor z a b)
  /-- `ver` is a normalized theta functional for `verMeasure`. -/
  isThetaFunctional_ver (z : Bool) (a b : ℕ) :
    ReproducingModel.IsThetaFunctional
      ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z a (b + 1))).rationalVectors
      (verMeasure z a b) (ver z a b)

attribute [instance]
  GridThetaFunctionals.isProbabilityMeasure_horMeasure
  GridThetaFunctionals.isAddRightInvariant_horMeasure
  GridThetaFunctionals.isProbabilityMeasure_verMeasure
  GridThetaFunctionals.isAddRightInvariant_verMeasure

/-- Every Weil datum admits a family of normalized theta functionals on the grid edges. -/
theorem nonempty_gridThetaFunctionals (W : WeilData (P.hostCMType (22 * D.e))) :
    Nonempty (D.GridThetaFunctionals W) := by
  have hhor (z : Bool) (a b : ℕ) := W.exists_isProbabilityMeasure_isThetaFunctional
    ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z (a + 1) b))
  have hver (z : Bool) (a b : ℕ) := W.exists_isProbabilityMeasure_isThetaFunctional
    ((D.gridSpace W 0 z a b).hom (D.gridSpace W 0 z a (b + 1)))
  exact ⟨{
    horMeasure := fun z a b ↦ (hhor z a b).choose
    verMeasure := fun z a b ↦ (hver z a b).choose
    hor := fun z a b ↦ (hhor z a b).choose_spec.choose
    ver := fun z a b ↦ (hver z a b).choose_spec.choose
    isProbabilityMeasure_horMeasure := fun z a b ↦ (hhor z a b).choose_spec.choose_spec.1
    isAddRightInvariant_horMeasure := fun z a b ↦ (hhor z a b).choose_spec.choose_spec.2.1
    isProbabilityMeasure_verMeasure := fun z a b ↦ (hver z a b).choose_spec.choose_spec.1
    isAddRightInvariant_verMeasure := fun z a b ↦ (hver z a b).choose_spec.choose_spec.2.1
    isThetaFunctional_hor := fun z a b ↦ (hhor z a b).choose_spec.choose_spec.2.2
    isThetaFunctional_ver := fun z a b ↦ (hver z a b).choose_spec.choose_spec.2.2 }⟩

variable {D} (W : WeilData (P.hostCMType (22 * D.e))) (T : D.GridTypes)

/-- The forms at the node `(z, a, b)` of the two grids: the forms of type `T.e z a b` on
`D.gridSpace W 0 z a b`. -/
abbrev GridForm (z : Bool) (a b : ℕ) : Type :=
  ((D.gridSpace W 0 z a b).formsOfType (T.μ z a b) (T.e z a b)).toSubmodule

/-- The finite quotient measure at the node `(z, a, b)` of the two grids: the cutoff measure of
`Γ \ G` for the rational points of `D.gridSpace W 0 z a b` and the product Haar measure of
`T.μ z a b`. -/
abbrev gridMeasure (z : Bool) (a b : ℕ) : Measure (adelicUnitaryGroup E (D.gridSign z 0 a b)) :=
  (D.gridSpace W 0 z a b).rationalPoints.cutoffMeasure
    (adelicUnitaryGroup.prodHaar E _ (T.μ z a b))

/-! ### Edge data and single-edge moves -/

variable (D) in
/-- The ring isomorphism between the algebraic residue ring `𝓞 E ⧸ D.twistModulus ξ D.b` and the
completed residue ring `Ô ⧸ (gridRayModulus ξ) Ô`. -/
def gridResidueEquiv {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (𝓞 E) ⧸ D.twistModulus ξ D.b ≃+*
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart :=
  (quotientEquivQuotientCompletedIdeal E (D.twistModulus_ne_bot ξ D.b)).trans
    (Ideal.quotEquivOfEq (congrArg (completedIdeal E) (D.gridRayModulus_finitePart ξ).symm))

variable (D) in
/-- Unfolding lemma for `gridResidueEquiv`. -/
theorem gridResidueEquiv_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.gridResidueEquiv ξ =
      (quotientEquivQuotientCompletedIdeal E (D.twistModulus_ne_bot ξ D.b)).trans
        (Ideal.quotEquivOfEq (congrArg (completedIdeal E) (D.gridRayModulus_finitePart ξ).symm)) :=
  (rfl)

variable (D) in
/-- The point-mass finite datum modulo `gridRayModulus ξ` attached to a matrix `y` on the edge
`p → q` over `𝓞 E ⧸ D.twistModulus ξ D.b`, transferred to the grid index types via `gridNodeEquiv`
and to the completed residue ring via `gridResidueEquiv`. -/
def gridEdgeDatum {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (p q : Bool × ℕ × ℕ)
    (y : Matrix (Fin (D.gridNodeRank q)) (Fin (D.gridNodeRank p))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)) :
    (D.GridIndex q.1 q.2.1 q.2.2 × D.GridIndex p.1 p.2.1 p.2.2 →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) → ℂ := by
  classical
  exact Pi.single (fun rc ↦ D.gridResidueEquiv ξ (y (D.gridNodeEquiv q rc.1)
    (D.gridNodeEquiv p rc.2))) 1

variable (D) in
/-- Evaluation of `gridEdgeDatum`: `1` at the transferred matrix of `y` and `0` elsewhere. -/
theorem gridEdgeDatum_apply {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (p q : Bool × ℕ × ℕ)
    (y : Matrix (Fin (D.gridNodeRank q)) (Fin (D.gridNodeRank p))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b))
    (z : D.GridIndex q.1 q.2.1 q.2.2 × D.GridIndex p.1 p.2.1 p.2.2 →
      integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.gridRayModulus ξ).finitePart) :
    D.gridEdgeDatum ξ p q y z =
      open scoped Classical in
      if z = fun rc ↦ D.gridResidueEquiv ξ (y (D.gridNodeEquiv q rc.1) (D.gridNodeEquiv p rc.2))
      then 1 else 0 := by
  classical
  simp [gridEdgeDatum, Pi.single_apply]

section Moves

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))] (Θ : D.GridThetaFunctionals W)

/-- The pair theta kernel on the horizontal edge `(z, a, b) → (z, a + 1, b)` of the grid `z`. -/
abbrev gridHorKernel {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (z : Bool) (a b : ℕ) :=
  W.pairThetaKernel
    (D.gridAutChar υ ξ z a (Fintype.card (D.GridIndex z a b))
      (fun y hy ↦ D.gridChar_apply_eq_one_of_mem_principalSubgroup ξ z a _ hy (hυ y hy)))
    (D.gridAutChar υ ξ z a (Fintype.card (D.GridIndex z (a + 1) b))
      (fun y hy ↦ D.gridChar_apply_eq_one_of_mem_principalSubgroup ξ z a _ hy (hυ y hy)))
    h₄ h₇ (Θ.isThetaFunctional_hor z a b).isLatticeInvariant

/-- The pair theta kernel on the vertical edge `(z, a, b) → (z, a, b + 1)` of the grid `z`. -/
abbrev gridVerKernel {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (z : Bool) (a b : ℕ) :=
  W.pairThetaKernel
    (D.gridAutChar υ ξ (!z) b (Fintype.card (D.GridIndex z a b))
      (fun y hy ↦ D.gridChar_apply_eq_one_of_mem_principalSubgroup ξ (!z) b _ hy (hυ y hy)))
    (D.gridAutChar υ ξ (!z) b (Fintype.card (D.GridIndex z a (b + 1)))
      (fun y hy ↦ D.gridChar_apply_eq_one_of_mem_principalSubgroup ξ (!z) b _ hy (hυ y hy)))
    h₄ h₇ (Θ.isThetaFunctional_ver z a b).isLatticeInvariant

/-- The **horizontal lift move** from `(z, a, b)` to `(z, a + 1, b)` for a matrix `y` modulo
`D.twistModulus ξ D.b`: the `arrowLift` of `gridHorKernel` at the point-mass datum `gridEdgeDatum`
and the joint harmonic `D.gridHarmonic 0 true z a z a b (a + 1) b`. -/
def gridLiftMove {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {z : Bool} {a b : ℕ}
    (y : Matrix (Fin (D.gridNodeRank (z, a + 1, b))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)) :
    GridForm W T z a b →ₗ[ℂ] GridForm W T z (a + 1) b :=
  (gridHorKernel W h₄ h₇ Θ υ hυ ξ z a b).arrowLift (gridMeasure W T z a b)
    (T.μ z a b) (T.μ z (a + 1) b) (T.e z a b) (T.e z (a + 1) b)
    (W.modDatum (D.isConjFree_gridRayModulus ξ)
      (D.gridEdgeDatum ξ (z, a, b) (z, a + 1, b) y)
      (Fock.polyVector _ (D.gridHarmonic 0 true z a z a b (a + 1) b)))

/-- When the datum is an arrow, `gridLiftMove` is `IsArrow.formLift`. -/
@[simp]
theorem gridLiftMove_of_isArrow {m : ℕ} {υ : U →ₜ* Circle}
    {hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m} {z : Bool} {a b : ℕ}
    {y : Matrix (Fin (D.gridNodeRank (z, a + 1, b))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)}
    (h_arr : (gridHorKernel W h₄ h₇ Θ υ hυ ξ z a b).IsArrow (gridMeasure W T z a b)
      (T.μ z a b) (T.μ z (a + 1) b) (T.e z a b) (T.e z (a + 1) b)
      (W.modDatum (D.isConjFree_gridRayModulus ξ)
        (D.gridEdgeDatum ξ (z, a, b) (z, a + 1, b) y)
        (Fock.polyVector _ (D.gridHarmonic 0 true z a z a b (a + 1) b)))) :
    gridLiftMove W T h₄ h₇ Θ υ hυ ξ y = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- When the datum is not an arrow, `gridLiftMove` is `0`. -/
@[simp]
theorem gridLiftMove_of_not_isArrow {m : ℕ} {υ : U →ₜ* Circle}
    {hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m} {z : Bool} {a b : ℕ}
    {y : Matrix (Fin (D.gridNodeRank (z, a + 1, b))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)}
    (h_arr : ¬(gridHorKernel W h₄ h₇ Θ υ hυ ξ z a b).IsArrow (gridMeasure W T z a b)
      (T.μ z a b) (T.μ z (a + 1) b) (T.e z a b) (T.e z (a + 1) b)
      (W.modDatum (D.isConjFree_gridRayModulus ξ)
        (D.gridEdgeDatum ξ (z, a, b) (z, a + 1, b) y)
        (Fock.polyVector _ (D.gridHarmonic 0 true z a z a b (a + 1) b)))) :
    gridLiftMove W T h₄ h₇ Θ υ hυ ξ y = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-- The **vertical transposed move** from `(z, a, b + 1)` to `(z, a, b)` for a matrix `y` modulo
`D.twistModulus ξ D.b`: the `arrowLift` of `(gridVerKernel ...).swap` at the point-mass datum
`gridEdgeDatum` and the joint harmonic `D.gridHarmonic 0 false (!z) b z a b a (b + 1)`. -/
def gridTransposedMove {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {z : Bool} {a b : ℕ}
    (y : Matrix (Fin (D.gridNodeRank (z, a, b + 1))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)) :
    GridForm W T z a (b + 1) →ₗ[ℂ] GridForm W T z a b :=
  (gridVerKernel W h₄ h₇ Θ υ hυ ξ z a b).swap.arrowLift (gridMeasure W T z a (b + 1))
    (T.μ z a (b + 1)) (T.μ z a b) (T.e z a (b + 1)) (T.e z a b)
    (W.modDatum (D.isConjFree_gridRayModulus ξ)
      (D.gridEdgeDatum ξ (z, a, b) (z, a, b + 1) y)
      (Fock.polyVector _ (D.gridHarmonic 0 false (!z) b z a b a (b + 1))))

/-- When the datum is an arrow, `gridTransposedMove` is `IsArrow.formLift`. -/
@[simp]
theorem gridTransposedMove_of_isArrow {m : ℕ} {υ : U →ₜ* Circle}
    {hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m} {z : Bool} {a b : ℕ}
    {y : Matrix (Fin (D.gridNodeRank (z, a, b + 1))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)}
    (h_arr : (gridVerKernel W h₄ h₇ Θ υ hυ ξ z a b).swap.IsArrow (gridMeasure W T z a (b + 1))
      (T.μ z a (b + 1)) (T.μ z a b) (T.e z a (b + 1)) (T.e z a b)
      (W.modDatum (D.isConjFree_gridRayModulus ξ)
        (D.gridEdgeDatum ξ (z, a, b) (z, a, b + 1) y)
        (Fock.polyVector _ (D.gridHarmonic 0 false (!z) b z a b a (b + 1))))) :
    gridTransposedMove W T h₄ h₇ Θ υ hυ ξ y = h_arr.formLift :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_isArrow h_arr

/-- When the datum is not an arrow, `gridTransposedMove` is `0`. -/
@[simp]
theorem gridTransposedMove_of_not_isArrow {m : ℕ} {υ : U →ₜ* Circle}
    {hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m} {z : Bool} {a b : ℕ}
    {y : Matrix (Fin (D.gridNodeRank (z, a, b + 1))) (Fin (D.gridNodeRank (z, a, b)))
      ((𝓞 E) ⧸ D.twistModulus ξ D.b)}
    (h_arr : ¬(gridVerKernel W h₄ h₇ Θ υ hυ ξ z a b).swap.IsArrow (gridMeasure W T z a (b + 1))
      (T.μ z a (b + 1)) (T.μ z a b) (T.e z a (b + 1)) (T.e z a b)
      (W.modDatum (D.isConjFree_gridRayModulus ξ)
        (D.gridEdgeDatum ξ (z, a, b) (z, a, b + 1) y)
        (Fock.polyVector _ (D.gridHarmonic 0 false (!z) b z a b a (b + 1))))) :
    gridTransposedMove W T h₄ h₇ Θ υ hυ ξ y = 0 :=
  FramedHermitianSpace.ThetaKernel.arrowLift_of_not_isArrow h_arr

/-! ### Path maps along monotone grid paths -/

/-- The composite of the edge moves along a monotone path `p` in the grid `z`, using the matrices
of the edge tuple `S`: a transposed lift at each step `down` and a lift at each step `right`. -/
def gridPathMap {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (S : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank) (z : Bool)
    {a₀ b₀ a b : ℕ} (p : GridPath a₀ b₀ a b) :
    GridForm W T z a₀ b₀ →ₗ[ℂ] GridForm W T z a b :=
  GridPath.rec (motive := fun a b _ ↦ GridForm W T z a₀ b₀ →ₗ[ℂ] GridForm W T z a b)
    LinearMap.id
    (fun {a b} _ ih ↦ gridTransposedMove W T h₄ h₇ Θ υ hυ ξ (S ((z, a, b), (z, a, b + 1))) ∘ₗ ih)
    (fun {a b} _ ih ↦ gridLiftMove W T h₄ h₇ Θ υ hυ ξ (S ((z, a, b), (z, a + 1, b))) ∘ₗ ih)
    p

/-- The empty path acts by the identity on forms. -/
@[simp]
theorem gridPathMap_nil {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (S : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank) (z : Bool)
    (a₀ b₀ : ℕ) :
    gridPathMap W T h₄ h₇ Θ υ hυ ξ S z (.nil : GridPath a₀ b₀ a₀ b₀) = LinearMap.id :=
  (rfl)

/-- A step down applies `gridTransposedMove` on the new vertical edge. -/
@[simp]
theorem gridPathMap_down {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (S : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank) (z : Bool)
    {a₀ b₀ a b : ℕ} (p : GridPath a₀ b₀ a (b + 1)) :
    gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p.down =
      gridTransposedMove W T h₄ h₇ Θ υ hυ ξ (S ((z, a, b), (z, a, b + 1))) ∘ₗ
        gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p :=
  (rfl)

/-- A step right applies `gridLiftMove` on the new horizontal edge. -/
@[simp]
theorem gridPathMap_right {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (S : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank) (z : Bool)
    {a₀ b₀ a b : ℕ} (p : GridPath a₀ b₀ a b) :
    gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p.right =
      gridLiftMove W T h₄ h₇ Θ υ hυ ξ (S ((z, a, b), (z, a + 1, b))) ∘ₗ
        gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p :=
  (rfl)

/-- The map along a concatenation of two grid paths is the composite of their maps. -/
theorem gridPathMap_append {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (S : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank) (z : Bool)
    {a₀ b₀ a b a' b' : ℕ} (p : GridPath a₀ b₀ a b) (q : GridPath a b a' b') :
    gridPathMap W T h₄ h₇ Θ υ hυ ξ S z (p.append q) =
      gridPathMap W T h₄ h₇ Θ υ hυ ξ S z q ∘ₗ gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p := by
  induction q with
  | nil => simp only [GridPath.append_nil, gridPathMap_nil, LinearMap.id_comp]
  | down q ih => simp only [GridPath.append_down, gridPathMap_down, ih, LinearMap.comp_assoc]
  | right q ih => simp only [GridPath.append_right, gridPathMap_right, ih, LinearMap.comp_assoc]

/-- The map along a grid path depends only on the matrices of `S` on the edges of the path. -/
theorem gridPathMap_congr {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {S S' : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank} {z : Bool}
    {a₀ b₀ a b : ℕ} (p : GridPath a₀ b₀ a b)
    (hS : ∀ e ∈ p.edges, S ((z, e.1), (z, e.2)) = S' ((z, e.1), (z, e.2))) :
    gridPathMap W T h₄ h₇ Θ υ hυ ξ S z p = gridPathMap W T h₄ h₇ Θ υ hυ ξ S' z p := by
  induction p with
  | nil => rfl
  | down p ih =>
    simp only [GridPath.edges_down, Finset.forall_mem_insert] at hS
    rw [gridPathMap_down, gridPathMap_down, hS.1, ih hS.2]
  | right p ih =>
    simp only [GridPath.edges_right, Finset.forall_mem_insert] at hS
    rw [gridPathMap_right, gridPathMap_right, hS.1, ih hS.2]

end Moves

/-! ### Diagonal periods and path periods -/

/-- The embedding `G(Y^j_j) → G(Y'^j_j)` sending `x` to `x ⊕ f ^ j` along `gridDiagEquiv`, where
`f = W.flipScalar Unit (D.gridRayModulus ξ)` is the flip scalar on the added line. -/
private def diagEmbed {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (x : adelicUnitaryGroup E (D.gridSign false 0 j j)) :
    adelicUnitaryGroup E (D.gridSign true 0 j j) :=
  adelicUnitaryGroup.reindexEquivOfEq E (D.gridDiagEquiv hj)
    (((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm)
    (adelicUnitaryGroup.sumHom E _ _
      (x, adelicUnitaryGroup.ofFinite E _ (W.flipScalar Unit (D.gridRayModulus ξ) ^ j)))

/-- The diagonal embedding `diagEmbed` is continuous. -/
private theorem continuous_diagEmbed {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) : Continuous (diagEmbed W ξ hj) := by
  let f : adelicUnitaryGroup E (D.gridSign false 0 j j) →
      adelicUnitaryGroup E (Sum.elim (D.gridSign false 0 j j) (fun _ : Unit ↦ (-1 : ℤˣ) ^ j)) :=
    fun x ↦ adelicUnitaryGroup.sumHom E _ _
      (x, adelicUnitaryGroup.ofFinite E _ (W.flipScalar Unit (D.gridRayModulus ξ) ^ j))
  have hf : Continuous (fun x ↦ (f x).val) :=
    continuous_subtypeVal.comp <|
      adelicUnitaryGroup.continuous_sumHom.comp (continuous_id.prodMk continuous_const)
  rw [continuous_induced_rng]
  have hcoe : Subtype.val ∘ diagEmbed W ξ hj = fun x ↦
      ((D.gridDiagEquiv hj).reindexGL _ (f x).val.1,
        (D.gridDiagEquiv hj).reindexGL _ (f x).val.2) := by
    funext x
    exact adelicUnitaryGroup.coe_reindexEquivOfEq ..
  rw [hcoe]
  exact ((D.gridDiagEquiv hj).continuous_reindexGL.comp (continuous_fst.comp hf)).prodMk
    ((D.gridDiagEquiv hj).continuous_reindexGL.comp (continuous_snd.comp hf))

/-- The integrand of the diagonal period of two forms is integrable over `gridMeasure`. -/
private theorem integrable_diagonalPeriod {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 j j))
    (y' : GridForm W T false j j) (φ : GridForm W T true j j) :
    Integrable (fun x : adelicUnitaryGroup E (D.gridSign false 0 j j) ↦
      y'.val x * φ.val (diagEmbed W ξ hj x * adelicUnitaryGroup.ofInfinite E _ g))
      (gridMeasure W T false j j) := by
  have hcont : Continuous (fun x : adelicUnitaryGroup E (D.gridSign false 0 j j) ↦
      y'.val x * φ.val (diagEmbed W ξ hj x * adelicUnitaryGroup.ofInfinite E _ g)) :=
    y'.val.continuous.mul <| φ.val.continuous.comp <|
      (continuous_diagEmbed W ξ hj).mul continuous_const
  refine Integrable.of_bound hcont.aestronglyMeasurable (‖y'.val.val‖ * ‖φ.val.val‖)
    (.of_forall fun x ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul (y'.val.val.norm_coe_le_norm x) (φ.val.val.norm_coe_le_norm _)
    (norm_nonneg _) (norm_nonneg _)

/-- **The diagonal period** of a form `y'` on `Y^j_j` and a form `φ` on `Y'^j_j` (`j ≤ 2 ^ D.e`) at
a real point `g` of `U(Y'^j_j)`: the integral over `[U(Y^j_j)]` of `y'(x)` against `φ` evaluated at
`(x ⊕ f ^ j) * g`, where `f = W.flipScalar Unit (D.gridRayModulus ξ)`. -/
def diagonalPeriod {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {j : ℕ} (hj : j ≤ 2 ^ D.e)
    (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 j j)) :
    GridForm W T false j j →ₗ[ℂ] GridForm W T true j j →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun y' φ ↦ ∫ x, y'.val x * φ.val (diagEmbed W ξ hj x * adelicUnitaryGroup.ofInfinite E _ g)
      ∂(gridMeasure W T false j j))
    (fun y₁ y₂ φ ↦ by
      simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, add_mul]
      exact integral_add (integrable_diagonalPeriod W T ξ hj g y₁ φ)
        (integrable_diagonalPeriod W T ξ hj g y₂ φ))
    (fun c y' φ ↦ by
      simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
        integral_const_mul])
    (fun y' φ₁ φ₂ ↦ by
      simp only [Submodule.coe_add, FunLike.coe_add, Pi.add_apply, mul_add]
      exact integral_add (integrable_diagonalPeriod W T ξ hj g y' φ₁)
        (integrable_diagonalPeriod W T ξ hj g y' φ₂))
    (fun c y' φ ↦ by
      simp only [Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ c, integral_const_mul])

/-- Unfolding lemma for `diagonalPeriod`. -/
theorem diagonalPeriod_apply {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {j : ℕ}
    (hj : j ≤ 2 ^ D.e) (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 j j))
    (y' : GridForm W T false j j) (φ : GridForm W T true j j) :
    diagonalPeriod W T ξ hj g y' φ =
      ∫ x, y'.val x *
        φ.val (adelicUnitaryGroup.reindexEquivOfEq E (D.gridDiagEquiv hj)
          (((D.gridDiagEquiv hj).comp_symm_eq _ _).2 (D.gridSign_comp_gridDiagEquiv hj).symm)
          (adelicUnitaryGroup.sumHom E _ _
            (x, adelicUnitaryGroup.ofFinite E _ (W.flipScalar Unit (D.gridRayModulus ξ) ^ j))) *
          adelicUnitaryGroup.ofInfinite E _ g)
        ∂(gridMeasure W T false j j) :=
  (rfl)

section PathPeriod

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))] (Θ : D.GridThetaFunctionals W)

/-- **The period on a two-grid path** `Γ` of a function `Ψ` of edge tuples modulo
`D.twistModulus ξ D.b`, at a real point `g` of `U(Y'^l_l)` (`l = Γ.diagonalIndex`), as a bilinear
form on forms `y'` on `Y^0_m` and `φ` on `Y'^m_0`: the sum over the edge tuples `S` supported on
`Γ.edges` of `Ψ S` times the diagonal period of the images of `y'` and `φ` along the two halves of
`Γ`. -/
def gridPeriod {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (Γ : TwoGridPath (2 ^ D.e)) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    [Finite ((𝓞 E) ⧸ D.twistModulus ξ D.b)]
    (Ψ : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ)
    (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 Γ.diagonalIndex Γ.diagonalIndex)) :
    GridForm W T false 0 (2 ^ D.e) →ₗ[ℂ] GridForm W T true 0 (2 ^ D.e) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ
    (fun y' φ ↦
      ∑ S ∈ ThetaLift.tuplesOn ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank Prod.fst Prod.snd
          Γ.edges,
        Ψ S * diagonalPeriod W T ξ Γ.diagonalIndex_le g
          (gridPathMap W T h₄ h₇ Θ υ hυ ξ S false (Γ.half false) y')
          (gridPathMap W T h₄ h₇ Θ υ hυ ξ S true (Γ.half true) φ))
    (fun y₁ y₂ φ ↦ by
      simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c y' φ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm _ c, Finset.mul_sum])
    (fun y' φ₁ φ₂ ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib])
    (fun c y' φ ↦ by
      simp only [map_smul, smul_eq_mul, mul_left_comm _ c, Finset.mul_sum])

/-- Value of `gridPeriod` on a pair of forms `(y', φ)`. -/
theorem gridPeriod_apply {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (Γ : TwoGridPath (2 ^ D.e)) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    [Finite ((𝓞 E) ⧸ D.twistModulus ξ D.b)]
    (Ψ : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ)
    (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 Γ.diagonalIndex Γ.diagonalIndex))
    (y' : GridForm W T false 0 (2 ^ D.e)) (φ : GridForm W T true 0 (2 ^ D.e)) :
    gridPeriod W T h₄ h₇ Θ υ hυ Γ ξ Ψ g y' φ =
      ∑ S ∈ ThetaLift.tuplesOn ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank Prod.fst Prod.snd
          Γ.edges,
        Ψ S * diagonalPeriod W T ξ Γ.diagonalIndex_le g
          (gridPathMap W T h₄ h₇ Θ υ hυ ξ S false (Γ.half false) y')
          (gridPathMap W T h₄ h₇ Θ υ hυ ξ S true (Γ.half true) φ) :=
  (rfl)

/-- `gridPeriod` depends on `Ψ` only through its values on the tuples supported on `Γ.edges`. -/
theorem gridPeriod_congr {m : ℕ} (υ : U →ₜ* Circle)
    (hυ : ∀ y : normOneIdeles (maximalRealSubfield E) E,
      y.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → υ y = 1)
    (Γ : TwoGridPath (2 ^ D.e)) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    [Finite ((𝓞 E) ⧸ D.twistModulus ξ D.b)]
    {Ψ Ψ' : ThetaLift.PairTuple ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank → ℂ}
    (hΨ : ∀ S ∈ ThetaLift.tuplesOn ((𝓞 E) ⧸ D.twistModulus ξ D.b) D.gridNodeRank Prod.fst Prod.snd
      Γ.edges, Ψ S = Ψ' S)
    (g : infiniteAdelicUnitaryGroup E (D.gridSign true 0 Γ.diagonalIndex Γ.diagonalIndex)) :
    gridPeriod W T h₄ h₇ Θ υ hυ Γ ξ Ψ g = gridPeriod W T h₄ h₇ Θ υ hυ Γ ξ Ψ' g := by
  refine LinearMap.ext fun y' ↦ LinearMap.ext fun φ ↦ ?_
  rw [gridPeriod_apply, gridPeriod_apply]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [hΨ S hS]

end PathPeriod

end TauCeti.OneSidedBound.AdmissibleData
