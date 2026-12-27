/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ConjugateNorm
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# Classes and stabilisers of the level of a chain on a definite space

Let `D` be admissible data and `V` a definite framed hermitian space. At every `m`-fold twist `ξ`
the level `D.chainLevel blocks ξ` of a chain of lifts has finitely many classes, and every class
stabiliser is trivial, since the elements of the level reduce to the identity at the auxiliary
places. Hence the class inner product on the forms of that level, which defines
`D.chainTargetLattice`, is the unweighted sum over the classes of the pointwise inner products:
`TauCeti.FramedHermitianSpace.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum` applies with
its stabiliser hypothesis discharged by `simp`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_chainLevel`: the level of a chain has
  finitely many classes.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_chainLevel_eq_bot`: its class stabilisers
  are trivial.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice_normSqAt_eq`: the conjugate squared
  norm in `D.chainTargetLattice` equals `weylLevelFormNormSqAt` of the trivial-twist lift.

## References

* `New.Data.classAut_lastResidueLevel_eq_bot` and `New.Data.normSqAt_targetLattice` in
  `New/Reduction/IntegralTargetForms.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
  Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section
noncomputable section

open NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (V : FramedHermitianSpace (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (blocks : ι → ℕ)

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))

/-- On a definite space, the level of a chain has finitely many classes. -/
instance finite_quotient_chainLevel (ξ : Twists) : Finite Classes[ξ] :=
  ((ThetaLift.isUnitaryLevel_lastLevel _ _ blocks).hasFiniteType_finiteRationalPoints
    V).finite_doubleCoset

/-- On a definite space, every class stabiliser of the level of a chain is trivial: the elements
of the level reduce to the identity at the auxiliary places. -/
@[simp] theorem mackeySubgroup_chainLevel_eq_bot (ξ : Twists) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g (D.chainLevel blocks ξ) V.finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_lastLevel_eq_bot V ξ.modulus blocks g

/-- On a definite space, the conjugate squared norm in `D.chainTargetLattice` equals the
conjugate squared norm `weylLevelFormNormSqAt` of the trivial-twist lift, because all class
stabilisers of `D.chainLevel blocks 1` are trivial. -/
theorem chainTargetLattice_normSqAt_eq
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)
    (ρ : Representation ℂ (infiniteAdelicUnitaryGroup E (1 : ι → ℤˣ))
      (TauCeti.DualWeylModule.WeylCoord N μ))
    {U : Type*} [AddCommMonoid U] [Module ℂ U]
    [∀ ξ : Twists, Fintype Classes[ξ]]
    (Θ : ∀ ξ : Twists, U →ₗ[ℂ]
      V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))
    (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup
        (V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) :=
      fun ξ ↦ V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ
        (V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) :=
      fun ξ ↦ V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).normSqAt σ u =
      V.weylLevelFormNormSqAt N μ ρ (D.chainLevel blocks 1) (D.chainLevelChar blocks 1) σ
        (Θ 1 u) :=
  V.weylTwistedLatticeOfLevelForms_normSqAt_eq N μ ρ (D.chainLevel blocks) (D.chainLevelChar blocks)
    Θ _ (fun q ↦ by simp [D.mackeySubgroup_chainLevel_eq_bot]) σ u

end TauCeti.OneSidedBound.AdmissibleData
