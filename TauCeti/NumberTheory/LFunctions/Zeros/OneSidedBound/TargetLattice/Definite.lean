/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# The target lattice of admissible data on a definite space

This file is part of §5.1, the target lattice. Let `D` be admissible data and `V` a definite
framed hermitian space. At every `m`-fold twist `ξ` the level `D.chainLevel blocks ξ` has finitely
many classes and trivial class stabilisers. So the class inner product on the forms of that level,
which defines `D.chainTargetLattice`, is the unweighted class-sum product of Adelic §6.6 (f), as
§5.1 states.

Facts (c) and (d) of §5.1 for `chainTargetLattice` already follow from main's
`TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms_normSqAt` and
`TauCeti.TwistedLattice.liftGramDet_eq_det_adjoint_comp` (with `simp`), since `chainTargetLattice`
is an abbreviation. Fact (e) needs the chain of lifts itself and is not done here.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_quotient_chainLevel`: the level of a chain has
  finitely many classes.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_chainLevel_eq_bot`: its class stabilisers
  are trivial.
* `TauCeti.OneSidedBound.AdmissibleData.inner_chainLevel_eq_doubleCosetClassSum`: the class inner
  product on its forms is the class sum of the pointwise inner products.

## References

* TauCeti roadmap, ShortGRH/OneSidedPrimeSumBoundsAndAdmissibleData/README.md §5.1.
* `New.Data.classAut_lastResidueLevel_eq_bot` in `New/Reduction/IntegralTargetForms.lean` and
  `New.LevelPlaces.LevelForm.inner_eq_valueCoord` in `Lib/Adelic/AutomorphicForms/PAdicGauge.lean`
  of [lsernau/grh-lean][short-proof] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src
-/

public section
noncomputable section

open NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal InnerProductSpace

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (V : FramedHermitianSpace (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (blocks : ι → ℕ)
  (ρ : Representation ℂ
    (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (WeylCoord N μ))

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" ξ "]" =>
  V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- On a definite space, the level of a chain has finitely many classes. -/
instance finite_quotient_chainLevel (ξ : Twists) : Finite Classes[ξ] :=
  ((ThetaLift.isUnitaryLevel_lastLevel _ _ blocks).hasFiniteType_finiteRationalPoints
    V).finite_doubleCoset

/-- On a definite space, every class stabiliser of the level of a chain is trivial: the level is
trivial at the auxiliary places. -/
@[simp] theorem mackeySubgroup_chainLevel_eq_bot (ξ : Twists) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g (D.chainLevel blocks ξ) V.finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_lastLevel_eq_bot V ξ.modulus blocks g

/-- On a definite space, the class inner product on the forms of the level of a chain is the
class sum of the pointwise inner products: the stabiliser weights are all `1`. -/
theorem inner_chainLevel_eq_doubleCosetClassSum (ξ : Twists) [Fintype Classes[ξ]]
    (f g : Forms[ξ]) :
    letI := V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI := V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    ⟪f, g⟫_ℂ = doubleCosetClassSum V.finiteRationalPoints (D.chainLevel blocks ξ)
      (fun a ↦ ⟪f.val.val a, g.val.val a⟫_ℂ) :=
  V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum ρ _ _ f g fun q ↦ by
    rw [D.mackeySubgroup_chainLevel_eq_bot, Subgroup.card_bot]

end TauCeti.OneSidedBound.AdmissibleData
