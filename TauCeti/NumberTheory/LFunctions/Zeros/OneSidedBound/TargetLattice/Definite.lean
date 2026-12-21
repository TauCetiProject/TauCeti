/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.LiftGramDet
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FreeLevel
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.FiniteDimensional
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient

/-!
# The target lattice of admissible data on a definite space

Let `D` be admissible data and `V` a definite framed hermitian space. At every `m`-fold twist `ξ`
the level `D.chainLevel blocks ξ` is open and compact, so it has finitely many classes, and it is
trivial at the auxiliary places of `D`, so every class stabiliser is trivial. Hence the class
inner product on the forms of that level is the stabiliser-weighted class sum, and the twisted
lattice `D.chainTargetLattice` of a family of lifts `Θ` exists without a supplied `Fintype`
instance on the classes (`definiteChainTargetLattice`).

For any framed space and any finite class sets, this file also restates for `chainTargetLattice`
the conjugate norms (Fact (c) of §5.1) and the lifted Gram determinants (Fact (d)): the squared
norm at `σ` of a source vector is the sum over the classes of the Gram norms of the conjugated
Weyl coordinates of the values of `Θ 1 u`, and the Gram determinant at `ξ` is `det (Θ ξ^* Θ ξ)`,
nonzero exactly when `Θ ξ` is injective, so that Fact (e) gives `Z(ξ) ≠ 0`.

The lifts are still a parameter: this is not the lattice of the chains of lifts of the target
forms.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.fintypeChainClasses`: the finite class sets, as data.
* `TauCeti.OneSidedBound.AdmissibleData.definiteChainTargetLattice`: `chainTargetLattice` on a
  definite space, with the finiteness of the classes discharged.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.finite_chainClasses`: finitely many classes.
* `TauCeti.OneSidedBound.AdmissibleData.mackeySubgroup_chainLevel_eq_bot`: trivial stabilisers.
* `TauCeti.OneSidedBound.AdmissibleData.chainLevelForms_inner_eq_doubleCosetClassSum`: the class
  inner product is the stabiliser-weighted class sum.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice_normSqAt`: the conjugate norms.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice_liftGramDet`: `Z(ξ) = det (Θ ξ^* Θ ξ)`.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice_liftGramDet_ne_zero_iff`: `Z(ξ) ≠ 0`
  exactly for an injective lift.

## References

* TauCeti roadmap, ShortGRH/OneSidedPrimeSumBoundsAndAdmissibleData/README.md §5.1.
* `New.Data.classAut_lastResidueLevel_eq_bot`, `New.Data.normSqAt_targetLattice`,
  `New.Data.volume_targetLattice` and `New.Data.injective_lift_targetLattice` in
  `New/Reduction/IntegralTargetForms.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
  Copyright 2026 Anthropic, PBC), adapted here to a family of lifts given as a parameter.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/IntegralTargetForms.lean
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal InnerProductSpace

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Finiteness and trivial stabilisers on a definite space -/

section Definite

variable (V : FramedHermitianSpace (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (blocks : ι → ℕ)
  (ρ : Representation ℂ
    (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) (1 : ι → ℤˣ)) (WeylCoord N μ))

local notation (name := definiteClasses) "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))
local notation (name := definiteForms) "Forms[" ξ "]" =>
  V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- On a definite space, the level of a chain has finitely many classes: it is open and
compact. -/
theorem finite_chainClasses (ξ : Twists) : Finite Classes[ξ] :=
  ((ThetaLift.isUnitaryLevel_lastLevel _ _ blocks).hasFiniteType_finiteRationalPoints
    V).finite_doubleCoset

/-- On a definite space, every class stabiliser of the level of a chain is trivial: the level is
trivial at the auxiliary places. -/
@[simp] theorem mackeySubgroup_chainLevel_eq_bot (ξ : Twists) (g : finiteAdelicUnitaryGroup E ι) :
    mackeySubgroup g (D.chainLevel blocks ξ) V.finiteRationalPoints = ⊥ :=
  D.mackeySubgroup_lastLevel_eq_bot V ξ.modulus blocks g

/-- On a definite space, the class inner product on the forms of the level of a chain is the
stabiliser-weighted class sum of the pointwise inner products, the stabilisers being trivial. -/
theorem chainLevelForms_inner_eq_doubleCosetClassSum (ξ : Twists) [Fintype Classes[ξ]]
    (f g : Forms[ξ]) :
    letI := V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI := V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    ⟪f, g⟫_ℂ = doubleCosetClassSum V.finiteRationalPoints (D.chainLevel blocks ξ)
      (fun a ↦ ⟪f.val.val a, g.val.val a⟫_ℂ) :=
  V.levelClassInnerProductSpace_inner_eq_doubleCosetClassSum ρ _ _ f g fun q ↦ by
    rw [D.mackeySubgroup_chainLevel_eq_bot, Subgroup.card_bot]

/-- The finite class sets of `finite_chainClasses`, as local `Fintype` data rather than an
instance, so that they do not compete with `Fintype` instances supplied elsewhere. -/
abbrev fintypeChainClasses (ξ : Twists) : Fintype Classes[ξ] :=
  @Fintype.ofFinite _ (D.finite_chainClasses V blocks ξ)

/-- The twisted lattice `chainTargetLattice` of a family `Θ` of lifts on a definite space, with
the finite class sets `fintypeChainClasses`. It is an abbreviation, so that the lemmas on
`chainTargetLattice` apply to it once `fintypeChainClasses` is a local instance. -/
abbrev definiteChainTargetLattice {U : Type*} [AddCommMonoid U] [Module ℂ U]
    (Θ : ∀ ξ : Twists, U →ₗ[ℂ] Forms[ξ]) :
    letI : ∀ ξ : Twists, Fintype Classes[ξ] := D.fintypeChainClasses V blocks
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ])
      (Classes[1] × ∀ τ, BoundedSSYT (N τ) (μ τ)) U :=
  letI : ∀ ξ : Twists, Fintype Classes[ξ] := D.fintypeChainClasses V blocks
  D.chainTargetLattice N μ V ρ blocks Θ

end Definite

/-! ### Conjugate norms and lifted Gram determinants -/

variable {sg : ι → ℤˣ} (V : FramedHermitianSpace (P.hostField (22 * D.e)) sg)
  (ρ : Representation ℂ
    (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) sg) (WeylCoord N μ))
  (blocks : ι → ℕ)

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" ξ "]" => V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ)
  (D.chainLevelChar blocks ξ)

variable [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
  Fintype (DoubleCoset.Quotient (V.finiteRationalPoints :
    Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) ι))
    (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) ι)))]

section Norm

variable {U : Type*} [AddCommMonoid U] [Module ℂ U]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

/-- The lifts of `chainTargetLattice` are the given lifts. -/
theorem chainTargetLattice_lift :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).lift = Θ :=
  V.weylTwistedLatticeOfLevelForms_lift N μ ρ (D.chainLevel blocks) (D.chainLevelChar blocks) Θ _

/-- Fact (c): the squared norm at `σ` of a source vector is the sum over the classes of the Gram
norms of the conjugates by `σ` of the Weyl coordinates of the values of its lift at the trivial
twist. -/
theorem chainTargetLattice_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    let value : Classes[1] → (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ :=
      fun q A ↦ σ (((Θ 1 u).val.val q.out).coords A)
    (D.chainTargetLattice N μ V ρ blocks Θ).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ value q)).re :=
  V.weylTwistedLatticeOfLevelForms_normSqAt N μ ρ (D.chainLevel blocks) (D.chainLevelChar blocks)
    Θ _ σ u

/-- At the identity the squared norm of a source vector is the squared class norm of its lift at
the trivial twist. -/
theorem chainTargetLattice_normSqAt_refl (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).normSqAt (RingEquiv.refl ℂ) u = ‖Θ 1 u‖ ^ 2 := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [TwistedLattice.normSqAt_refl, D.chainTargetLattice_lift]

end Norm

section GramDet

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

/-- Fact (d): the lifted Gram determinant at `ξ` is the determinant of `Θ ξ^* Θ ξ`, the adjoint
taken for the class inner product. -/
theorem chainTargetLattice_liftGramDet (ξ : Twists) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).liftGramDet ξ = ((Θ ξ).adjoint ∘ₗ Θ ξ).det := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [TwistedLattice.liftGramDet_eq_det_adjoint_comp, D.chainTargetLattice_lift]

/-- The lifted Gram determinant at `ξ` is nonzero exactly when the lift `Θ ξ` is injective. -/
theorem chainTargetLattice_liftGramDet_ne_zero_iff (ξ : Twists) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).liftGramDet ξ ≠ 0 ↔ Function.Injective (Θ ξ) := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [TwistedLattice.liftGramDet_ne_zero_iff, D.chainTargetLattice_lift]

end GramDet

end TauCeti.OneSidedBound.AdmissibleData
