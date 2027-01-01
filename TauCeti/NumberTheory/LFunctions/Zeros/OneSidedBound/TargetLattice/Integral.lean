/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice.Definite
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice

/-!
# The gauge target lattice of a chain of lifts for admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold
twists of its host at level `p₀ p₁ N`. On the standard definite hermitian space `Fin n` of a CM
type `Φ`, for a numbering `blocks` of the index set and a family `Θ` of lifts into the algebraic
modular forms of the chain levels `D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ`
of weight `(μ, e)`, this file assembles the twisted lattice in which integrality at a prime-adic
pair `ι` is read through the **gauge**: the integral vectors at `ξ` and `ι` are the integral forms
`TauCeti.CMType.integralFormsOfLevel`, those of gauge at most `1` at every finite adelic point. A
twist is allowed at a prime exactly when the norm of its modulus is prime to it.

Unlike `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice`, whose integral vectors are tested
by the integrality of the Weyl coordinates of the values at the chosen class representatives, the
gauge lattice tests integrality at every adelic point; this is the integrality condition of the
target lattice of the reference. On the definite space the chain levels have finitely many classes
and trivial class stabilisers, so the conjugate squared norm of the gauge lattice is the conjugate
squared norm of the distinguished lift itself.

The lifts are a **parameter**: this file builds the gauge twisted lattice of an arbitrary family of
lifts into the chain levels, not the lattice of the chains of lifts of the target forms, whose
covolume and injectivity are treated elsewhere.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.chainIntegralTargetLattice`: the gauge twisted lattice of a
  family of lifts into the chain levels and characters on the standard definite space.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_chainIntegralTargetLattice_iff`: a
  source vector is integral at a pair exactly when, for every twist allowed at its prime, its lift
  is a form of gauge at most `1` at every finite adelic point.
* `TauCeti.OneSidedBound.AdmissibleData.chainIntegralTargetLattice_normSqAt_eq_weylLevelFormNormSqAt`:
  the conjugate squared norm in the gauge lattice equals `weylLevelFormNormSqAt` of the
  distinguished lift, the class sum of the Gram norms of its conjugated Weyl coordinates, since the
  class stabilisers are trivial.

## Provenance

This follows `New.Data.targetLattice`, `New.Data.mem_integralVectors_targetLattice` and
`New.Data.normSqAt_targetLattice` of `New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The lifts are a parameter here; the chains
of lifts of the target forms, the covolume and the injectivity are not built in this file.
-/

public section
noncomputable section

open Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped InnerProductSpace NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {n : ℕ} (Φ : CMType (P.hostField (22 * D.e)))
  (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ) [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  (blocks : Fin n → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel blocks ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e), U →ₗ[ℂ]
    (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).algebraicModularFormsOfLevel
      (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

/-- The gauge twisted lattice of a family `Θ` of lifts into the algebraic modular forms of the chain
levels `D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ` on the standard definite
space, with the class-sum inner product and the Weyl coordinates of the values at the class
representatives, in which integrality at a pair is read through the gauge (gauge at most `1` at
every finite adelic point) and a twist is allowed at a prime exactly when the norm of its modulus
is prime to it. The lifts are a parameter: this is not the lattice of the chains of lifts of the
target forms. It is an abbreviation, so that the lemmas on
`TauCeti.CMType.twistedLatticeOfIntegralForms` apply to it. -/
abbrev chainIntegralTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace (Φ.schurWeightRep n μ e)
        (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice
      (fun ξ : Twists ↦ (FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
        (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))
      (DoubleCoset.Quotient
          ((FramedHermitianSpace.standard E (Fin n)).finiteRationalPoints :
            Set (finiteAdelicUnitaryGroup E (Fin n)))
          (D.chainLevel blocks 1 : Set (finiteAdelicUnitaryGroup E (Fin n))) ×
        ∀ τ, BoundedSSYT n (μ τ)) U :=
  Φ.twistedLatticeOfIntegralForms μ e (D.chainLevel blocks) (D.chainLevelChar blocks) Θ
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A source vector is integral at a pair `ι` exactly when, for every twist whose modulus has norm
prime to the prime of `ι`, its lift is a form of gauge at most `1` at every finite adelic point,
`TauCeti.CMType.integralFormsOfLevel`. -/
theorem mem_integralVectors_chainIntegralTargetLattice_iff (ι : PrimePadicIso) {u : U} :
    letI : ∀ ξ : Twists, NormedAddCommGroup
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace (Φ.schurWeightRep n μ e)
        (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    u ∈ (D.chainIntegralTargetLattice Φ μ e blocks Θ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex → Θ ξ u ∈
        Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (D.chainLevel blocks ξ)
          (D.chainLevelChar blocks ξ) :=
  Φ.mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ (fun ξ ℓ ↦ ξ.AllowedAt ℓ) ι

/-- The class stabilisers of a chain level on the definite space are trivial, so the conjugate
squared norm of the gauge lattice is the conjugate squared norm of the distinguished lift: the class
sum of the Gram norms of the conjugated Weyl coordinates of the values of `Θ 1 u`. -/
theorem chainIntegralTargetLattice_normSqAt_eq_weylLevelFormNormSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassNormedAddCommGroup
        (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ
        ((FramedHermitianSpace.standard E (Fin n)).algebraicModularFormsOfLevel
          (Φ.schurWeightRep n μ e) (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)) := fun ξ ↦
      (FramedHermitianSpace.standard E (Fin n)).levelClassInnerProductSpace (Φ.schurWeightRep n μ e)
        (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainIntegralTargetLattice Φ μ e blocks Θ).normSqAt σ u =
      (FramedHermitianSpace.standard E (Fin n)).weylLevelFormNormSqAt (fun _ ↦ n) μ
        (Φ.schurWeightRep n μ e) (D.chainLevel blocks 1) (D.chainLevelChar blocks 1) σ (Θ 1 u) :=
  Φ.twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ (fun ξ ℓ ↦ ξ.AllowedAt ℓ)
    (fun q ↦ by
      rw [D.mackeySubgroup_chainLevel_eq_bot (FramedHermitianSpace.standard E (Fin n)) blocks 1
        q.out]
      exact Subgroup.card_bot) σ u

end TauCeti.OneSidedBound.AdmissibleData
