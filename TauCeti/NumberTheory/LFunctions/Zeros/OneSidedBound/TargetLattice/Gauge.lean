/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice

/-!
# The gauge target lattice of a family of twisted lifts for admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold twists
of its host at level `p₀ p₁ N`. On the standard definite space of the last rank of a chain and for
the Schur–Weyl weight `(μ, e)`, this file assembles the twisted lattice whose space at `ξ` is the
space of algebraic modular forms of the level `D.chainLevel blocks ξ` and character
`D.chainLevelChar blocks ξ`, with the class-sum inner product, in which **integrality at a pair `ι`
is read through the gauge**: a vector is integral exactly when, for every twist `ξ` allowed at the
prime of `ι`, its lift `lift ξ` is a form of gauge at most `1` at every finite adelic point, a
member of `Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (D.chainLevel blocks ξ)
(D.chainLevelChar blocks ξ)`. A twist is allowed at a prime exactly when the norm of its modulus is
prime to it.

This is the target lattice of `New.Data.targetLattice`: a target form is called integral when its
lifts are, and integrality of a lift is the gauge condition, a supremum over all adelic points, not
a test at chosen class representatives. The sibling `TauCeti.OneSidedBound.AdmissibleData`
`.chainTargetLattice` of the parent file reads integrality through the Weyl coordinates of the
values at class representatives instead; the two agree when the level is integral at the induced
primes, but the gauge is the notion on which the roadmap states the target lattice.

The weight, the rank, the numbering and the family of lifts are **parameters**: this file builds the
gauge lattice of an arbitrary family of lifts into the forms of those levels, not the lattice of the
chains of lifts of the target forms, which is a separate step.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.gaugeChainTargetLattice`: the twisted lattice of a family of
  lifts into the forms of the chain levels and characters, with integrality read through the gauge.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integral_gaugeChainTargetLattice_iff`: the integral
  vectors at a twist are the gauge-integral forms of its chain level and character.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_gaugeChainTargetLattice_iff`: a source
  vector is integral at a pair exactly when, for every twist allowed at its prime, its lift is a
  gauge-integral form of that chain level and character.
* `TauCeti.OneSidedBound.AdmissibleData.gaugeChainTargetLattice_normSqAt`: the conjugate squared
  norm is the sum over the classes of the Gram norms of the conjugated Weyl coordinates of the
  values of the distinguished lift.

## Provenance

The lattice follows `New.Data.targetLattice`, `New.Data.mem_integralVectors_targetLattice` and
`New.Data.normSqAt_targetLattice` of `New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]
  [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable {n : ℕ} (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)), DecidableEq (BoundedSSYT n (μ τ))]
  (blocks : Fin n → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel blocks ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]

-- The standard space and the Schur–Weyl weight are inlined: a single-letter `local notation` for
-- them collides with existing term syntax, and the notations below mention section variables.
local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints
      (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)) :
    Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
local notation "Forms[" ξ "]" => FramedHermitianSpace.algebraicModularFormsOfLevel
  (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n))
  (CMType.schurWeightRep (P.hostCMType (22 * D.e)) n μ e)
  (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- The class-sum normed group on the forms of a chain level and character. -/
local instance instNormedAddCommGroupChainForms (ξ : Twists) : NormedAddCommGroup Forms[ξ] :=
  (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassNormedAddCommGroup
    ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
    (D.chainLevelChar blocks ξ)

/-- The class-sum inner product space on the forms of a chain level and character. -/
local instance instInnerProductSpaceChainForms (ξ : Twists) : InnerProductSpace ℂ Forms[ξ] :=
  (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassInnerProductSpace
    ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
    (D.chainLevelChar blocks ξ)

variable (lift : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
  U →ₗ[ℂ]
    (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).algebraicModularFormsOfLevel
      ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
      (D.chainLevelChar blocks ξ))

/-- The **gauge target lattice** of a family `lift` of lifts into the algebraic modular forms of the
levels `D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ` on the standard definite
space of the last rank of a chain, with the class-sum inner product and the Weyl coordinates and
Gram matrix of `TauCeti.CMType.twistedLatticeOfIntegralForms`. The integral vectors at a pair `ι`
are the forms of gauge at most `1` at every finite adelic point, and a twist is allowed at a prime
exactly when the norm of its modulus is prime to it. The lifts are a parameter: not the lattice of
the chains of lifts of the target forms. It is an abbreviation, so that the lemmas on
`TauCeti.CMType.twistedLatticeOfIntegralForms` apply to it. -/
abbrev gaugeChainTargetLattice :
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ)) U :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) lift fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- At an allowed twist, the integral vectors of the gauge target lattice are the gauge-integral
forms of that chain level and character. -/
theorem mem_integral_gaugeChainTargetLattice_iff (ξ : Twists) (ι : PrimePadicIso) :
    ∀ (hξ : (D.gaugeChainTargetLattice μ e blocks lift).allowed ξ ι.primeIndex) {φ : Forms[ξ]},
      φ ∈ (D.gaugeChainTargetLattice μ e blocks lift).integral ξ ι hξ ↔
        φ ∈ (P.hostCMType (22 * D.e)).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
          (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) :=
  (P.hostCMType (22 * D.e)).mem_integral_twistedLatticeOfIntegralForms_iff μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) lift _ ξ ι

/-- A source vector is integral at a pair exactly when, for every twist whose modulus has norm prime
to the prime of the pair, its lift is a gauge-integral form of that chain level and character. This
is `New.Data.mem_integralVectors_targetLattice`. -/
theorem mem_integralVectors_gaugeChainTargetLattice_iff (ι : PrimePadicIso) {u : U} :
    u ∈ (D.gaugeChainTargetLattice μ e blocks lift).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        lift ξ u ∈ (P.hostCMType (22 * D.e)).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
          (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) :=
  (P.hostCMType (22 * D.e)).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e
    (D.chainLevel blocks) (D.chainLevelChar blocks) lift _ ι

/-- The conjugate squared norm in the gauge target lattice is the sum over the classes of the Gram
norms of the conjugated Weyl coordinates of the values of the distinguished lift. This is
`New.Data.normSqAt_targetLattice`. -/
theorem gaugeChainTargetLattice_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    let value : Classes[1] → (∀ τ, BoundedSSYT n (μ τ)) → ℂ :=
      fun q A ↦ σ (((lift 1 u).val.val q.out).coords A)
    (D.gaugeChainTargetLattice μ e blocks lift).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ value q)).re :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms_normSqAt μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) lift _ σ u

end TauCeti.OneSidedBound.AdmissibleData
