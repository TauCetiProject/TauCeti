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
of its host at level `p₀ p₁ N`. On the standard definite space of rank `n` and for the Schur–Weyl
weight `(μ, e)`, this file assembles the twisted lattice whose space at `ξ` is the space of
algebraic modular forms of the level `D.chainLevel blocks ξ` and character
`D.chainLevelChar blocks ξ`, with the class-sum inner product, in which **integrality at a pair `ι`
is read through the gauge**: a vector is integral exactly when, for every twist `ξ` allowed at the
prime of `ι`, its lift `lift ξ` is a form of gauge at most `1` at every finite adelic point, a
member of `(P.hostCMType _).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom (D.chainLevel blocks ξ)
(D.chainLevelChar blocks ξ)`. A twist is allowed at a prime exactly when the norm of its modulus is
prime to it.

Gauge integrality of a lift is a supremum over all finite adelic points, not a test at chosen class
representatives, so it is insensitive to that choice. The sibling `TauCeti.OneSidedBound`
`.AdmissibleData.chainTargetLattice` of the parent file reads integrality through the Weyl
coordinates of the values at the representatives `q.out` instead; the two agree when the level is
integral at the induced primes *and* those representatives are themselves integral there, since
that is exactly the hypothesis of `TauCeti.CMType.mem_integralFormsOfLevel_iff_forall_rep` by which
the gauge condition reduces to a coordinate test. The gauge condition needs neither hypothesis.

The weight, the rank, the numbering and the family of lifts are **parameters**: this file builds
the gauge lattice of an arbitrary family of lifts into the forms of those levels, parallel to the
representative-based `chainTargetLattice`, not the lattice of the chains of lifts of the target
forms, which is a separate step.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.gaugeChainTargetLattice`: the twisted lattice of a family of
  lifts into the forms of the chain levels and characters, with integrality read through the gauge.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_gaugeChainTargetLattice_iff`: a source
  vector is integral at a pair exactly when, for every twist allowed at its prime, its lift is a
  gauge-integral form of that chain level and character.

## Provenance

The lattice follows `New.Data.targetLattice` and `New.Data.mem_integralVectors_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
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

variable (lift : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
  U →ₗ[ℂ]
    (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).algebraicModularFormsOfLevel
      ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
      (D.chainLevelChar blocks ξ))

/-- The **gauge target lattice** of a family `lift` of lifts into the algebraic modular forms of the
levels `D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ` on the standard definite
space of rank `n`, with the class-sum inner product and the Weyl coordinates and Gram matrix of
`TauCeti.CMType.twistedLatticeOfIntegralForms`. A source vector is integral at a pair `ι` when, for
every twist allowed at the prime of `ι`, its lift is a form of gauge at most `1` at every finite
adelic point, and a twist is allowed at a prime exactly when the norm of its modulus is prime to
it. The weight, rank, numbering and lifts are parameters: this is the parameterized counterpart of
`New.Data.targetLattice`, not the lattice of the chains of lifts of the target forms. It is an
abbreviation, so that the lemmas on `TauCeti.CMType.twistedLatticeOfIntegralForms` apply to it. -/
abbrev gaugeChainTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
        (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
        (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ)) U :=
  (P.hostCMType (22 * D.e)).twistedLatticeOfIntegralForms μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) lift fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A source vector is integral at a pair exactly when, for every twist whose modulus has norm prime
to the prime of the pair, its lift is a gauge-integral form of that chain level and character. This
is the parameterized counterpart of `New.Data.mem_integralVectors_targetLattice`. -/
theorem mem_integralVectors_gaugeChainTargetLattice_iff (ι : PrimePadicIso) {u : U} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassNormedAddCommGroup
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
        (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).levelClassInnerProductSpace
        ((P.hostCMType (22 * D.e)).schurWeightRep n μ e) (D.chainLevel blocks ξ)
        (D.chainLevelChar blocks ξ)
    u ∈ (D.gaugeChainTargetLattice μ e blocks lift).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        lift ξ u ∈ (P.hostCMType (22 * D.e)).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
          (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) :=
  (P.hostCMType (22 * D.e)).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e
    (D.chainLevel blocks) (D.chainLevelChar blocks) lift _ ι

end TauCeti.OneSidedBound.AdmissibleData
