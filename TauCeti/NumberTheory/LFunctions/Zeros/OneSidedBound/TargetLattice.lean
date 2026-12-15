/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.WeylTwistedLattice
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Twist

/-!
# The twisted lattice of a family of twisted lifts for admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold
twists of its host at level `p₀ p₁ N`. For a numbering `blocks` of the index set of a framed
hermitian space `V`, this file assembles the twisted lattice whose space at `ξ` is the space of
algebraic modular forms on `V` of the level `D.chainLevel blocks ξ` — identity reduction at the
auxiliary places of `D`, block upper triangular reduction at the places of the modulus of `ξ` —
and of the character `D.chainLevelChar blocks ξ`, the product over those places and over the
blocks `1, …, m` of the tame part of the corresponding lift on the determinant of that diagonal
block, with the class-sum inner product and the Weyl coordinates of the values at the class
representatives. A twist is allowed at a prime exactly when the norm of its modulus is prime
to it.

The hermitian space, the representation and the lifts are **parameters**. The last space of a
chain of theta lifts, the target forms and the chains of lifts themselves are not available, so
this file does not build the lattice of the chains of lifts of the target forms; it builds the
level, its character and the twisted lattice of an arbitrary family of lifts into the forms of
those levels.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.chainTamePart`: the tame part of the character of the
  lift of a given index, the product of the powers of the auxiliary residue characters of `D`
  and of the tame part of the twist.
* `TauCeti.OneSidedBound.AdmissibleData.chainLevel`: the level on the last space of a chain.
* `TauCeti.OneSidedBound.AdmissibleData.chainLevelChar`: its character.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice`: the twisted lattice of a family of
  lifts into the forms of those levels and characters.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.chainLevelChar_one`: at the trivial twist the character
  of the level is trivial.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_chainTargetLattice_iff`: a source
  vector is integral at a pair exactly when, for every twist allowed at its prime, the Weyl
  coordinates of the values of its lift at the class representatives are integral.
* `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice_normSqAt`: the conjugate squared norm
  is the sum over the classes at the trivial twist of the Gram norms of the conjugated Weyl
  coordinates.

## Provenance

The level and its character follow `New.Data.lastResidueLevel` and `New.Data.lastLevelChar` of
`New/UpperBound/Objects/RowChain.lean`, with the tame part `New.Data.chainTamePart` of
`New/UpperBound/Objects/Rows.lean` and `New.Data.liftTamePart` of
`New/Reduction/Data/LevelAndTwists.lean`; the lattice follows `New.Data.targetLattice`,
`New.Data.mem_integralVectors_targetLattice` and `New.Data.normSqAt_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

/-! ### The level on the last space of a chain, and its character -/

/-- The tame part of the character of the lift of index `j` twisted by `ξ`: the product of the
`j`th power of the auxiliary residue character of `D` and of the `j`th power of the tame part
of `ξ`. -/
def chainTamePart (ξ : Twists) (j : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ →* Circle :=
  D.completedAuxiliaryResidueChar w ^ j * ξ.toTameCharacter.residueCharacterAt w ^ j

/-- At the trivial twist the tame part of the lift of index `j` is the `j`th power of the
auxiliary residue character. -/
@[simp] theorem chainTamePart_one (j : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    D.chainTamePart 1 j w = D.completedAuxiliaryResidueChar w ^ j := by
  simp [chainTamePart]

/-- Away from the auxiliary places and from the modulus of `ξ`, the tame part of every lift is
trivial. -/
theorem chainTamePart_of_notMem {ξ : Twists} {w : HeightOneSpectrum (𝓞 E)}
    (hC : w ∉ D.auxiliaryPrimePlaces) (hQ : w ∉ ξ.modulus) (j : ℕ) :
    D.chainTamePart ξ j w = 1 := by
  simp [chainTamePart, D.completedAuxiliaryResidueChar_of_notMem hC,
    NormOneTameCharacter.residueCharacterAt_of_notMem _ hQ]

/-- The level on the last space of a chain of lifts twisted by `ξ`, for a numbering `blocks` of
the blocks of the index set: the integral points reducing to the identity at the auxiliary places
of `D` and to a block upper triangular matrix at the places of the modulus of `ξ`. -/
@[expose] def chainLevel {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → ℕ) (ξ : Twists) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  ThetaLift.lastLevel D.auxiliaryPrimePlaces ξ.modulus blocks

/-- The character of that level: the product, over the places of the modulus of `ξ` and over the
blocks `1, …, m` with `m = 2 ^ D.e`, of the tame part of the lift of that index evaluated on the
determinant of that diagonal block of the reduction. The auxiliary places contribute nothing and
are omitted, their reductions being the identity. -/
def chainLevelChar {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → ℕ) (ξ : Twists) :
    D.chainLevel blocks ξ →* ℂ :=
  ThetaLift.lastLevelChar (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus) (b := blocks)
    (Finset.Icc 1 (2 ^ D.e))
    fun w a ↦ Circle.coeHom.comp (D.chainTamePart ξ a.val w.val)

/-- The value of the character is the product, over the places of the modulus and the blocks
`1, …, m`, of the tame part of the lift of that index on the determinant of the diagonal block. -/
@[simp] theorem chainLevelChar_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → ℕ)
    (ξ : Twists) (g : D.chainLevel blocks ξ) :
    D.chainLevelChar blocks ξ g = ∏ w : ξ.modulus, ∏ a : Finset.Icc 1 (2 ^ D.e),
      (D.chainTamePart ξ a.val w.val (Matrix.GeneralLinearGroup.det
        (BlockTriangularGroup.diagBlock blocks a.val (ThetaLift.lastLevelResidue w g))) : ℂ) :=
  ThetaLift.lastLevelChar_apply (C := D.auxiliaryPrimePlaces) _ _ g

/-- At the trivial twist the character of the level is trivial: the modulus is empty. -/
@[simp] theorem chainLevelChar_one {ι : Type*} [Fintype ι] [DecidableEq ι] (blocks : ι → ℕ) :
    D.chainLevelChar blocks 1 = 1 :=
  ThetaLift.lastLevelChar_empty_twist _ _

/-! ### The twisted lattice of a family of lifts -/

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] (N : Φ → ℕ) (μ : Φ → YoungDiagram)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {sg : ι → ℤˣ}
  (V : FramedHermitianSpace (P.hostField (22 * D.e)) sg)
  (ρ : Representation ℂ
    (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) sg) (WeylCoord N μ))
  (blocks : ι → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient (V.finiteRationalPoints :
      Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) ι))
      (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) ι)))]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    U →ₗ[ℂ] V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (V.finiteRationalPoints : Set (finiteAdelicUnitaryGroup E ι))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E ι))
local notation "Forms[" ξ "]" => V.algebraicModularFormsOfLevel ρ (D.chainLevel blocks ξ)
  (D.chainLevelChar blocks ξ)

/-- The twisted lattice of a family `Θ` of lifts into the algebraic modular forms of the levels
`D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ`, with the class-sum inner
product, the Weyl coordinates of the values at the class representatives, and a twist allowed at
a prime exactly when the norm of its modulus is prime to it. The lifts are a parameter: this is
not the lattice of the chains of lifts of the target forms. -/
def chainTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ])
      (Classes[1] × ∀ τ, BoundedSSYT (N τ) (μ τ)) U :=
  V.weylTwistedLatticeOfLevelForms N μ ρ (D.chainLevel blocks) (D.chainLevelChar blocks) Θ
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- The lifts of the lattice are the given family. -/
@[simp] theorem chainTargetLattice_lift :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).lift = Θ :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_lift ..

/-- A twist is allowed at a prime exactly when the norm of its modulus is prime to it. -/
@[simp] theorem chainTargetLattice_allowed :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainTargetLattice N μ V ρ blocks Θ).allowed = fun ξ ℓ ↦ ξ.AllowedAt ℓ :=
  FramedHermitianSpace.weylTwistedLatticeOfLevelForms_allowed ..

/-- At an allowed twist, a form is integral exactly when the Weyl coordinates of its values at
the class representatives are integral. This is the coordinate test that the index estimates for
normalized images take as a hypothesis. -/
@[simp] theorem mem_integral_chainTargetLattice_iff (ξ : Twists) (v : PrimePadicIso) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    let L := D.chainTargetLattice N μ V ρ blocks Θ
    ∀ (hξ : L.allowed ξ v.primeIndex) {f : Forms[ξ]}, f ∈ L.integral ξ v hξ ↔
      ∀ q : Classes[ξ], ∀ A, (f.val.val q.out).coords A ∈ v.integers :=
  V.mem_integral_weylTwistedLatticeOfLevelForms_iff N μ ρ (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ ξ v

/-- A source vector is integral at a pair exactly when, for every twist whose modulus has norm
prime to the prime of the pair, the Weyl coordinates of the values of its lift at the class
representatives are integral. -/
theorem mem_integralVectors_chainTargetLattice_iff (v : PrimePadicIso) {u : U} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    u ∈ (D.chainTargetLattice N μ V ρ blocks Θ).integralVectors v ↔
      ∀ ξ : Twists, ξ.AllowedAt v.primeIndex → ∀ q : Classes[ξ], ∀ A,
        ((Θ ξ u).val.val q.out).coords A ∈ v.integers := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [TwistedLattice.mem_integralVectors_iff]
  refine ⟨fun h ξ hξ ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · have hξ' : (D.chainTargetLattice N μ V ρ blocks Θ).allowed ξ v.primeIndex := by
      simpa only [chainTargetLattice_allowed] using hξ
    simpa only [mem_integral_chainTargetLattice_iff, chainTargetLattice_lift] using h ξ hξ'
  · have hξ' : ξ.AllowedAt v.primeIndex := by
      simpa only [chainTargetLattice_allowed] using hξ
    simpa only [mem_integral_chainTargetLattice_iff, chainTargetLattice_lift] using h ξ hξ'

/-- The conjugate squared norm is the sum, over the classes at the trivial twist, of the Gram
norms of the conjugated Weyl coordinates of the values of the lift at the trivial twist. -/
theorem chainTargetLattice_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    let value : Classes[1] → (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ :=
      fun q A ↦ σ (((Θ 1 u).val.val q.out).coords A)
    (D.chainTargetLattice N μ V ρ blocks Θ).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ value q)).re :=
  V.weylTwistedLatticeOfLevelForms_normSqAt N μ ρ (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ σ u

end TauCeti.OneSidedBound.AdmissibleData
