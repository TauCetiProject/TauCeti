/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ResidueCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.WeylTwistedLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum.Reindex
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Twist

/-!
# The twisted lattice of a family of twisted lifts for admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, and let `ξ` run over the `m`-fold
twists of its host at level `p₀ p₁ N`. For a numbering `blocks` of the index set of a framed
hermitian space `V`, this file assembles the twisted lattice whose space at `ξ` is the space of
algebraic modular forms on the unitary group of `V` of the level `D.chainLevel blocks ξ` —
identity reduction at the auxiliary places of `D`, block upper triangular reduction at the places
of the modulus of `ξ` — and of the character `D.chainLevelChar blocks ξ`, the product over the
places of the modulus of `ξ` and over the blocks `1, …, m` of the tame part of the corresponding
lift on the determinant of that diagonal block, with the class-sum inner product and the Weyl
coordinates of the values at the class representatives. A twist is allowed at a prime exactly when
the norm of its modulus is prime to it.

The hermitian space, the representation and the family of lifts are **parameters**: this file
builds the level, its character and the twisted lattice of an arbitrary family of lifts into the
forms of those levels, not the lattice of the chains of lifts of the target forms.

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
* `TauCeti.OneSidedBound.AdmissibleData.mem_chainLevel_comp_symm`,
  `TauCeti.OneSidedBound.AdmissibleData.chainLevelChar_comp_symm`: reindexing commutes with the
  chain level and its character.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_chainTargetLattice_iff`: a source
  vector is integral at a pair exactly when, for every twist allowed at its prime, the Weyl
  coordinates of the values of its lift at the class representatives are integral.

## Provenance

The level and its character follow `New.Data.lastLevel` and `New.Data.lastLevelChar` of
`New/UpperBound/Objects/RowChain.lean`, with the tame part `New.Data.chainTamePart` of
`New/UpperBound/Objects/Rows.lean` and `New.Data.liftTamePart` of
`New/Reduction/Data/LevelAndTwists.lean`. Here the tame part is indexed by the number of the lift,
so that `New.Data.chainTamePart ϑ l` is the case `j = l + 1`. The lattice follows
`New.Data.targetLattice` and `New.Data.mem_integralVectors_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open TauCeti.integralAdelicUnitaryGroup (residueProj)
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

/-- The tame part of index `j` is the product of the `j`th powers of the auxiliary residue character
and of the residue character of the twist. -/
theorem chainTamePart_def (ξ : Twists) (j : ℕ) (w : HeightOneSpectrum (𝓞 E)) :
    D.chainTamePart ξ j w =
      D.completedAuxiliaryResidueChar w ^ j * ξ.toTameCharacter.residueCharacterAt w ^ j :=
  (rfl)

/-- The tame part of index `0` is trivial. -/
@[simp] theorem chainTamePart_zero (ξ : Twists) (w : HeightOneSpectrum (𝓞 E)) :
    D.chainTamePart ξ 0 w = 1 := by
  simp [chainTamePart]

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

/-- A point lies in the level exactly when it is integral, reduces to the identity at the auxiliary
places and has block upper triangular reduction at the places of the modulus of `ξ`. -/
theorem mem_chainLevel_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {blocks : ι → ℕ} {ξ : Twists}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ D.chainLevel blocks ξ ↔ ∃ h : integralAdelicUnitaryGroup E ι,
      (h : finiteAdelicUnitaryGroup E ι) = g ∧
      (∀ w ∈ D.auxiliaryPrimePlaces, residueProj E ι w h = 1) ∧
      ∀ w ∈ ξ.modulus, (residueProj E ι w h).val.BlockTriangular blocks :=
  ThetaLift.mem_lastLevel_iff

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

/-- Reindexing along `e.symm` carries the chain level for `blocks ∘ e.symm` into the chain level
for `blocks`. -/
theorem mem_chainLevel_comp_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (blocks : ι → ℕ) (ξ : Twists)
    {k : finiteAdelicUnitaryGroup E κ} (hk : k ∈ D.chainLevel (blocks ∘ e.symm) ξ) :
    (finiteAdelicUnitaryGroup.reindexEquiv E e).symm k ∈ D.chainLevel blocks ξ := by
  obtain ⟨h, hh, hC, hQ⟩ := D.mem_chainLevel_iff.1 hk
  have hmem : finiteAdelicUnitaryGroup.reindexEquiv E e.symm h.val ∈
      integralAdelicUnitaryGroup E ι :=
    (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e.symm).2 h.prop
  refine D.mem_chainLevel_iff.2 ⟨⟨_, hmem⟩,
    by simp [hh, finiteAdelicUnitaryGroup.reindexEquiv_symm], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [integralAdelicUnitaryGroup.residueProj_reindexEquiv, hC w hw, map_one]
  · rw [integralAdelicUnitaryGroup.residueProj_reindexEquiv]
    have hsub : ((residueProj E κ w h).val.submatrix e e).BlockTriangular
        ((blocks ∘ e.symm) ∘ e) := (hQ w hw).submatrix
    simpa [Equiv.coe_reindexGL, Function.comp_assoc] using hsub

/-- Reindexing along `e.symm` preserves the chain level character. -/
theorem chainLevelChar_comp_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (blocks : ι → ℕ) (ξ : Twists)
    (k : D.chainLevel (blocks ∘ e.symm) ξ) :
    D.chainLevelChar blocks ξ ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k.val,
        D.mem_chainLevel_comp_symm e blocks ξ k.prop⟩ =
      D.chainLevelChar (blocks ∘ e.symm) ξ k := by
  simp only [chainLevelChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  congr 2
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock]
  set k' : D.chainLevel blocks ξ :=
    ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k.val,
      D.mem_chainLevel_comp_symm e blocks ξ k.prop⟩
  have hres : ((ThetaLift.lastLevelResidue w k').val.val : Matrix ι ι _) =
      ((ThetaLift.lastLevelResidue w k).val.val : Matrix κ κ _).submatrix e e := by
    obtain ⟨h, hh, -, -⟩ := D.mem_chainLevel_iff.1 k.prop
    have hmem : finiteAdelicUnitaryGroup.reindexEquiv E e.symm h.val ∈
        integralAdelicUnitaryGroup E ι :=
      (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e.symm).2 h.prop
    have h1 : (ThetaLift.lastLevelResidue w k' : GL ι _) =
        residueProj E ι w.val ⟨finiteAdelicUnitaryGroup.reindexEquiv E e.symm h.val, hmem⟩ := by
      refine (ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := blocks) w k').trans ?_
      congr 1
      apply Subtype.ext
      change (k' : finiteAdelicUnitaryGroup E ι) = _
      simp [k', hh, finiteAdelicUnitaryGroup.reindexEquiv_symm]
    have h2 : (ThetaLift.lastLevelResidue w k : GL κ _) = residueProj E κ w.val h := by
      refine (ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := blocks ∘ e.symm) w k).trans ?_
      congr 1
      exact Subtype.ext hh.symm
    have h12 := congrArg Units.val
      (h1.trans (by rw [integralAdelicUnitaryGroup.residueProj_reindexEquiv, ← h2]))
    simpa [Equiv.coe_reindexGL] using h12
  rw [hres]
  have hdet := Matrix.det_reindex_self
    (Equiv.subtypeEquivOfSubtype' (p := fun i ↦ blocks i = a.val) e).symm
    (((ThetaLift.lastLevelResidue w k).val.val : Matrix κ κ _).toSquareBlock
      (blocks ∘ e.symm) a.val)
  rw [Matrix.reindex_apply] at hdet
  exact hdet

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
not the lattice of the chains of lifts of the target forms. It is an abbreviation, so that the
lemmas on `TauCeti.FramedHermitianSpace.weylTwistedLatticeOfLevelForms` apply to it. -/
abbrev chainTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      V.levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      V.levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ])
      (Classes[1] × ∀ τ, BoundedSSYT (N τ) (μ τ)) U :=
  V.weylTwistedLatticeOfLevelForms N μ ρ (D.chainLevel blocks) (D.chainLevelChar blocks) Θ
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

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
        ((Θ ξ u).val.val q.out).coords A ∈ v.integers :=
  V.mem_integralVectors_weylTwistedLatticeOfLevelForms_iff N μ ρ (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ v

end TauCeti.OneSidedBound.AdmissibleData
