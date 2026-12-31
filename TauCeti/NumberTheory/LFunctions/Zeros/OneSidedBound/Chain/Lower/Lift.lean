/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid.Step
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Triangle.Equivariance
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Good.Forms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.ToAlgebraicModularForm
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus

/-!
# The lower chain of theta lifts: level, character and `G`-equivariance

Let `D` be admissible data with chain length `m = 2 ^ D.e` and host field `E = P.hostField (22 e)`.
Along row `0` of the triangle `false`, the spaces `Y_j = D.gridSpace W 0 false 0 j` are the lower
spaces `D.lowerChainSpace W j` reindexed to `D.GridIndex false 0 j` (a base block of size `3 ^ e'`
followed by `j` added blocks of length `t = 5 * 3 ^ e'`).

For a twist `ξ` at level `D.p₀ * D.p₁ * D.N`, the `(j + 1)`-th lift `lowerChainLift` is
`[K₀ : J_ξ(Y_j)]` times `triangleLift` along `(0, j) → (0, j + 1)`, where `J_ξ(Y_j)` is the level
of integral points reducing to `1` at every auxiliary place of `D` and every place of the modulus
of `ξ`. As in `Chain/Triangle/Forms.lean` and `Chain/Triangle/Lift.lean`, the archimedean types
`T` are a parameter: when the step datum is an arrow for `T`, `lowerChainLift_of_isArrow`
identifies `lowerChainLift` with `[K₀ : J_ξ(Y_j)]` times `IsArrow.formLift` (otherwise
`triangleLift` is `0`); identifying each step with the theta integral requires an `IsArrow`
hypothesis on the step datum. Composing the first `j` lifts on forms of principal level at the
auxiliary places on `Y_0` gives `lowerChainUpTo`; at `j = m`,
`FramedHermitianSpace.toAlgebraicModularForm` gives `lowerChain`.

For a `(2 ^ D.e)`-fold twist `ξ` and a splitting character `υ` of some weight with trivial tame
part, that is, unramified at every finite place, right translation of `lowerChainUpTo` (and
`lowerChain`) by an integral point `k` whose reductions at the auxiliary and twist places are block
upper triangular with first block `s ∈ G` at the auxiliary places acts as `s` on the input times the
product over the level places and blocks `1, …, j` of `D.chainTamePart` on the diagonal block
determinants. In particular:
* `lowerChain` lands in `algebraicModularFormsOfLevel` for the level `D.chainLevel` and character
  `D.chainLevelChar`, yielding the restricted linear map `lowerChainAtLevel`;
* `lowerChain` is `G`-equivariant: for every `s ∈ G` there is an integral point on `Y_m` reducing
  to `diag(s, 1)` at the auxiliary places and to `1` at the twist places whose right translation
  intertwines `principalRep s`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainBlockNumber`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainFirstBlock`: the block numbering and base-block
  embedding on `D.GridIndex false 0 j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainStepLevel`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainLift`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainUpTo`: the step levels, individual lifts, and
  partial composites along `Y_0 → ⋯ → Y_j`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChain`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel`: the full lower chain read as algebraic
  modular forms on `Y_m`, and restricted to the level `D.chainLevel` and character
  `D.chainLevelChar`.
* `TauCeti.OneSidedBound.AdmissibleData.firstBlockLift`: a chosen integral point on `Y_m`
  reducing to `diag(s, 1)` at the auxiliary places and to `1` at the twist places.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainValue`: the full lower chain as a linear map into
  functions on `G_f(Y_m)`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.relIndex_lowerChainStepLevel`: the relative index of
  `D.lowerChainStepLevel ξ j` as a product of `GL` orders over the auxiliary and twist places.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainLift_of_isArrow`: for an arrow, `lowerChainLift`
  is `[K₀ : J_ξ(Y_j)]` times `IsArrow.formLift`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChain_eq_iff`: for the lower chain with Weil data,
  primitive fourth and seventh roots, rational-lattice invariant functionals and vertical grid
  characters trivial on norm-one principal ideles, equality with an algebraic modular form can
  be tested on its scalar coefficient. The final type is the dimension times the coefficient of
  a unit vector in a strongly continuous irreducible unitary representation, with Haar
  probability measure.
* `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_lowerChainUpTo_eq_smul`,
  `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_lowerChain_eq_smul`: action of block upper
  triangular integral points on the lower chain.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChain_mem_algebraicModularFormsOfLevel`: the lower
  chain lands in level `D.chainLevel` with character `D.chainLevelChar`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_eq_iff`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_eq_zero_iff`,
  `TauCeti.OneSidedBound.AdmissibleData.lowerChainAtLevel_injective_iff`: equality, vanishing and
  injectivity of `lowerChainAtLevel` reduce to `lowerChainUpTo` at stage `2 ^ D.e`.
* `TauCeti.OneSidedBound.AdmissibleData.residueProj_firstBlockLift`,
  `TauCeti.OneSidedBound.AdmissibleData.residueProj_firstBlockLift_eq_one`: the reductions of
  `firstBlockLift ξ s` at the auxiliary and twist places.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChain_principalRep`: `G`-equivariance of the
  lower chain, taking `principalRep s` to right translation by `firstBlockLift ξ s`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_lowerChain_principalRep_apply`: the same on values,
  with one family of integral points for all of `G`.

## Provenance

Adapted from `New.blockNumber`, `New.Data.liftY`, `New.Data.lowerChainUpTo`, `New.Data.lowerChain`,
`New.Data.formRep_lowerChainUpTo_eq_lowerChainUpTo_smul`, `New.Data.algFormRep_lowerChain`,
`New.Data.lowerChain_mem_levelSpace`, `New.Data.lowerChainAtLevel`, `New.Data.firstBlockLift`, and
`New.Data.lowerChain_principalRep` in `src/New/UpperBound/Objects/RowChain.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the lower
spaces are `D.gridSpace W 0 false 0 j` on `D.GridIndex false 0 j`, the archimedean types and final
unitary representation are parameters, and the target level and character are `D.chainLevel` and
`D.chainLevelChar`.

The identification by scalar coefficients follows `New.Data.lowerChain_eq_of_lowerChainUpTo_eq`
in [`grh-lean`, `New/UpperBound/Seesaw/SeesawIdentity.lean` at `72fead1`][lower-chain-seesaw].

[lower-chain-seesaw]:
  https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Seesaw/SeesawIdentity.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing Matrix MeasureTheory
open NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open TauCeti.integralAdelicUnitaryGroup (residuePi residuePi_apply residueProj)
open scoped InnerProductSpace NNReal NumberField.AdeleRing Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-! ### Block numbering and base-block embedding on `Y_j` -/

/-- The block number of an index of `Y_j = D.GridIndex false 0 j`: `0` on the base block of size
`3 ^ D.e'`, and `l + 1` on the `l`-th added block of length `5 * 3 ^ D.e'`. -/
def lowerChainBlockNumber (j : ℕ) : D.GridIndex false 0 j → ℕ
  | .inl _ => 0
  | .inr (.inl ⟨p, _⟩) => p.elim0
  | .inr (.inr ⟨l, _⟩) => l.val + 1

/-- Base indices have block number `0`. -/
@[simp]
theorem lowerChainBlockNumber_inl (j : ℕ)
    (n : Fin (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + false.toNat)) :
    D.lowerChainBlockNumber j (.inl n) = 0 :=
  (rfl)

/-- Added block indices have block number `l + 1`. -/
@[simp]
theorem lowerChainBlockNumber_inr_inr (j : ℕ) (l : Fin j) (b : Fin (5 * 3 ^ D.e' - false.toNat)) :
    D.lowerChainBlockNumber j (.inr (.inr (l, b))) = l.val + 1 :=
  (rfl)

/-- The embedding of `Y_0 = D.GridIndex false 0 0` into `Y_j = D.GridIndex false 0 j` as block `0`.
-/
def lowerChainFirstBlock (j : ℕ) : D.GridIndex false 0 0 ↪ D.GridIndex false 0 j :=
  Function.Embedding.sumMap (.refl _) .ofIsEmpty

/-- On base indices, `lowerChainFirstBlock` is the identity. -/
@[simp]
theorem lowerChainFirstBlock_inl (j : ℕ)
    (n : Fin (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e + false.toNat)) :
    D.lowerChainFirstBlock j (.inl n) = .inl n :=
  (rfl)

/-- At `j = 0`, `lowerChainFirstBlock 0` is the identity. -/
@[simp]
theorem lowerChainFirstBlock_zero_apply (a : D.GridIndex false 0 0) :
    D.lowerChainFirstBlock 0 a = a := by
  rcases a with n | ⟨p, _⟩ | ⟨p, _⟩
  · rfl
  all_goals exact p.elim0

/-- An index of `Y_j` has block number `0` iff it lies in the range of `lowerChainFirstBlock j`. -/
theorem lowerChainBlockNumber_eq_zero_iff (j : ℕ) (a : D.GridIndex false 0 j) :
    D.lowerChainBlockNumber j a = 0 ↔ a ∈ Set.range (D.lowerChainFirstBlock j) := by
  rcases a with n | ⟨p, _⟩ | ⟨l, b⟩
  · exact ⟨fun _ ↦ ⟨.inl n, rfl⟩, fun _ ↦ rfl⟩
  · exact p.elim0
  · refine ⟨fun h ↦ ?_, ?_⟩
    · rw [lowerChainBlockNumber_inr_inr] at h
      exact (Nat.succ_ne_zero _ h).elim
    rintro ⟨a | ⟨p, _⟩ | ⟨p, _⟩, h⟩
    · simp [lowerChainFirstBlock] at h
    all_goals exact p.elim0

/-- `GridIndex.castSucc` preserves block numbers. -/
@[simp]
theorem lowerChainBlockNumber_castSucc (j : ℕ) (a : D.GridIndex false 0 j) :
    D.lowerChainBlockNumber (j + 1)
      (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
        (5 * 3 ^ D.e') 0 j a) = D.lowerChainBlockNumber j a := by
  rcases a with n | ⟨p, _⟩ | ⟨l, b⟩
  · rw [ThetaLift.GridIndex.castSucc_apply]
    rfl
  · exact p.elim0
  · rw [ThetaLift.GridIndex.castSucc_apply]
    rfl

/-- `GridIndex.castSucc` after `lowerChainFirstBlock j` is `lowerChainFirstBlock (j + 1)`. -/
@[simp]
theorem castSucc_lowerChainFirstBlock (j : ℕ) (a : D.GridIndex false 0 0) :
    ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e') 0 j
      (D.lowerChainFirstBlock j a) = D.lowerChainFirstBlock (j + 1) a := by
  rcases a with n | ⟨p, _⟩ | ⟨p, _⟩
  · rw [lowerChainFirstBlock_inl, lowerChainFirstBlock_inl, ThetaLift.GridIndex.castSucc_apply]
    rfl
  all_goals exact p.elim0

/-- Every index of `Y_j` has block number at most `j`. -/
private theorem lowerChainBlockNumber_le (j : ℕ) (a : D.GridIndex false 0 j) :
    D.lowerChainBlockNumber j a ≤ j := by
  rcases a with _ | ⟨p, _⟩ | ⟨l, _⟩
  · exact Nat.zero_le j
  · exact p.elim0
  · exact l.isLt

/-- The range of `GridIndex.castSucc` in `Y_{j + 1}` consists of the indices outside the last
block `j + 1`. -/
private theorem mem_range_castSucc_iff (j : ℕ) (a : D.GridIndex false 0 (j + 1)) :
    a ∈ Set.range (ThetaLift.GridIndex.castSucc false
        (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e') 0 j) ↔
      D.lowerChainBlockNumber (j + 1) a ≠ j + 1 := by
  refine ⟨?_, fun ha ↦ ?_⟩
  · rintro ⟨b, rfl⟩
    rw [lowerChainBlockNumber_castSucc]
    exact (Nat.lt_succ_of_le (D.lowerChainBlockNumber_le j b)).ne
  · rcases a with n | ⟨p, _⟩ | ⟨l, b⟩
    · exact ⟨.inl n, by simp [ThetaLift.GridIndex.castSucc_apply]⟩
    · exact p.elim0
    · obtain ⟨l', rfl⟩ := Fin.exists_castSucc_eq.mpr fun hl : l = Fin.last j ↦
        ha (by rw [hl, lowerChainBlockNumber_inr_inr, Fin.val_last])
      exact ⟨.inr (.inr (l', b)), by simp [ThetaLift.GridIndex.castSucc_apply]⟩

private theorem mul_submatrix_one_castSucc_of_blockTriangular {R : Type*} [CommRing R] {j : ℕ}
    {M : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R}
    (hM : M.BlockTriangular (D.lowerChainBlockNumber (j + 1))) :
    M * (1 : Matrix _ _ R).submatrix id
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j) =
      (1 : Matrix _ _ R).submatrix id
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j) *
      M.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j) := by
  set f := ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') 0 j
  conv_lhs => rw [Matrix.mul_submatrix_id_left, Matrix.mul_one, ← Matrix.one_mul M]
  exact Matrix.submatrix_mul_of_injective_right
    (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R) M id f f f.injective
    fun a c hac ↦ by
    rw [D.mem_range_castSucc_iff]
    intro ha
    exact hac (hM (by
      rw [lowerChainBlockNumber_castSucc, ha]
      exact Nat.lt_succ_of_le (D.lowerChainBlockNumber_le j c)))

private theorem det_eq_det_submatrix_castSucc_mul {R : Type*} [CommRing R] {j : ℕ}
    {M : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R}
    (hM : M.BlockTriangular (D.lowerChainBlockNumber (j + 1))) :
    M.det = (M.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)).det *
      (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (j + 1)).det := by
  set f := ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') 0 j
  rw [M.twoBlockTriangular_det' (fun a ↦ D.lowerChainBlockNumber (j + 1) a = j + 1)
      (fun a ha c hc ↦ hM (by
        have hle := D.lowerChainBlockNumber_le (j + 1) c
        omega)),
    mul_comm, Matrix.det_submatrix_eq_of_range_eq f.injective
      (s := {a | ¬ D.lowerChainBlockNumber (j + 1) a = j + 1})
      (Set.ext fun a ↦ D.mem_range_castSucc_iff j a) M,
    Matrix.toSquareBlock_def, Matrix.toBlock_def, Matrix.toBlock_def]
  -- The two sides now differ only in the coercion of `{a | ¬ p a}` to the subtype `{a // ¬ p a}`.
  rfl

private theorem det_toSquareBlock_submatrix_castSucc {R : Type*} [CommRing R] {j : ℕ}
    (M : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R) (l : Fin j) :
    ((M.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)).toSquareBlock (D.lowerChainBlockNumber j) (l.val + 1)).det =
      (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (l.val + 1)).det := by
  set f := ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') 0 j
  let g : {a : D.GridIndex false 0 j // D.lowerChainBlockNumber j a = l.val + 1} →
      D.GridIndex false 0 (j + 1) := f ∘ Subtype.val
  have hg : Function.Injective g := f.injective.comp Subtype.val_injective
  rw [Matrix.det_toSquareBlock_eq_det_submatrix hg M fun a ↦ ?_]
  · rw [Matrix.toSquareBlock_def, Matrix.toBlock_def, Matrix.submatrix_submatrix]
  · constructor
    · intro ha
      obtain ⟨b, rfl⟩ := (D.mem_range_castSucc_iff j a).mpr (by omega)
      exact ⟨⟨b, by rwa [lowerChainBlockNumber_castSucc] at ha⟩, rfl⟩
    · rintro ⟨⟨b, hb⟩, rfl⟩
      simpa [g, f] using hb

/-! ### The lower chain of lifts -/

variable [IsCMField (P.hostField (22 * D.e))]

/-- Short-circuit for instance search over the host field. -/
private local instance instOpensMeasurableSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*}
    [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) :
    OpensMeasurableSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-- Short-circuit for instance search over the host field. -/
private local instance instBorelSpaceInfiniteAdelicUnitaryGroupHost {ι : Type*} [Fintype ι]
    [DecidableEq ι] (s : ι → ℤˣ) :
    BorelSpace (infiniteAdelicUnitaryGroup (P.hostField (22 * D.e)) s) :=
  inferInstance

/-- The level `J_ξ(Y_j)` of step `j` of the lower chain: integral points of `U(Y_j)` reducing to
`1` at every auxiliary place of `D` and every place of the modulus of `ξ`. -/
def lowerChainStepLevel {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ) :
    Subgroup (finiteAdelicUnitaryGroup E (D.GridIndex false 0 j)) :=
  residueLevel E (D.GridIndex false 0 j)
    (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus) ⊥

/-- Unfolding lemma for `lowerChainStepLevel`. -/
theorem lowerChainStepLevel_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ) :
    D.lowerChainStepLevel ξ j = residueLevel E (D.GridIndex false 0 j)
      (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus) ⊥ := (rfl)

/-- Membership in `D.lowerChainStepLevel ξ j`: `g` is integral and reduces to `1` at every
auxiliary place of `D` and every place of `ξ.modulus`. -/
theorem mem_lowerChainStepLevel_iff {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ)
    {g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 j)} :
    g ∈ D.lowerChainStepLevel ξ j ↔
      ∃ hg : g ∈ integralAdelicUnitaryGroup E (D.GridIndex false 0 j),
        (∀ w ∈ D.auxiliaryPrimePlaces, residueProj E _ w ⟨g, hg⟩ = 1) ∧
        (∀ w ∈ ξ.modulus, residueProj E _ w ⟨g, hg⟩ = 1) := by
  rw [lowerChainStepLevel_def, mem_residueLevel_iff]
  simp only [Subgroup.mem_bot, funext_iff, Sum.forall, residuePi_apply, Pi.one_apply,
    Subtype.forall]
  -- `columnFixingPlaces` at `.inl w` and `.inr w` is `w`, on which the residue groups depend.
  exact Iff.rfl

/-- The relative index of the step level `D.lowerChainStepLevel ξ j` in `K₀` is the product of
`|GL(Y_j, 𝔽_w)|` over the auxiliary places and the twist places `ξ.modulus`. -/
theorem relIndex_lowerChainStepLevel {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ) :
    (D.lowerChainStepLevel ξ j).relIndex
        (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (GL (D.GridIndex false 0 j)
          (ResidueField (HeightOneSpectrum.adicCompletionIntegers E
            (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i)))) := by
  rw [lowerChainStepLevel_def,
    relIndex_residueLevel
      (ThetaLift.columnFixingPlaces_injective (D.disjoint_auxiliaryPrimePlaces_modulus ξ))
      (D.conjPlace_ne_columnFixingPlaces ξ),
    Subgroup.index_bot, Nat.card_pi]

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- **Lift `j + 1` of the lower chain**, from forms on `Y_j` to forms on `Y_{j + 1}`: the index
`[K₀ : J_ξ(Y_j)]` times `triangleLift` at row `0` of the triangle `false`. -/
def lowerChainLift {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors θ) :
    TriangleForm W T false 0 j →ₗ[ℂ] TriangleForm W T false 0 (j + 1) :=
  (((D.lowerChainStepLevel ξ j).relIndex
    (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) : ℕ) : ℂ) •
    triangleLift h₄ h₇ W T false 0 j υ ξ hχ hθ

/-- Unfolding lemma for `lowerChainLift`. -/
theorem lowerChainLift_def {m : ℕ} (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors θ) :
    lowerChainLift h₄ h₇ W T j υ ξ hχ hθ =
      (((D.lowerChainStepLevel ξ j).relIndex
        (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) : ℕ) : ℂ) •
        triangleLift h₄ h₇ W T false 0 j υ ξ hχ hθ := (rfl)

/-- When the datum of step `j` is an arrow for `T`, `lowerChainLift` is `[K₀ : J_ξ(Y_j)]` times
the theta lift `IsArrow.formLift`. -/
@[simp]
theorem lowerChainLift_of_isArrow {m : ℕ} {j : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m}
    {hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1}
    {θ : W.spaceOfData (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ}
    {hθ : ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors θ}
    (h_arr : (triangleKernel h₄ h₇ W false 0 j υ ξ hχ hθ).IsArrow (triangleMeasure W T false 0 j)
      (T.μ false 0 j) (T.μ false 0 (j + 1)) (T.e false 0 j) (T.e false 0 (j + 1))
      (triangleDatum W false 0 j ξ)) :
    lowerChainLift h₄ h₇ W T j υ ξ hχ hθ =
      (((D.lowerChainStepLevel ξ j).relIndex
        (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) : ℕ) : ℂ) • h_arr.formLift := by
  rw [lowerChainLift_def, triangleLift_of_isArrow _ _ _ _ h_arr]

/-- **The partial lower chain**: the composite of the first `j` lifts along `Y_0 → ⋯ → Y_j`,
starting from forms of principal level at the auxiliary places on `Y_0`. -/
def lowerChainUpTo {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (j : ℕ) :
    (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      TriangleForm W T false 0 j :=
  Nat.rec
    (motive := fun j ↦
      (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
          (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
        TriangleForm W T false 0 j)
    (Submodule.subtype _)
    (fun j f ↦ lowerChainLift h₄ h₇ W T j υ ξ (hχ j) (hθ j) ∘ₗ f) j

/-- At `j = 0`, `lowerChainUpTo` is the inclusion of principal forms into `TriangleForm`. -/
@[simp]
theorem lowerChainUpTo_zero {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ 0 = Submodule.subtype _ :=
  (rfl)

/-- `lowerChainUpTo` at `j + 1` applies `lowerChainLift` after `lowerChainUpTo` at `j`. -/
@[simp]
theorem lowerChainUpTo_succ {m : ℕ} (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (j : ℕ) :
    lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (j + 1) =
      lowerChainLift h₄ h₇ W T j υ ξ (hχ j) (hθ j) ∘ₗ lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ j :=
  (rfl)

/-! ### Equivariance under block upper triangular integral points -/

omit [DecidableEq (InfinitePlace E)] in
/-- Evaluation of `pairCharacter` for step `j` of the lower chain on integral points `(u, k)`. -/
theorem pairCharacter_lowerChainStep [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (j : ℕ) {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (u : integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (j + 1))) :
    (WeilData.pairCharacter (D.gridSign false 0 0 j) (D.gridSign false 0 0 (j + 1))
        (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex false 0 j)) (hχ _))
        (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex false 0 (j + 1))) (hχ _))
        (adelicUnitaryGroup.ofFinite E _ u.val, adelicUnitaryGroup.ofFinite E _ k.val) : ℂ) =
      ∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
        (D.chainTamePart ξ (j + 1) w
          (GeneralLinearGroup.det (residueProj E _ w k) *
            (GeneralLinearGroup.det (residueProj E _ w u))⁻¹) : ℂ) := by
  have hdet (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) (r : ℕ)
      (g : integralAdelicUnitaryGroup E ι) :
      ((D.gridAutChar υ ξ true j r (hχ r)).val
          (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g.val)) : ℂ) =
        Circle.coeHom (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus),
          D.chainTamePart ξ (j + 1) w.val (GeneralLinearGroup.det (residueProj E ι w.val g))) := by
    have hwr := D.hasWeightTamePart_gridChar_of_weight ξ hυ true j r
      (Finset.subset_union_left (s₂ := ξ.modulus)) fun _ ↦ Finset.subset_union_right
    rw [gridAutChar_def, coe_circleNormOneAutomorphicCharacter_apply]
    have hEq : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g.val) =
        finiteAdelicUnitaryGroup.detNormOne E ι g.val :=
      Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _)
    rw [hEq, hwr.apply_detNormOne g]
    exact (Circle.coeHom_apply _).symm.trans (congrArg Circle.coeHom
      (Finset.prod_congr rfl fun w _ ↦ by rw [D.gridTamePart_eq_chainTamePart ξ j w]))
  rw [WeilData.pairCharacter_apply, Units.val_mul, Units.val_inv_eq_inv_val]
  dsimp only
  rw [hdet (D.GridIndex false 0 (j + 1)) (D.gridSign false 0 0 (j + 1))
        (Fintype.card (D.GridIndex false 0 j)) k,
      hdet (D.GridIndex false 0 j) (D.gridSign false 0 0 j)
        (Fintype.card (D.GridIndex false 0 (j + 1))) u,
      ← map_inv Circle.coeHom, ← map_mul Circle.coeHom,
      ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, map_prod]
  refine (Finset.prod_coe_sort (D.auxiliaryPrimePlaces ∪ ξ.modulus)
      (fun w ↦ Circle.coeHom (D.chainTamePart ξ (j + 1) w
          (GeneralLinearGroup.det (residueProj E _ w k)) *
        (D.chainTamePart ξ (j + 1) w
          (GeneralLinearGroup.det (residueProj E _ w u)))⁻¹))).trans
    (Finset.prod_congr rfl fun w _ ↦ ?_)
  rw [← map_inv, ← map_mul]
  exact Circle.coeHom_apply _

omit [DecidableEq (InfinitePlace E)] in
/-- If `k ∈ K₀(Y_{j + 1})` is block upper triangular at every auxiliary and twist place and
`k' ∈ K₀(Y_j)` has reductions equal to the upper-left corner of `k`, then `k` and `k'` intertwine
`GridIndex.castSucc` modulo `D.triangleRayModulus false ξ`. -/
private theorem intertwines_castSucc_of_blockTriangular [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ)
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (j + 1)))
    (k' : integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber (j + 1)))
    (hk'_proj : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k').val = (residueProj E _ w k).val.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)) :
    (integralAdelicUnitaryReduction E _ (D.triangleRayModulus false ξ).finitePart k).val *
      (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix id
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j) =
    (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix id
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j) *
      (integralAdelicUnitaryReduction E _ (D.triangleRayModulus false ξ).finitePart k').val := by
  set f := ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') 0 j
  rw [triangleRayModulus_finitePart, triangleModulus_false]
  refine D.matrix_eq_of_forall_quotientCompletedIdealResidue_eq ξ fun w hw ↦ ?_
  have hle := (D.twistModulus_le_asIdeal_iff ξ one_ne_zero w).mpr hw
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_submatrix_one]
  simp only [← GeneralLinearGroup.val_map_apply,
    ← integralAdelicUnitaryGroup.residueProj_eq_map_integralAdelicUnitaryReduction hle]
  rw [hk'_proj w hw]
  exact D.mul_submatrix_one_castSucc_of_blockTriangular (h_tri w hw)

omit [DecidableEq (InfinitePlace E)] in
/-- Given `k ∈ K₀(Y_{j + 1})` with block upper triangular reductions at the auxiliary and twist
places whose block `0` at the auxiliary places is `s`, lift the upper-left corner to an integral
point `k' ∈ K₀(Y_j)` intertwining `GridIndex.castSucc` modulo `D.triangleRayModulus false ξ`. -/
private theorem exists_lowerChain_corner [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (j : ℕ)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (j + 1)))
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber (j + 1)))
    (h_first : ∀ w : D.auxiliaryPrimePlaces,
      (residueProj E _ w.val k).val.submatrix (D.lowerChainFirstBlock (j + 1))
        (D.lowerChainFirstBlock (j + 1)) = (s w).val) :
    ∃ k' : integralAdelicUnitaryGroup E (D.GridIndex false 0 j),
      (∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
        (residueProj E _ w k').val = (residueProj E _ w k).val.submatrix
          (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
            (5 * 3 ^ D.e') 0 j)
          (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
            (5 * 3 ^ D.e') 0 j)) ∧
      (∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
        (residueProj E _ w k').val.BlockTriangular (D.lowerChainBlockNumber j)) ∧
      (∀ w : D.auxiliaryPrimePlaces,
        (residueProj E _ w.val k').val.submatrix (D.lowerChainFirstBlock j)
          (D.lowerChainFirstBlock j) = (s w).val) ∧
      (integralAdelicUnitaryReduction E _ (D.triangleRayModulus false ξ).finitePart k).val *
        (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix id
          (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
            (5 * 3 ^ D.e') 0 j) =
      (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix id
          (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
            (5 * 3 ^ D.e') 0 j) *
        (integralAdelicUnitaryReduction E _ (D.triangleRayModulus false ξ).finitePart k').val := by
  set f := ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
    (5 * 3 ^ D.e') 0 j
  have hA_unit (w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus)) :
      IsUnit ((residueProj E _ w.val k).val.submatrix f f).det := by
    have hdet := D.det_eq_det_submatrix_castSucc_mul (h_tri w.val w.prop)
    have hu : IsUnit (residueProj E _ w.val k).val.det := (residueProj E _ w.val k).det.isUnit
    rw [hdet] at hu
    exact isUnit_of_mul_isUnit_left hu
  let g' (w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus)) :
      GL (D.GridIndex false 0 j) (ResidueField (w.val.adicCompletionIntegers E)) :=
    GeneralLinearGroup.mkOfDetNeZero _ (hA_unit w).ne_zero
  have hsurj : Function.Surjective
      (residuePi E (D.GridIndex false 0 j)
        (fun w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus) ↦ w.val)) :=
    integralAdelicUnitaryGroup.residuePi_surjective Subtype.val_injective fun v w ↦
      D.conjPlace_ne_of_mem_union ξ (Finset.mem_union.mp v.prop) (Finset.mem_union.mp w.prop)
  obtain ⟨k', hk'⟩ := hsurj g'
  have hk'_proj (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus) :
      (residueProj E _ w k').val = (residueProj E _ w k).val.submatrix f f := by
    have h := congrFun hk' ⟨w, hw⟩
    simp only [residuePi_apply] at h
    rw [h, GeneralLinearGroup.val_mkOfDetNeZero]
  refine ⟨k', hk'_proj, fun w hw ↦ ?_, fun w ↦ ?_,
    D.intertwines_castSucc_of_blockTriangular ξ j k k' h_tri hk'_proj⟩
  · rw [hk'_proj w hw]
    simpa [f, Function.comp_def, lowerChainBlockNumber_castSucc] using
      (h_tri w hw).submatrix (f := f)
  · rw [hk'_proj w.val (Finset.mem_union_left _ w.prop), Matrix.submatrix_submatrix]
    simpa [f, Function.comp_def, castSucc_lowerChainFirstBlock] using h_first w

omit [DecidableEq (InfinitePlace E)] in
/-- Combining the last-block factor from `pairCharacter_lowerChainStep` with the product over
blocks `1, …, j` gives the product over blocks `1, …, j + 1`. -/
private theorem prod_chainTamePart_succ [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (j : ℕ)
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (j + 1)))
    (k' : integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber (j + 1)))
    (hk'_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k').val.BlockTriangular (D.lowerChainBlockNumber j))
    (hk'_proj : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k').val = (residueProj E _ w k).val.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)) :
    (∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
        (D.chainTamePart ξ (j + 1) w
          (GeneralLinearGroup.det (residueProj E _ w k) *
            (GeneralLinearGroup.det (residueProj E _ w k'))⁻¹) : ℂ)) *
      (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin j,
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber j) (l.val + 1)
            ⟨residueProj E _ w.val k',
              mem_blockTriangularGroup_iff.mpr (hk'_tri w.val w.prop)⟩)) : ℂ)) =
      ∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (j + 1),
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (j + 1)) (l.val + 1)
            ⟨residueProj E _ w.val k,
              mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) : ℂ) := by
  rw [← Finset.prod_coe_sort (D.auxiliaryPrimePlaces ∪ ξ.modulus), mul_comm,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    refine congrArg (fun u ↦ (D.chainTamePart ξ (l.val + 1) w.val u : ℂ)) ?_
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply,
      BlockTriangularGroup.coe_diagBlock, BlockTriangularGroup.coe_diagBlock, hk'_proj w.val w.prop]
    exact D.det_toSquareBlock_submatrix_castSucc (residueProj E _ w.val k).val l
  · refine congrArg (fun u ↦ (D.chainTamePart ξ (j + 1) w.val u : ℂ)) ?_
    apply Units.ext
    have hdet := D.det_eq_det_submatrix_castSucc_mul (h_tri w.val w.prop)
    have hu : ((residueProj E _ w.val k').val).det ≠ 0 := (residueProj E _ w.val k').det.ne_zero
    rw [Units.val_mul, Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply,
      GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply,
      BlockTriangularGroup.coe_diagBlock, hdet, ← hk'_proj w.val w.prop]
    have hmul : ∀ a b : ResidueField (w.val.adicCompletionIntegers E), a ≠ 0 →
        (a * b) * a⁻¹ = b := fun a b ha ↦ by
      rw [mul_comm a b]
      exact mul_inv_cancel_right₀ ha b
    exact hmul _ _ hu

/-- **Block upper triangular equivariance of `lowerChainUpTo`.** Let `k ∈ K₀(Y_j)` have block
upper triangular reductions at every `w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` whose block `0`
at the auxiliary places is `s ∈ G`. Then `k` acts on `lowerChainUpTo j y` as `s` on `y`,
multiplied by the product over `w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` and `l < j` of
`D.chainTamePart ξ (l + 1) w` on the determinant of diagonal block `l + 1` of `k mod w`. -/
theorem toRepresentation_lowerChainUpTo_eq_smul [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (j : ℕ)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 j))
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber j))
    (h_first : ∀ w : D.auxiliaryPrimePlaces,
      (residueProj E _ w.val k).val.submatrix (D.lowerChainFirstBlock j)
        (D.lowerChainFirstBlock j) = (s w).val) :
    ((D.gridSpace W 0 false 0 j).formsOfType (T.μ false 0 j) (T.e false 0 j)).toRepresentation
        k.val (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ j y) =
      (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin j,
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber j) (l.val + 1)
            ⟨residueProj E _ w.val k, mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) :
          ℂ)) •
      lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ j
        ((D.gridSpace W 0 false 0 0).principalRep (T.μ false 0 0) (T.e false 0 0)
          (D.residuePi_auxiliaryPrimePlaces_surjective _) s y) := by
  induction j with
  | zero =>
    have hred : residuePi E _ (fun w : D.auxiliaryPrimePlaces ↦ w.val) k = s := by
      ext w a b
      simpa [residuePi_apply, lowerChainFirstBlock_zero_apply] using
        congrFun (congrFun (h_first w) a) b
    rw [Finset.prod_eq_one (fun _ _ ↦ Fin.prod_univ_zero _), one_smul, lowerChainUpTo_zero,
      Submodule.coe_subtype, ← hred]
    exact (FramedHermitianSpace.coe_principalRep_apply_residuePi
      (D.residuePi_auxiliaryPrimePlaces_surjective _) k y).symm
  | succ j ih =>
    obtain ⟨k', hk'_proj, hk'_tri, hk'_first, hinter⟩ :=
      D.exists_lowerChain_corner ξ j s k h_tri h_first
    have hstep := toRepresentation_triangleLift_eq_smul h₄ h₇ W T (hχ := hχ j) (hθ := hθ j)
      k'.prop k.prop hinter (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ j y)
    have hih := ih k' hk'_tri hk'_first
    simp only [lowerChainUpTo_succ, LinearMap.comp_apply, lowerChainLift_def, LinearMap.smul_apply,
      map_smul]
    rw [hstep, hih, map_smul]
    simp only [smul_smul]
    -- Row `0` of the triangle `false` uses the characters `gridChar υ ξ (!false) (j + 0)`.
    dsimp only [Bool.not, Nat.add_zero]
    rw [D.pairCharacter_lowerChainStep j hυ ξ (hχ j) k' k,
      D.prod_chainTamePart_succ ξ j k k' h_tri hk'_tri hk'_proj,
      mul_comm (((D.lowerChainStepLevel ξ j).relIndex _ : ℕ) : ℂ)]

/-! ### The full lower chain as algebraic modular forms on `Y_m` -/

section Algebraic

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {v : W'}

include h₄ h₇ in
/-- **The lower chain `Θ_ξ` read as algebraic modular forms on `Y_m`**, when the final type on
`Y_m` is `d ⟪v, π(·) v⟫` for the Haar probability measure of the compact archimedean group. -/
def lowerChain {m : ℕ}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms (A := ℂ) (W := W')
        π.toRepresentation).toSubmodule :=
  (@FramedHermitianSpace.toAlgebraicModularForm E _ _ _ _ _ _ _ W' _ _
      (D.gridSpace W 0 false 0 (2 ^ D.e)) π v inferInstance inferInstance inferInstance
      inferInstance hπ hu hi hv) ∘ₗ
    (LinearEquiv.ofEq (R := ℂ)
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType (T.μ false 0 (2 ^ D.e))
        (T.e false 0 (2 ^ D.e))).toSubmodule
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType
        (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
        (fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)).toSubmodule
      (by rw [hμ, he])).toLinearMap ∘ₗ
    lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e)

/-- The lower chain read as a linear map into functions `G_f(Y_m) → W'`: it takes `y` to the
underlying function of the algebraic modular form `lowerChain y`. -/
def lowerChainValue {m : ℕ}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)) → W' :=
  Submodule.subtype _ ∘ₗ Submodule.subtype _ ∘ₗ lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ

/-- The value of `lowerChainValue y` at `g` is the value of the form `lowerChain y` at `g`. -/
@[simp]
theorem lowerChainValue_apply {m : ℕ}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (g : finiteAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e))) :
    lowerChainValue h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y g =
      (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val.val g := (rfl)

/-- The scalar coefficient of `lowerChain y` with `v` is the underlying automorphic function of
`lowerChainUpTo` at the final stage `2 ^ D.e`. -/
@[simp]
theorem scalarCoefficient_lowerChain {m : ℕ}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (D.gridSpace W 0 false 0 (2 ^ D.e)).scalarCoefficient π v
        (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y) =
      (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y).val := by
  dsimp only [lowerChain, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [FramedHermitianSpace.scalarCoefficient_toAlgebraicModularForm, LinearEquiv.coe_ofEq_apply]

/-- Fix primitive fourth and seventh roots in the host field, Weil data `W`, and archimedean
chain types `T`. Let the final type be the dimension times the matrix coefficient of a unit vector
`v` for a strongly continuous irreducible unitary representation `π`, with Haar probability
measure. Let `υ` be the splitting character and `ξ` an `m`-fold twist whose vertical grid
characters (`c = true`) are trivial on norm-one principal ideles. For rational-lattice invariant
functionals `θ`, the algebraic lower-chain lift
of a principal-level form `y` equals the algebraic form `φ` exactly when the final automorphic
lift of `y` equals the scalar coefficient of `φ` at `v`. -/
theorem lowerChain_eq_iff {m : ℕ}
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (φ : ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms
      π.toRepresentation).toSubmodule) :
    lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y = φ ↔
      (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y).val =
        (D.gridSpace W 0 false 0 (2 ^ D.e)).scalarCoefficient π v φ := by
  dsimp only [lowerChain, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [FramedHermitianSpace.toAlgebraicModularForm_eq_iff, LinearEquiv.coe_ofEq_apply]

/-- **Block upper triangular equivariance of `lowerChain`.** Let `k ∈ K₀(Y_m)` have block upper
triangular reductions at every `w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` whose block `0` at the
auxiliary places is `s ∈ G`. Then right translation by `k` on `lowerChain y` equals
`lowerChain (s · y)` times the product over `w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` and `l < m`
of `D.chainTamePart ξ (l + 1) w` on the determinant of diagonal block `l + 1` of `k mod w`. -/
theorem toRepresentation_lowerChain_eq_smul [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val))
    (k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)))
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber (2 ^ D.e)))
    (h_first : ∀ w : D.auxiliaryPrimePlaces,
      (residueProj E _ w.val k).val.submatrix (D.lowerChainFirstBlock (2 ^ D.e))
        (D.lowerChainFirstBlock (2 ^ D.e)) = (s w).val) :
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms (A := ℂ) (W := W')
        π.toRepresentation).toRepresentation
        k.val (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y) =
      (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (2 ^ D.e),
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
            ⟨residueProj E _ w.val k, mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) :
          ℂ)) •
      lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ
        ((D.gridSpace W 0 false 0 0).principalRep (T.μ false 0 0) (T.e false 0 0)
          (D.residuePi_auxiliaryPrimePlaces_surjective _) s y) := by
  let eCast := LinearEquiv.ofEq (R := ℂ)
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType (T.μ false 0 (2 ^ D.e))
      (T.e false 0 (2 ^ D.e))).toSubmodule
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType
      (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
      (fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)).toSubmodule
    (by rw [hμ, he])
  have hcast : ∀ z : TriangleForm W T false 0 (2 ^ D.e),
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType
        (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
        (fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)).toRepresentation k.val (eCast z) =
        eCast (((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType (T.μ false 0 (2 ^ D.e))
          (T.e false 0 (2 ^ D.e))).toRepresentation k.val z) := fun z ↦ by
    apply Subtype.ext
    rw [Subrepresentation.coe_toRepresentation_apply, LinearEquiv.coe_ofEq_apply,
      LinearEquiv.coe_ofEq_apply, Subrepresentation.coe_toRepresentation_apply]
  have htoAlg := FramedHermitianSpace.toAlgebraicModularForm_toRepresentation
    (V := D.gridSpace W 0 false 0 (2 ^ D.e)) (π := π) (v := v) hπ hu hi hv k.val
    (eCast (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y))
  dsimp only [lowerChain, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← htoAlg, hcast,
    toRepresentation_lowerChainUpTo_eq_smul h₄ h₇ W T hυ ξ hχ θ hθ (2 ^ D.e) s y k h_tri h_first,
    map_smul, map_smul]

omit [DecidableEq (InfinitePlace E)] in
/-- On an element `k` of `D.chainLevel`, the product of `D.chainTamePart` over
`D.auxiliaryPrimePlaces ∪ ξ.modulus` and `l < 2 ^ D.e` equals `D.chainLevelChar`. -/
private theorem prod_chainTamePart_eq_chainLevelChar [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (k : D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
    (h : integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)))
    (hh : h.val = k.val)
    (hC : ∀ w ∈ D.auxiliaryPrimePlaces, residueProj E _ w h = 1)
    (h_tri : ∀ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus,
      (residueProj E _ w h).val.BlockTriangular (D.lowerChainBlockNumber (2 ^ D.e))) :
    (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (2 ^ D.e),
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
            ⟨residueProj E _ w.val h, mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) :
          ℂ)) =
      D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ k := by
  have hsplit (F : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus) → ℂ) : ∏ w, F w =
      (∏ w : D.auxiliaryPrimePlaces, F ⟨w.val, Finset.mem_union_left _ w.prop⟩) *
        ∏ w : ξ.modulus, F ⟨w.val, Finset.mem_union_right _ w.prop⟩ := by
    rw [← (Equiv.Finset.union _ _ (D.disjoint_auxiliaryPrimePlaces_modulus ξ)).prod_comp,
      Fintype.prod_sum_type]
    simp only [Equiv.Finset.union_inl, Equiv.Finset.union_inr]
  rw [hsplit]
  dsimp only
  rw [Finset.prod_eq_one fun w _ ↦ Finset.prod_eq_one fun l _ ↦ ?_,
    one_mul, chainLevelChar_apply]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hres : (⟨residueProj E _ w.val h, mem_blockTriangularGroup_iff.mpr
        (h_tri w.val (Finset.mem_union_right _ w.prop))⟩ :
        blockTriangularGroup _ (D.lowerChainBlockNumber (2 ^ D.e))) =
        ThetaLift.lastLevelResidue w k := by
      apply Subtype.ext
      refine ((ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := D.lowerChainBlockNumber (2 ^ D.e)) w k).trans ?_).symm
      exact congrArg (residueProj E _ w.val) (Subtype.ext hh.symm)
    rw [Fin.prod_univ_eq_prod_range (fun l ↦ (D.chainTamePart ξ (l + 1) w.val
        (GeneralLinearGroup.det (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e))
          (l + 1) ⟨residueProj E _ w.val h,
            mem_blockTriangularGroup_iff.mpr (h_tri w.val (Finset.mem_union_right _ w.prop))⟩)) :
        ℂ)),
      Finset.prod_coe_sort (Finset.Icc 1 (2 ^ D.e)) (fun l ↦ (D.chainTamePart ξ l w.val
        (GeneralLinearGroup.det (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e))
          l (ThetaLift.lastLevelResidue w k))) : ℂ)),
      Finset.prod_Icc_one_eq_prod_range]
    simp_rw [hres]
  · have h1 : (⟨residueProj E _ w.val h, mem_blockTriangularGroup_iff.mpr
        (h_tri w.val (Finset.mem_union_left _ w.prop))⟩ : blockTriangularGroup _ _) = 1 :=
      Subtype.ext (hC w.val w.prop)
    rw [h1, map_one, map_one, map_one, Circle.coe_one]

/-- **Level and character of the lower chain.** Every image `lowerChain y` lies in the space of
algebraic modular forms on `Y_m` of level `D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ`
and character `D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ`. -/
theorem lowerChain_mem_algebraicModularFormsOfLevel
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val ∈
      (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel (A := ℂ) (W := W')
        π.toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) := by
  classical
  refine ((D.gridSpace W 0 false 0 (2 ^ D.e)).mem_algebraicModularFormsOfLevel_iff _).2
    ⟨(lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).prop,
      Representation.mem_weightSpace_coind_comp_subtype_iff.1
        (Representation.mem_weightSpace.2 fun k ↦ ?_)⟩
  obtain ⟨h, hh, hC, hQ⟩ := D.mem_chainLevel_iff.1 k.prop
  have h_tri (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus) :
      (residueProj E _ w h).val.BlockTriangular (D.lowerChainBlockNumber (2 ^ D.e)) := by
    rcases Finset.mem_union.1 hw with hwC | hwQ
    · rw [hC w hwC]
      exact Matrix.blockTriangular_one
    · exact hQ w hwQ
  have h_first (w : D.auxiliaryPrimePlaces) :
      (residueProj E _ w.val h).val.submatrix (D.lowerChainFirstBlock (2 ^ D.e))
        (D.lowerChainFirstBlock (2 ^ D.e)) =
        ((1 : ∀ _ : D.auxiliaryPrimePlaces, GL _ _) w).val := by
    rw [hC w.val w.prop, Units.val_one, Matrix.submatrix_one_embedding, Pi.one_apply,
      Units.val_one]
  have hact := toRepresentation_lowerChain_eq_smul h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
    1 y h h_tri h_first
  rw [map_one, one_apply_eq_self, D.prod_chainTamePart_eq_chainLevelChar ξ k h hh hC h_tri, hh]
    at hact
  exact Subrepresentation.toRepresentation_apply_coe.mp hact

include h₄ h₇ in
/-- **The lower chain restricted to its level and character**: the linear map into
`algebraicModularFormsOfLevel` for `D.chainLevel` and `D.chainLevelChar`. -/
def lowerChainAtLevel
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
        (fun w : D.auxiliaryPrimePlaces ↦ w.val) →ₗ[ℂ]
      (D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularFormsOfLevel (A := ℂ) (W := W')
        π.toRepresentation
        (D.chainLevel (D.lowerChainBlockNumber (2 ^ D.e)) ξ)
        (D.chainLevelChar (D.lowerChainBlockNumber (2 ^ D.e)) ξ) :=
  LinearMap.codRestrict _
    (Submodule.subtype _ ∘ₗ lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ)
    (fun y ↦ by
      rw [LinearMap.comp_apply, Submodule.coe_subtype]
      exact lowerChain_mem_algebraicModularFormsOfLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y)

/-- The underlying coinduced function of `lowerChainAtLevel y` is that of `lowerChain y`. -/
theorem coe_lowerChainAtLevel_apply
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y).val =
      (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val := by
  dsimp only [lowerChainAtLevel]
  rw [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.coe_subtype]

/-- Two images under `lowerChainAtLevel` agree if and only if their `lowerChainUpTo` scalar forms
at stage `2 ^ D.e` agree. -/
@[simp]
theorem lowerChainAtLevel_eq_iff
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (a b : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ a =
        lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ b ↔
      lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) a =
        lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) b := by
  rw [Subtype.ext_iff, coe_lowerChainAtLevel_apply, coe_lowerChainAtLevel_apply,
    ← Subtype.ext_iff, lowerChain_eq_iff, scalarCoefficient_lowerChain]
  simp only [DFunLike.coe_injective.eq_iff, Subtype.val_injective.eq_iff]

/-- `lowerChainAtLevel` vanishes on `x` if and only if `lowerChainUpTo` at stage `2 ^ D.e` vanishes
on `x`. -/
@[simp]
theorem lowerChainAtLevel_eq_zero_iff
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (x : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x = 0 ↔
      lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) x = 0 := by
  simpa only [map_zero] using
    lowerChainAtLevel_eq_iff h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ x 0

/-- `lowerChainAtLevel` is injective if and only if `lowerChainUpTo` at stage `2 ^ D.e` is
injective. -/
@[simp]
theorem lowerChainAtLevel_injective_iff
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    Function.Injective (lowerChainAtLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ) ↔
      Function.Injective (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e)) := by
  simp only [Function.Injective, lowerChainAtLevel_eq_iff]

omit [DecidableEq (InfinitePlace E)] in
/-- Lift `s ∈ G` to an integral point on `Y_m` reducing to `diag(s_w, 1)` at each auxiliary place
`w` and to `1` at each place of `ξ.modulus`. -/
private theorem exists_integral_extendGL_one {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :
    ∃ k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      (∀ w : D.auxiliaryPrimePlaces,
        residueProj E _ w.val k = (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w)) ∧
      (∀ w ∈ ξ.modulus, residueProj E _ w k = 1) := by
  have hsurj : Function.Surjective
      (residuePi E (D.GridIndex false 0 (2 ^ D.e))
        (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus)) :=
    integralAdelicUnitaryGroup.residuePi_surjective
      (ThetaLift.columnFixingPlaces_injective (D.disjoint_auxiliaryPrimePlaces_modulus ξ))
      (D.conjPlace_ne_columnFixingPlaces ξ)
  let g : ∀ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
      GL (D.GridIndex false 0 (2 ^ D.e))
        (ResidueField
          ((ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i).adicCompletionIntegers
            E))
    | .inl w => (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w)
    | .inr _ => 1
  obtain ⟨k, hk⟩ := hsurj g
  -- `columnFixingPlaces` reduces to `w` by definition on `.inl w` and `.inr ⟨w, hw⟩`
  -- (`columnFixingPlaces_inl` / `columnFixingPlaces_inr`), and the residue group type depends on it
  -- so it cannot be rewritten; `g` likewise reduces by its match on each branch.
  refine ⟨k, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · have h := congrFun hk (.inl w)
    rw [residuePi_apply] at h
    exact h
  · have h := congrFun hk (.inr ⟨w, hw⟩)
    rw [residuePi_apply] at h
    exact h

/-- A chosen integral point `k ∈ K₀(Y_m)` reducing to `diag(s_w, 1)` at each auxiliary place
`w` and to `1` at each place of `ξ.modulus`. For a `(2 ^ D.e)`-fold twist `ξ`, right
translation by it realises the action of `s ∈ G = ∏_w GL_r(𝔽_w)` on the lower chain when the
splitting character has trivial tame part at the auxiliary places (`lowerChain_principalRep`). -/
def firstBlockLift {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :
    integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)) :=
  (D.exists_integral_extendGL_one ξ s).choose

omit [DecidableEq (InfinitePlace E)] in
/-- `firstBlockLift ξ s` reduces to `extendGL (s w)` at each auxiliary place `w`. -/
@[simp]
theorem residueProj_firstBlockLift {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (w : D.auxiliaryPrimePlaces) :
    residueProj E _ w.val (D.firstBlockLift ξ s) =
      (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w) :=
  (D.exists_integral_extendGL_one ξ s).choose_spec.1 w

omit [DecidableEq (InfinitePlace E)] in
/-- `firstBlockLift ξ s` reduces to `1` at each place of `ξ.modulus`. -/
@[simp]
theorem residueProj_firstBlockLift_eq_one {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ ξ.modulus) :
    residueProj E _ w (D.firstBlockLift ξ s) = 1 :=
  (D.exists_integral_extendGL_one ξ s).choose_spec.2 w hw

/-- **`G`-equivariance of the lower chain.** Let the splitting character `υ` have trivial tame
part at the auxiliary places. For `s ∈ G = ∏_w GL_r(𝔽_w)` over these places, right translation
by `firstBlockLift ξ s` takes `lowerChain y` to `lowerChain (s · y)`: the lower chain intertwines
`principalRep s` with right translation by `firstBlockLift ξ s`. -/
theorem lowerChain_principalRep
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E)))
    (y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
      (fun w : D.auxiliaryPrimePlaces ↦ w.val)) :
    lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ
        ((D.gridSpace W 0 false 0 0).principalRep (T.μ false 0 0) (T.e false 0 0)
          (D.residuePi_auxiliaryPrimePlaces_surjective _) s y) =
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms (A := ℂ) (W := W')
          π.toRepresentation).toRepresentation (D.firstBlockLift ξ s).val
        (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y) := by
  classical
  have hkC := D.residueProj_firstBlockLift ξ s
  have hkQ := D.residueProj_firstBlockLift_eq_one ξ s
  have hrow (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus)
      (a b : D.GridIndex false 0 (2 ^ D.e)) (ha : D.lowerChainBlockNumber (2 ^ D.e) a ≠ 0) :
      (residueProj E _ w (D.firstBlockLift ξ s)).val a b = if a = b then 1 else 0 := by
    rcases Finset.mem_union.1 hw with hwC | hwQ
    · rw [hkC ⟨w, hwC⟩]
      exact ((D.lowerChainFirstBlock (2 ^ D.e)).coe_extendGL_apply_of_notMem_left (s ⟨w, hwC⟩)
        (by rwa [← D.lowerChainBlockNumber_eq_zero_iff]) b).trans Matrix.one_apply
    · rw [hkQ w hwQ]
      exact Matrix.one_apply
  have h_tri (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus) :
      (residueProj E _ w (D.firstBlockLift ξ s)).val.BlockTriangular
        (D.lowerChainBlockNumber (2 ^ D.e)) := by
    intro a b hab
    rw [hrow w hw a b (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hab))]
    exact ite_eq_right_iff.mpr fun h ↦ (hab.ne (congrArg _ h.symm)).elim
  have h_first (w : D.auxiliaryPrimePlaces) :
      (residueProj E _ w.val (D.firstBlockLift ξ s)).val.submatrix
        (D.lowerChainFirstBlock (2 ^ D.e)) (D.lowerChainFirstBlock (2 ^ D.e)) = (s w).val := by
    rw [hkC w]
    ext a b
    exact (D.lowerChainFirstBlock (2 ^ D.e)).coe_extendGL_apply_apply (s w) a b
  have hact := toRepresentation_lowerChain_eq_smul h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
    s y (D.firstBlockLift ξ s) h_tri h_first
  have h1 : ∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (2 ^ D.e),
      (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
        (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
          ⟨residueProj E _ w.val (D.firstBlockLift ξ s),
            mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) :
        ℂ) = 1 := by
    refine Finset.prod_eq_one fun w _ ↦ Finset.prod_eq_one fun l _ ↦ ?_
    have hb : BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
        ⟨residueProj E _ w.val (D.firstBlockLift ξ s),
          mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩ = 1 := by
      apply Units.ext
      ext a b
      simp only [BlockTriangularGroup.coe_diagBlock, Matrix.toBlock_apply, Units.val_one,
        Matrix.one_apply]
      rw [hrow w.val w.prop a.val b.val (by rw [a.prop]; exact Nat.succ_ne_zero _)]
      simp only [Subtype.coe_inj]
    rw [hb, map_one, map_one, Circle.coe_one]
  rw [hact, h1, one_smul]

/-- **Pointwise `G`-equivariance of the lower chain.** If `υ` has weight `e` and trivial tame part,
so is unramified at every finite place, there is a family of integral points `γ : G → K₀(Y_m)`,
with `γ s` reducing to `diag(s_w, 1)` at each auxiliary place `w` and to `1` at each place of
`ξ.modulus`, such that the value of `lowerChain (s · y)` at `g` is that of `lowerChain y` at
`g * γ s`. -/
theorem exists_lowerChain_principalRep_apply
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {e : InfinitePlace E → ℤ} {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) e 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j)) :
    ∃ γ : (∀ w : D.auxiliaryPrimePlaces,
        GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) →
        integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      (∀ s, ∀ w : D.auxiliaryPrimePlaces, residueProj E _ w.val (γ s) =
        (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w)) ∧
      (∀ s, ∀ w ∈ ξ.modulus, residueProj E _ w (γ s) = 1) ∧
      ∀ s y g, (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ
          ((D.gridSpace W 0 false 0 0).principalRep (T.μ false 0 0) (T.e false 0 0)
            (D.residuePi_auxiliaryPrimePlaces_surjective _) s y)).val.val g =
        (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val.val (g * (γ s).val) := by
  refine ⟨D.firstBlockLift ξ, D.residueProj_firstBlockLift ξ,
    D.residueProj_firstBlockLift_eq_one ξ, fun s y g ↦ ?_⟩
  rw [lowerChain_principalRep h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ s y,
    Subrepresentation.coe_toRepresentation_apply, Representation.coe_coind_apply]

end Algebraic

end TauCeti.OneSidedBound.AdmissibleData
