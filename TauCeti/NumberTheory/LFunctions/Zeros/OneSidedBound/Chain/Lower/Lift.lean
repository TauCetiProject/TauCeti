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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Scalar
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TameModulus

/-!
# The lower chain of theta lifts: level, character and `G`-equivariance

Let `D` be admissible data with chain length `m = 2 ^ D.e` and host field `E = P.hostField (22 e)`.
Along row `0` of the triangle `false`, the spaces `Y_j = D.gridSpace W 0 false 0 j` are the lower
spaces `D.lowerChainSpace W j` reindexed to `D.GridIndex false 0 j` (a base block of size `3 ^ e'`
followed by `j` added blocks of length `t = 5 * 3 ^ e'`).

For an `m`-fold twist `ξ`, the `(j + 1)`-th lift `lowerChainLift` is `[K₀ : J_ξ(Y_j)]` times
`triangleLift` along `(0, j) → (0, j + 1)`, where `J_ξ(Y_j)` is the level of integral points
reducing to `1` at every auxiliary place of `D` and every place of the modulus of `ξ`. As in
`Chain/Triangle/Forms.lean` and `Chain/Triangle/Lift.lean`, the archimedean types `T` are a
parameter: when the step datum is an arrow for `T`, `lowerChainLift_of_isArrow` identifies
`lowerChainLift` with `[K₀ : J_ξ(Y_j)]` times `IsArrow.formLift` (otherwise `triangleLift` is `0`);
proving `IsArrow` for the discrete-series kernels awaits the upstream cusp-kernel/edge theorems.
Composing the first `j` lifts on forms of principal level at the auxiliary places on `Y_0` gives
`lowerChainUpTo`; at `j = m`, `FramedHermitianSpace.toAlgebraicModularForm` gives `lowerChain`.

When the splitting character `υ` has weight `1` and trivial tame part, right translation of
`lowerChainUpTo` (and `lowerChain`) by an integral point `k` whose reductions at the auxiliary and
twist places are block upper triangular with first block `s ∈ G` at the auxiliary places acts as
`s` on the input times the product over the level places and blocks `1, …, j` of `D.chainTamePart`
on the diagonal block determinants. In particular:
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

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainLift_of_isArrow`: for an arrow, `lowerChainLift`
  is `[K₀ : J_ξ(Y_j)]` times `IsArrow.formLift`.
* `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_lowerChainUpTo_eq_smul`,
  `TauCeti.OneSidedBound.AdmissibleData.toRepresentation_lowerChain_eq_smul`: action of block upper
  triangular integral points on the lower chain.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChain_mem_algebraicModularFormsOfLevel`: the lower
  chain lands in level `D.chainLevel` with character `D.chainLevelChar`.
* `TauCeti.OneSidedBound.AdmissibleData.exists_toRepresentation_lowerChain_eq_principalRep`:
  `G`-equivariance of the lower chain.

## Provenance

Adapted from `New.blockNumber`, `New.Data.liftY`, `New.Data.lowerChainUpTo`, `New.Data.lowerChain`,
`New.Data.formRep_lowerChainUpTo_eq_lowerChainUpTo_smul`, `New.Data.algFormRep_lowerChain`,
`New.Data.lowerChain_mem_levelSpace`, `New.Data.lowerChainAtLevel`, and
`New.Data.lowerChain_principalRep` in `src/New/UpperBound/Objects/RowChain.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean). Here the lower
spaces are `D.gridSpace W 0 false 0 j` on `D.GridIndex false 0 j`, the archimedean types and final
unitary representation are parameters, and the target level and character are `D.chainLevel` and
`D.chainLevelChar`.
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
def lowerChainFirstBlock (j : ℕ) : D.GridIndex false 0 0 ↪ D.GridIndex false 0 j where
  toFun
    | .inl n => .inl n
    | .inr (.inl ⟨p, _⟩) => p.elim0
    | .inr (.inr ⟨p, _⟩) => p.elim0
  inj' := by
    rintro (a | ⟨p, _⟩ | ⟨p, _⟩) (b | ⟨q, _⟩ | ⟨q, _⟩) h
    · simpa using h
    all_goals first | exact p.elim0 | exact q.elim0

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

/-- Split `Y_{j + 1}` into `Y_j` and the last block of length `5 * 3 ^ D.e'`. -/
private def lowerChainSplitEquiv (j : ℕ) :
    D.GridIndex false 0 (j + 1) ≃ D.GridIndex false 0 j ⊕ Fin (5 * 3 ^ D.e' - false.toNat) where
  toFun
    | .inl n => .inl (.inl n)
    | .inr (.inl ⟨p, _⟩) => p.elim0
    | .inr (.inr ⟨l, b⟩) =>
      l.lastCases (.inr b) (fun l' ↦ .inl (.inr (.inr (l', b))))
  invFun
    | .inl a =>
      ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e) (5 * 3 ^ D.e') 0 j a
    | .inr b => .inr (.inr (Fin.last j, b))
  left_inv a := by
    rcases a with n | ⟨p, _⟩ | ⟨l, b⟩
    · simp [ThetaLift.GridIndex.castSucc_apply]
    · exact p.elim0
    · refine Fin.lastCases ?_ (fun l' ↦ ?_) l <;> simp [ThetaLift.GridIndex.castSucc_apply]
  right_inv a := by
    rcases a with (n | ⟨p, _⟩ | ⟨l, b⟩) | b
    · simp [ThetaLift.GridIndex.castSucc_apply]
    · exact p.elim0
    · simp [ThetaLift.GridIndex.castSucc_apply]
    · simp

/-- The upper-left corner of a block upper triangular matrix on `Y_{j + 1}` is block upper
triangular on `Y_j`. -/
private theorem submatrix_castSucc_blockTriangular {R : Type*} [CommRing R] {j : ℕ}
    {M : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R}
    (hM : M.BlockTriangular (D.lowerChainBlockNumber (j + 1))) :
    (M.submatrix
      (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
        (5 * 3 ^ D.e') 0 j)
      (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
        (5 * 3 ^ D.e') 0 j)).BlockTriangular (D.lowerChainBlockNumber j) := fun a b hab ↦
  hM (by simpa [lowerChainBlockNumber_castSucc] using hab)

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
  ext a c
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases ha : ∃ d, a = f d
  · obtain ⟨d, rfl⟩ := ha
    rw [Finset.sum_eq_single d]
    · simp
    · intro b _ hbd
      simp [f.injective.ne hbd.symm]
    · intro h
      exact (h (Finset.mem_univ d)).elim
  · rw [Finset.sum_eq_zero]
    · rcases a with n | ⟨p, _⟩ | ⟨l, b⟩
      · exact (ha ⟨.inl n, by simp [f, ThetaLift.GridIndex.castSucc_apply]⟩).elim
      · exact p.elim0
      · revert ha
        refine Fin.lastCases (fun _ ↦ ?_)
          (fun l' ha ↦
            (ha ⟨.inr (.inr (l', b)), by simp [f, ThetaLift.GridIndex.castSucc_apply]⟩).elim)
          l
        exact hM (by
          rw [lowerChainBlockNumber_castSucc, lowerChainBlockNumber_inr_inr, Fin.val_last]
          exact Nat.lt_succ_of_le (D.lowerChainBlockNumber_le j c))
    · intro d _
      have hne : a ≠ f d := fun h ↦ ha ⟨d, h⟩
      simp [hne]

private theorem det_eq_det_submatrix_castSucc_mul {R : Type*} [CommRing R] {j : ℕ}
    {M : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) R}
    (hM : M.BlockTriangular (D.lowerChainBlockNumber (j + 1))) :
    M.det = (M.submatrix
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)
        (ThetaLift.GridIndex.castSucc false (3 ^ D.e' + 1 - 2 ^ D.e - 1 + 2 ^ D.e)
          (5 * 3 ^ D.e') 0 j)).det *
      (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (j + 1)).det := by
  let e := D.lowerChainSplitEquiv j
  let N := M.submatrix e.symm e.symm
  have h21 : N.toBlocks₂₁ = 0 := by
    ext b c
    exact hM (by
      simp only [e, lowerChainSplitEquiv, Equiv.coe_fn_symm_mk, lowerChainBlockNumber_castSucc,
        lowerChainBlockNumber_inr_inr, Fin.val_last]
      exact Nat.lt_succ_of_le (D.lowerChainBlockNumber_le j c))
  have hdetN : N.det = N.toBlocks₁₁.det * N.toBlocks₂₂.det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N, h21]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hMdet : M.det = N.det := (Matrix.det_submatrix_equiv_self e.symm M).symm
  let τ : Fin (5 * 3 ^ D.e' - false.toNat) ≃
      {a : D.GridIndex false 0 (j + 1) // D.lowerChainBlockNumber (j + 1) a = j + 1} :=
    { toFun b := ⟨.inr (.inr (Fin.last j, b)), by rw [lowerChainBlockNumber_inr_inr, Fin.val_last]⟩
      invFun a := by
        rcases a with ⟨n | ⟨p, _⟩ | ⟨l, b⟩, ha⟩
        · exact absurd ha (by rw [lowerChainBlockNumber_inl]; exact (Nat.succ_ne_zero j).symm)
        · exact p.elim0
        · exact b
      left_inv b := rfl
      right_inv a := by
        rcases a with ⟨n | ⟨p, _⟩ | ⟨l, b⟩, ha⟩
        · exact absurd ha (by rw [lowerChainBlockNumber_inl]; exact (Nat.succ_ne_zero j).symm)
        · exact p.elim0
        · apply Subtype.ext
          rw [lowerChainBlockNumber_inr_inr] at ha
          have hl : l = Fin.last j := Fin.ext (Nat.succ.inj ha)
          subst hl
          rfl }
  have h22 : N.toBlocks₂₂.det = (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (j + 1)).det :=
    Matrix.det_submatrix_equiv_self τ (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (j + 1))
  rw [hMdet, hdetN, h22]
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
  let σ : {a : D.GridIndex false 0 j // D.lowerChainBlockNumber j a = l.val + 1} ≃
      {a : D.GridIndex false 0 (j + 1) // D.lowerChainBlockNumber (j + 1) a = l.val + 1} :=
    Equiv.ofBijective (fun a ↦ ⟨f a.val, by simpa [f] using a.prop⟩)
      ⟨fun a b h ↦ Subtype.ext (f.injective (congrArg Subtype.val h)), by
        rintro ⟨n | ⟨p, _⟩ | ⟨k, b⟩, ha⟩
        · exact absurd ha (by rw [lowerChainBlockNumber_inl]; exact (Nat.succ_ne_zero _).symm)
        · exact p.elim0
        · refine ⟨⟨.inr (.inr (⟨k.val, by rw [lowerChainBlockNumber_inr_inr] at ha; omega⟩, b)),
            by
              rw [lowerChainBlockNumber_inr_inr]
              rw [lowerChainBlockNumber_inr_inr] at ha
              exact ha⟩,
            Subtype.ext ?_⟩
          dsimp only
          rw [ThetaLift.GridIndex.castSucc_apply]
          rfl⟩
  exact Matrix.det_submatrix_equiv_self σ
    (M.toSquareBlock (D.lowerChainBlockNumber (j + 1)) (l.val + 1))

/-! ### The lower chain of lifts -/

/-- From the penultimate stage on, all signs of `Y_j` on `GridIndex false 0 j` are `+1`. -/
theorem gridSign_zero_false_eq_one_of_le {j : ℕ} (hj : 2 ^ D.e - 1 ≤ j) :
    D.gridSign false 0 0 j = 1 := by
  rw [← D.lowerChainSign_comp_symm_lowerChainGridEquiv j, D.lowerChainSign_eq_one_of_le hj]
  rfl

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

/-- At the final stage `j = 2 ^ D.e`, the archimedean unitary group of `Y_m` is compact. -/
instance compactSpace_infiniteAdelicUnitaryGroup_last :
    CompactSpace (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) := by
  have hs : D.gridSign false 0 0 (2 ^ D.e) = 1 :=
    D.gridSign_zero_false_eq_one_of_le (Nat.sub_le (2 ^ D.e) 1)
  rw [hs]
  infer_instance

/-- The level `J_ξ(Y_j)` of step `j` of the lower chain: integral points of `U(Y_j)` reducing to
`1` at every auxiliary place of `D` and every place of the modulus of `ξ`. -/
def lowerChainStepLevel (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (j : ℕ) :
    Subgroup (finiteAdelicUnitaryGroup E (D.GridIndex false 0 j)) :=
  residueLevel E (D.GridIndex false 0 j)
    (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus) ⊥

/-- Unfolding lemma for `lowerChainStepLevel`. -/
theorem lowerChainStepLevel_def (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (j : ℕ) :
    D.lowerChainStepLevel ξ j = residueLevel E (D.GridIndex false 0 j)
      (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus) ⊥ := (rfl)

variable {ζ₄ ζ₇ : P.hostField (22 * D.e)} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  (W : WeilData (P.hostCMType (22 * D.e))) [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {D} (T : D.TriangleTypes)

/-- **Lift `j + 1` of the lower chain**, from forms on `Y_j` to forms on `Y_{j + 1}`: the index
`[K₀ : J_ξ(Y_j)]` times `triangleLift` at row `0` of the triangle `false`. -/
def lowerChainLift (j : ℕ) (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
theorem lowerChainLift_def (j : ℕ) (υ : U →ₜ* Circle)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
theorem lowerChainLift_of_isArrow {j : ℕ} {υ : U →ₜ* Circle}
    {ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)}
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
def lowerChainUpTo (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
theorem lowerChainUpTo_zero (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
theorem lowerChainUpTo_succ (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
/-- `D.twistModulus ξ 1` is the squarefree product of the auxiliary places and the modulus of `ξ`.
-/
private theorem twistModulus_one_eq_prod [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) :
    D.twistModulus ξ 1 = ∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus, w.asIdeal := by
  rw [Finset.prod_union (D.disjoint_auxiliaryPrimePlaces_modulus ξ),
    D.prod_asIdeal_eq_span_auxiliaryLevelFactor (fun _ ↦ D.mem_auxiliaryPrimePlaces_iff),
    ← ξ.modulusIdeal_eq_prod, twistModulus_def, pow_one]

omit [DecidableEq (InfinitePlace E)] in
/-- On `S = D.auxiliaryPrimePlaces ∪ ξ.modulus`, `D.gridTamePart ξ true l S` agrees with
`D.chainTamePart ξ (l + 1)`. -/
private theorem gridTamePart_eq_chainTamePart [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (l : ℕ)
    (v : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus)) :
    D.gridTamePart ξ true l (D.auxiliaryPrimePlaces ∪ ξ.modulus) v =
      D.chainTamePart ξ (l + 1) v.val := by
  rw [gridTamePart_def, Bool.cond_true, Pi.mul_apply, chainTamePart_def]
  congr 1
  · by_cases hv : v.val ∈ D.auxiliaryPrimePlaces
    · rw [CMType.extendTamePart_of_mem v hv]
    · rw [CMType.extendTamePart_of_notMem v hv, D.completedAuxiliaryResidueChar_of_notMem hv,
        one_pow]
  · by_cases hv : v.val ∈ ξ.modulus
    · rw [CMType.extendTamePart_of_mem v hv, ← NormOneTameCharacter.residueCharacterAt_of_mem _ hv,
        NormOneTameCharacter.residueCharacterAt_pow]
    · rw [CMType.extendTamePart_of_notMem v hv,
        NormOneTameCharacter.residueCharacterAt_of_notMem _ hv, one_pow]

omit [DecidableEq (InfinitePlace E)] in
/-- Evaluation of `pairCharacter` for step `j` of the lower chain on integral points `(u, k)`. -/
private theorem pairCharacter_lowerChainStep [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (j : ℕ) {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
  have hwt (r : ℕ) := D.hasWeightTamePart_gridChar ξ hυ true j r
    Finset.subset_union_left (fun _ ↦ Finset.subset_union_right)
  have hdet (ι : Type) [Fintype ι] [DecidableEq ι] (s : ι → ℤˣ) (r : ℕ)
      (g : integralAdelicUnitaryGroup E ι) :
      ((D.gridAutChar υ ξ true j r (hχ r)).val
          (adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g.val)) : ℂ) =
        Circle.coeHom (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus),
          D.chainTamePart ξ (j + 1) w.val (GeneralLinearGroup.det (residueProj E ι w.val g))) := by
    rw [gridAutChar_def, circleNormOneAutomorphicCharacter_apply]
    have hEq : adelicUnitaryGroup.det E s (adelicUnitaryGroup.ofFinite E s g.val) =
        finiteAdelicUnitaryGroup.detNormOne E ι g.val :=
      Subtype.ext (adelicUnitaryGroup.coe_det_ofFinite _)
    rw [hEq, (hwt r).apply_detNormOne g]
    change Circle.coeHom (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus),
      D.gridTamePart ξ true j (D.auxiliaryPrimePlaces ∪ ξ.modulus) w
        (GeneralLinearGroup.det (residueProj E ι w.val g))) = _
    congr 1
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [D.gridTamePart_eq_chainTamePart ξ j w]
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
  rfl

omit [DecidableEq (InfinitePlace E)] in
/-- Two matrices over `Ô ⧸ (D.twistModulus ξ 1) Ô` agree iff their reductions at every
`w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` agree. -/
private theorem matrix_eq_of_forall_quotientCompletedIdealResidue_eq
    [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {ι κ : Type*} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    {A B : Matrix ι κ (integralAdeles (𝓞 E) E ⧸ completedIdeal E (D.twistModulus ξ 1))}
    (h : ∀ w (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus),
      A.map (w.quotientCompletedIdealResidue E
        ((D.twistModulus_le_asIdeal_iff ξ one_ne_zero w).mpr hw)) =
      B.map (w.quotientCompletedIdealResidue E
        ((D.twistModulus_le_asIdeal_iff ξ one_ne_zero w).mpr hw))) : A = B := by
  ext i j
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (A i j)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (B i j)
  rw [← ha, ← hb, Ideal.Quotient.eq, D.twistModulus_one_eq_prod ξ,
    mem_completedIdeal_prod_asIdeal_iff]
  intro w hw
  have hw' := congrFun (congrFun (h w hw) i) j
  simp only [Matrix.map_apply, ← ha, ← hb,
    HeightOneSpectrum.quotientCompletedIdealResidue_mk] at hw'
  rw [map_sub, map_sub, hw', sub_self]

omit [DecidableEq (InfinitePlace E)] in
/-- If `k ∈ K₀(Y_{j + 1})` is block upper triangular at every auxiliary and twist place and
`k' ∈ K₀(Y_j)` has reductions equal to the upper-left corner of `k`, then `k` and `k'` intertwine
`GridIndex.castSucc` modulo `D.triangleRayModulus false ξ`. -/
private theorem intertwines_castSucc_of_blockTriangular [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (j : ℕ)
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
  rw [Matrix.map_mul, Matrix.map_mul]
  have hmap_one :
      ((1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix
        id f).map (w.quotientCompletedIdealResidue E hle) =
      (1 : Matrix (D.GridIndex false 0 (j + 1)) (D.GridIndex false 0 (j + 1)) _).submatrix
        id f := by
    ext a b
    simp [Matrix.one_apply]
  have hred_k := integralAdelicUnitaryGroup.residueProj_eq_map_integralAdelicUnitaryReduction
    (ι := D.GridIndex false 0 (j + 1)) hle k
  have hred_k' := integralAdelicUnitaryGroup.residueProj_eq_map_integralAdelicUnitaryReduction
    (ι := D.GridIndex false 0 j) hle k'
  have hmap_k :
      (integralAdelicUnitaryReduction E _ (D.twistModulus ξ 1) k).val.map
        (w.quotientCompletedIdealResidue E hle) = (residueProj E _ w k).val := by
    rw [hred_k]; rfl
  have hmap_k' :
      (integralAdelicUnitaryReduction E _ (D.twistModulus ξ 1) k').val.map
        (w.quotientCompletedIdealResidue E hle) = (residueProj E _ w k').val := by
    rw [hred_k']; rfl
  rw [hmap_one, hmap_k, hmap_k', hk'_proj w hw]
  exact D.mul_submatrix_one_castSucc_of_blockTriangular (h_tri w hw)

omit [DecidableEq (InfinitePlace E)] in
/-- Given `k ∈ K₀(Y_{j + 1})` with block upper triangular reductions at the auxiliary and twist
places whose block `0` at the auxiliary places is `s`, lift the upper-left corner to an integral
point `k' ∈ K₀(Y_j)` intertwining `GridIndex.castSucc` modulo `D.triangleRayModulus false ξ`. -/
private theorem exists_lowerChain_corner [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) (j : ℕ)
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
    integralAdelicUnitaryGroup.residuePi_surjective Subtype.val_injective fun v w h ↦
      Set.disjoint_left.mp (D.disjoint_union_complexConj_auxiliaryPrimePlaces ξ)
        (Finset.mem_union.mp w.prop |>.imp id id)
        (by
          rw [← h, HeightOneSpectrum.conjPlace_eq_smul]
          exact Set.smul_mem_smul_set (Finset.mem_union.mp v.prop |>.imp id id))
  obtain ⟨k', hk'⟩ := hsurj g'
  have hk'_proj (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus) :
      (residueProj E _ w k').val = (residueProj E _ w k).val.submatrix f f := by
    have h := congrFun hk' ⟨w, hw⟩
    simp only [residuePi_apply] at h
    rw [h]
    rfl
  refine ⟨k', hk'_proj, fun w hw ↦ ?_, fun w ↦ ?_,
    D.intertwines_castSucc_of_blockTriangular ξ j k k' h_tri hk'_proj⟩
  · rw [hk'_proj w hw]
    exact D.submatrix_castSucc_blockTriangular (h_tri w hw)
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
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
    rw [lowerChainUpTo_succ, LinearMap.comp_apply]
    change ((D.gridSpace W 0 false 0 (j + 1)).formsOfType (T.μ false 0 (j + 1))
        (T.e false 0 (j + 1))).toRepresentation k.val
        ((((D.lowerChainStepLevel ξ j).relIndex
          (integralAdelicUnitaryGroup E (D.GridIndex false 0 j)) : ℕ) : ℂ) •
          triangleLift h₄ h₇ W T false 0 j υ ξ (hχ j) (hθ j) _) = _
    rw [map_smul, hstep, smul_comm]
    change (WeilData.pairCharacter (D.gridSign false 0 0 j) (D.gridSign false 0 0 (j + 1))
        (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex false 0 j)) (hχ j _))
        (D.gridAutChar υ ξ true j (Fintype.card (D.GridIndex false 0 (j + 1))) (hχ j _))
        (adelicUnitaryGroup.ofFinite E _ k'.val, adelicUnitaryGroup.ofFinite E _ k.val) : ℂ) •
      lowerChainLift h₄ h₇ W T j υ ξ (hχ j) (hθ j) _ = _
    rw [hih, map_smul, smul_smul, D.pairCharacter_lowerChainStep j hυ ξ (hχ j) k' k,
      D.prod_chainTamePart_succ ξ j k k' h_tri hk'_tri hk'_proj]
    rfl

/-! ### The full lower chain as algebraic modular forms on `Y_m` -/

section Algebraic

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {v : W'}

include h₄ h₇ in
/-- **The lower chain `Θ_ξ` read as algebraic modular forms on `Y_m`**, when the final type on
`Y_m` is `d ⟪v, π(·) v⟫` for the Haar probability measure of the compact archimedean group. -/
def lowerChain
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    (υ : U →ₜ* Circle) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
  let eCast := (LinearEquiv.ofEq (R := ℂ)
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType (T.μ false 0 (2 ^ D.e))
      (T.e false 0 (2 ^ D.e))).toSubmodule
    ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType
      (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
      (fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)).toSubmodule
    (by rw [hμ, he])).toLinearMap
  have hcast : ∀ z : TriangleForm W T false 0 (2 ^ D.e),
      ((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType
        (haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
        (fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)).toRepresentation k.val (eCast z) =
        eCast (((D.gridSpace W 0 false 0 (2 ^ D.e)).formsOfType (T.μ false 0 (2 ^ D.e))
          (T.e false 0 (2 ^ D.e))).toRepresentation k.val z) := fun z ↦
    Subtype.ext rfl
  have htoAlg := FramedHermitianSpace.toAlgebraicModularForm_toRepresentation
    (V := D.gridSpace W 0 false 0 (2 ^ D.e)) (π := π) (v := v) hπ hu hi hv k.val
    (eCast (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y))
  change ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms (A := ℂ) (W := W')
      π.toRepresentation).toRepresentation k.val
      ((@FramedHermitianSpace.toAlgebraicModularForm E _ _ _ _ _ _ _ W' _ _
        (D.gridSpace W 0 false 0 (2 ^ D.e)) π v inferInstance inferInstance inferInstance
        inferInstance hπ hu hi hv) (eCast (lowerChainUpTo h₄ h₇ W T υ ξ hχ θ hθ (2 ^ D.e) y))) = _
  rw [← htoAlg, hcast,
    toRepresentation_lowerChainUpTo_eq_smul h₄ h₇ W T hυ ξ hχ θ hθ (2 ^ D.e) s y k h_tri h_first,
    map_smul, map_smul]
  rfl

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
  let ePlace : ↑D.auxiliaryPrimePlaces ⊕ ↑ξ.modulus ≃ ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus) :=
    { toFun
        | .inl w => ⟨w.val, Finset.mem_union_left _ w.prop⟩
        | .inr w => ⟨w.val, Finset.mem_union_right _ w.prop⟩
      invFun w := if hw : w.val ∈ D.auxiliaryPrimePlaces then .inl ⟨w.val, hw⟩
        else .inr ⟨w.val, (Finset.mem_union.1 w.prop).resolve_left hw⟩
      left_inv
        | .inl w => by simp [w.prop]
        | .inr w => by simp [Finset.disjoint_right.mp (D.disjoint_auxiliaryPrimePlaces_modulus ξ)
            w.prop]
      right_inv w := by by_cases hw : w.val ∈ D.auxiliaryPrimePlaces <;> simp [hw] }
  rw [← Fintype.prod_equiv ePlace (fun u ↦ ∏ l : Fin (2 ^ D.e),
      (D.chainTamePart ξ (l.val + 1) (ePlace u).val (GeneralLinearGroup.det
        (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
          ⟨residueProj E _ (ePlace u).val h,
            mem_blockTriangularGroup_iff.mpr (h_tri (ePlace u).val (ePlace u).prop)⟩)) : ℂ))
      _ (fun _ ↦ rfl),
    Fintype.prod_sum_type, Finset.prod_eq_one fun w _ ↦ Finset.prod_eq_one fun l _ ↦ ?_,
    one_mul, chainLevelChar_apply]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    let eBlock : Fin (2 ^ D.e) ≃ Finset.Icc 1 (2 ^ D.e) :=
      { toFun l := ⟨l.val + 1, Finset.mem_Icc.2 ⟨Nat.succ_pos _, l.isLt⟩⟩
        invFun a := ⟨a.val - 1, by have ha := Finset.mem_Icc.1 a.prop; omega⟩
        left_inv l := Fin.ext (by simp)
        right_inv a := Subtype.ext (by have ha := Finset.mem_Icc.1 a.prop; dsimp; omega) }
    refine Fintype.prod_equiv eBlock _ _ fun l ↦ ?_
    have hres : (⟨residueProj E _ w.val h, mem_blockTriangularGroup_iff.mpr
        (h_tri w.val (Finset.mem_union_right _ w.prop))⟩ :
        blockTriangularGroup _ (D.lowerChainBlockNumber (2 ^ D.e))) =
        ThetaLift.lastLevelResidue w k := by
      apply Subtype.ext
      refine ((ThetaLift.coe_lastLevelResidue_apply (C := D.auxiliaryPrimePlaces) (Q := ξ.modulus)
        (b := D.lowerChainBlockNumber (2 ^ D.e)) w k).trans ?_).symm
      exact congrArg (residueProj E _ w.val) (Subtype.ext hh.symm)
    change (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
        (BlockTriangularGroup.diagBlock _ _ ⟨residueProj E _ w.val h, _⟩)) : ℂ) = _
    rw [hres]
    rfl
  · have h1 : (⟨residueProj E _ w.val h, mem_blockTriangularGroup_iff.mpr
        (h_tri w.val (Finset.mem_union_left _ w.prop))⟩ : blockTriangularGroup _ _) = 1 :=
      Subtype.ext (hC w.val w.prop)
    change (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock _ _ ⟨residueProj E _ w.val h, _⟩)) : ℂ) = 1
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
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
    ⟨(lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).prop, fun k g ↦ ?_⟩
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
    rw [hC w.val w.prop]
    ext a b
    simp [Matrix.one_apply, (D.lowerChainFirstBlock (2 ^ D.e)).injective.eq_iff]
  have hact := toRepresentation_lowerChain_eq_smul h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
    1 y h h_tri h_first
  rw [map_one, one_apply_eq_self] at hact
  have hval : (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val.val (g * h.val) =
      (∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (2 ^ D.e),
        (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
          (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
            ⟨residueProj E _ w.val h,
              mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) : ℂ)) •
        (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val.val g :=
    congrFun (congrArg (fun f ↦ f.val.val) hact) g
  rw [← hh, hval, D.prod_chainTamePart_eq_chainLevelChar ξ k h hh hC h_tri]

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
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
  { toFun := fun y ↦ ⟨(lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val,
      lowerChain_mem_algebraicModularFormsOfLevel h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ y⟩
    map_add' := fun y₁ y₂ ↦ Subtype.ext <| by simp [map_add]
    map_smul' := fun c y ↦ Subtype.ext <| by simp [map_smul] }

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
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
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
      (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y).val := (rfl)

omit [DecidableEq (InfinitePlace E)] in
/-- Lift `s ∈ G` to an integral point on `Y_m` reducing to `diag(s_w, 1)` at each auxiliary place
`w` and to `1` at each place of `ξ.modulus`. -/
private theorem exists_integral_extendGL_one (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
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
      fun v w h ↦ Set.disjoint_left.mp (D.disjoint_union_complexConj_auxiliaryPrimePlaces ξ)
        (show ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus w ∈ _ by
          rcases w with w | w
          · exact Set.mem_union_left _ w.prop
          · exact Set.mem_union_right _ w.prop)
        (by
          rw [← h, HeightOneSpectrum.conjPlace_eq_smul]
          refine Set.smul_mem_smul_set ?_
          rcases v with v | v
          · exact Set.mem_union_left _ v.prop
          · exact Set.mem_union_right _ v.prop)
  let g : ∀ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
      GL (D.GridIndex false 0 (2 ^ D.e))
        (ResidueField
          ((ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i).adicCompletionIntegers
            E))
    | .inl w => (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w)
    | .inr _ => 1
  obtain ⟨k, hk⟩ := hsurj g
  refine ⟨k, fun w ↦ ?_, fun w hw ↦ ?_⟩
  · have h := congrFun hk (.inl w)
    rw [residuePi_apply] at h
    exact h
  · have h := congrFun hk (.inr ⟨w, hw⟩)
    rw [residuePi_apply] at h
    exact h

/-- **`G`-equivariance of the lower chain.** For every `s ∈ G = ∏_w GL_r(𝔽_w)` over the auxiliary
places, there is an integral point `k ∈ K₀(Y_m)` reducing to `diag(s_w, 1)` at each auxiliary
place `w` and to `1` at each place of `ξ.modulus`, whose right translation takes `lowerChain y`
to `lowerChain (s · y)` for every `y`. -/
theorem exists_toRepresentation_lowerChain_eq_principalRep
    {π : ContRepresentation ℂ (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))) W'}
    (hπ : ∀ w : W',
      Continuous fun z : infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e)) ↦
        (π z w : W'))
    (hu : π.IsUnitary) (hi : π.toRepresentation.IsIrreducible) (hv : ‖v‖ = 1)
    (hμ : T.μ false 0 (2 ^ D.e) =
      haarProb (infiniteAdelicUnitaryGroup E (D.gridSign false 0 0 (2 ^ D.e))))
    (he : T.e false 0 (2 ^ D.e) = fun z ↦ (Module.finrank ℂ W' : ℂ) * ⟪v, π z v⟫_ℂ)
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType (22 * D.e)).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e))
    (hχ : ∀ j r, ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → D.gridChar υ ξ true j r x = 1)
    (θ : ∀ j, W.spaceOfData
      (pairSigns (D.gridSign false 0 0 (j + 1)) (D.gridSign false 0 0 j)) →L[ℂ] ℂ)
    (hθ : ∀ j, ReproducingModel.IsLatticeInvariant
      ((D.gridSpace W 0 false 0 j).hom (D.gridSpace W 0 false 0 (j + 1))).rationalVectors (θ j))
    (s : ∀ w : D.auxiliaryPrimePlaces,
      GL (D.GridIndex false 0 0) (ResidueField (w.val.adicCompletionIntegers E))) :
    ∃ k : integralAdelicUnitaryGroup E (D.GridIndex false 0 (2 ^ D.e)),
      (∀ w : D.auxiliaryPrimePlaces,
        residueProj E _ w.val k = (D.lowerChainFirstBlock (2 ^ D.e)).extendGL _ (s w)) ∧
      (∀ w ∈ ξ.modulus, residueProj E _ w k = 1) ∧
      ∀ y : (D.gridSpace W 0 false 0 0).principalForms (T.μ false 0 0) (T.e false 0 0)
          (fun w : D.auxiliaryPrimePlaces ↦ w.val),
        lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ
            ((D.gridSpace W 0 false 0 0).principalRep (T.μ false 0 0) (T.e false 0 0)
              (D.residuePi_auxiliaryPrimePlaces_surjective _) s y) =
          ((D.gridSpace W 0 false 0 (2 ^ D.e)).algebraicModularForms (A := ℂ) (W := W')
              π.toRepresentation).toRepresentation k.val
            (lowerChain h₄ h₇ W T hπ hu hi hv hμ he υ ξ hχ θ hθ y) := by
  classical
  obtain ⟨k, hkC, hkQ⟩ := D.exists_integral_extendGL_one ξ s
  refine ⟨k, hkC, hkQ, fun y ↦ ?_⟩
  have hrow (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus)
      (a b : D.GridIndex false 0 (2 ^ D.e)) (ha : D.lowerChainBlockNumber (2 ^ D.e) a ≠ 0) :
      (residueProj E _ w k).val a b = if a = b then 1 else 0 := by
    rcases Finset.mem_union.1 hw with hwC | hwQ
    · rw [hkC ⟨w, hwC⟩]
      exact ((D.lowerChainFirstBlock (2 ^ D.e)).coe_extendGL_apply_of_notMem_left (s ⟨w, hwC⟩)
        (by rwa [← D.lowerChainBlockNumber_eq_zero_iff]) b).trans Matrix.one_apply
    · rw [hkQ w hwQ]
      exact Matrix.one_apply
  have h_tri (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus) :
      (residueProj E _ w k).val.BlockTriangular (D.lowerChainBlockNumber (2 ^ D.e)) := by
    intro a b hab
    rw [hrow w hw a b (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hab))]
    exact ite_eq_right_iff.mpr fun h ↦ (hab.ne (congrArg _ h.symm)).elim
  have h_first (w : D.auxiliaryPrimePlaces) :
      (residueProj E _ w.val k).val.submatrix (D.lowerChainFirstBlock (2 ^ D.e))
        (D.lowerChainFirstBlock (2 ^ D.e)) = (s w).val := by
    rw [hkC w]
    ext a b
    exact (D.lowerChainFirstBlock (2 ^ D.e)).coe_extendGL_apply_apply (s w) a b
  have hact := toRepresentation_lowerChain_eq_smul h₄ h₇ W T hπ hu hi hv hμ he hυ ξ hχ θ hθ
    s y k h_tri h_first
  have h1 : ∏ w : ↑(D.auxiliaryPrimePlaces ∪ ξ.modulus), ∏ l : Fin (2 ^ D.e),
      (D.chainTamePart ξ (l.val + 1) w.val (GeneralLinearGroup.det
        (BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
          ⟨residueProj E _ w.val k, mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩)) :
        ℂ) = 1 := by
    refine Finset.prod_eq_one fun w _ ↦ Finset.prod_eq_one fun l _ ↦ ?_
    have hb : BlockTriangularGroup.diagBlock (D.lowerChainBlockNumber (2 ^ D.e)) (l.val + 1)
        ⟨residueProj E _ w.val k, mem_blockTriangularGroup_iff.mpr (h_tri w.val w.prop)⟩ = 1 := by
      apply Units.ext
      ext a b
      simp only [BlockTriangularGroup.coe_diagBlock, Matrix.toBlock_apply, Units.val_one,
        Matrix.one_apply]
      rw [hrow w.val w.prop a.val b.val (by rw [a.prop]; exact Nat.succ_ne_zero _)]
      simp only [Subtype.coe_inj]
    rw [hb, map_one, map_one, Circle.coe_one]
  rw [hact, h1, one_smul]

end Algebraic

end TauCeti.OneSidedBound.AdmissibleData
