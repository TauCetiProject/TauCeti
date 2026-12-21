/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
import Mathlib.Logic.Embedding.Set
public import TauCeti.LinearAlgebra.ExtendByZero
import TauCeti.Data.Matrix.Mul
import TauCeti.Order.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Leading blocks of invertible block triangular matrices

An invertible block triangular matrix restricts to an automorphism on each initial segment of
its block flag. The determinant character of the next diagonal block is the ratio of the two
successive leading-block determinants. For blocks indexed by `Fin n`, the file also
gives the coordinate inclusion and projection identities for successive leading blocks.
The character formula computes products along a flag even when the characters differ
from one step to the next.

The character calculation is the finite determinant calculation in
`New.Data.lowerChain_mem_levelSpace` in [lsernau/grh-lean, `RowChain.lean`][row-chain]
(Apache 2.0, Copyright 2026 Anthropic, PBC), and adapted from TauCetiProject/TauCeti#50549 by
sqrt-of-2.

[row-chain]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Objects/RowChain.lean
-/

public section

open Matrix

namespace TauCeti.BlockTriangularGroup

section FinLeadingIdx

variable {n : ℕ} {α : Fin n → Type*}

/-- The leading index subtype `{p : Σ i, α i // p.fst.val < k.val}` for filtration step `k`. -/
abbrev LeadingIdx (α : Fin n → Type*) (k : Fin (n + 1)) : Type _ :=
  {p : Σ i : Fin n, α i // p.fst.val < k.val}
/-- The final leading index set is the entire family of blocks. -/
def leadingEquivLast (α : Fin n → Type*) : LeadingIdx α (Fin.last n) ≃ Σ i : Fin n, α i :=
  Equiv.subtypeUnivEquiv fun p ↦ p.fst.isLt

/-- Successive leading index sets differ by the indices in the current block. -/
def leadingSumEquiv (i : Fin n) : LeadingIdx α i.castSucc ⊕ α i ≃ LeadingIdx α i.succ :=
  let p : (Σ j : Fin n, α j) → Prop := fun x ↦ x.fst.val < i.val
  let q : (Σ j : Fin n, α j) → Prop := fun x ↦ x.fst = i
  let h : Disjoint p q := Pi.disjoint_iff.mpr fun x ↦
    disjoint_iff_inf_le.mpr fun ⟨hp, hq⟩ ↦ ne_of_lt hp (congrArg Fin.val hq)
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaSubtype i).symm).trans
    ((subtypeOrEquiv p q h).symm.trans (Equiv.subtypeEquivRight fun x ↦ by
      -- The successor leading index set is the earlier indices and the entire current block.
      change x.fst.val < i.val ∨ x.fst = i ↔ x.fst.val < i.val + 1
      rw [Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]))

/-- The earlier blocks included in the next leading index set. -/
abbrev LeadingIdx.old (i : Fin n) : LeadingIdx α i.castSucc ↪ LeadingIdx α i.succ :=
  Subtype.impEmbedding _ _ fun _ h ↦ Nat.lt_succ_of_lt h

/-- The final block included in the next leading index set. -/
abbrev LeadingIdx.last (i : Fin n) : α i ↪ LeadingIdx α i.succ :=
  Function.Embedding.codRestrict {p : Σ j, α j | p.fst.val < i.succ.val}
    (Function.Embedding.sigmaMk i) fun _ ↦ Nat.lt_succ_self _

@[simp] theorem leadingEquivLast_apply (p : LeadingIdx α (Fin.last n)) :
    leadingEquivLast α p = p.val := (rfl)

@[simp] theorem leadingEquivLast_symm_apply (p : Σ i : Fin n, α i) :
    (leadingEquivLast α).symm p = ⟨p, p.fst.isLt⟩ := (rfl)

@[simp] theorem leadingSumEquiv_apply_inl (i : Fin n) (p : LeadingIdx α i.castSucc) :
    leadingSumEquiv i (Sum.inl p) = LeadingIdx.old i p :=
  Subtype.ext rfl

@[simp] theorem leadingSumEquiv_apply_inr (i : Fin n) (a : α i) :
    leadingSumEquiv i (Sum.inr a) = LeadingIdx.last i a :=
  Subtype.ext rfl

@[simp] theorem leadingSumEquiv_symm_apply_old (i : Fin n) (p : LeadingIdx α i.castSucc) :
    (leadingSumEquiv i).symm (LeadingIdx.old i p) = Sum.inl p :=
  (leadingSumEquiv i).symm_apply_eq.mpr (leadingSumEquiv_apply_inl i p).symm

@[simp] theorem leadingSumEquiv_symm_apply_last (i : Fin n) (a : α i) :
    (leadingSumEquiv i).symm (LeadingIdx.last i a) = Sum.inr a :=
  (leadingSumEquiv i).symm_apply_eq.mpr (leadingSumEquiv_apply_inr i a).symm

end FinLeadingIdx

variable {ι α R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder α] [CommRing R]
  {b : ι → α}

/-- Restrict an invertible block triangular matrix to a downward-closed union of its blocks. -/
def leadingBlock (p : α → Prop) [DecidablePred p] (hp : IsLowerSet {a | p a}) :
    blockTriangularGroup R b →* GL {i // p (b i)} R :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ (g.val : Matrix ι ι R).toBlock (fun i ↦ p (b i)) fun i ↦ p (b i)
      map_one' := toBlock_one_self _
      map_mul' := fun g h ↦ by
        simpa only [Subgroup.coe_mul, Units.val_mul] using
          (mem_blockTriangularGroup_iff.mp h.property).toSquareBlockProp_mul
            (p := fun i ↦ p (b i)) (fun _ _ hle hi ↦ hp hle hi) (g.val : Matrix ι ι R) }

/-- The matrix of a leading block is the principal submatrix on the selected indices. -/
@[simp] theorem coe_leadingBlock (p : α → Prop) [DecidablePred p]
    (hp : IsLowerSet {a | p a}) (g : blockTriangularGroup R b) :
    (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) =
      (g.val : Matrix ι ι R).toBlock (fun i ↦ p (b i)) fun i ↦ p (b i) := by
  rw [leadingBlock, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]

/-- An entry of a leading block is the corresponding entry of the original matrix. -/
@[simp] theorem leadingBlock_apply (p : α → Prop) [DecidablePred p]
    (hp : IsLowerSet {a | p a}) (g : blockTriangularGroup R b) (i j : {i // p (b i)}) :
    (leadingBlock p hp g : Matrix _ _ R) i j = (g.val : Matrix ι ι R) i j := by
  simp only [coe_leadingBlock, Matrix.toBlock_apply]

/-- A block triangular matrix acts compatibly on nested leading blocks: the two actions
intertwine the coordinate inclusion from the smaller block into the larger one. -/
theorem leadingBlock_mul_inclusion (g : blockTriangularGroup R b) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (hp : IsLowerSet {a | p a}) (hq : IsLowerSet {a | q a})
    (hpq : ∀ a, p a → q a) :
    (leadingBlock q hq g : Matrix {i // q (b i)} {i // q (b i)} R) *
        (1 : Matrix _ _ R).submatrix id
          (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) =
      (1 : Matrix _ _ R).submatrix id
        (Subtype.map id (fun i ↦ hpq (b i)) : {i // p (b i)} → {i // q (b i)}) *
        (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) := by
  let e : {i // p (b i)} → {i // q (b i)} := Subtype.map id fun i ↦ hpq (b i)
  let J := (1 : Matrix {i // q (b i)} {i // q (b i)} R).submatrix id e
  let B : Matrix {i // q (b i)} {i // q (b i)} R := leadingBlock q hq g
  have he : Function.Injective e := Subtype.map_injective _ Function.injective_id
  have hB (i : {i // q (b i)}) (j : {i // p (b i)}) (hij : B i (e j) ≠ 0) :
      i ∈ Set.range e := by
    have hb : b i.val ≤ b j.val := le_of_not_gt fun h ↦ hij <| by
      simpa only [B, e, leadingBlock_apply, Subtype.map_coe, id] using
        (mem_blockTriangularGroup_iff.mp g.property) h
    exact ⟨⟨i.val, hp hb j.property⟩, rfl⟩
  calc
    B * J = B.submatrix id e := by
      simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
        mul_submatrix_one (Equiv.refl _) e B
    _ = J * B.submatrix e e := by
      simpa only [Matrix.one_mul] using
        submatrix_mul_of_injective_right
          (1 : Matrix {i // q (b i)} {i // q (b i)} R) B id e e he hB
    _ = J * (leadingBlock p hp g : Matrix {i // p (b i)} {i // p (b i)} R) := by
      simp only [B, e, coe_leadingBlock, toBlock_def, submatrix_submatrix, Subtype.val_comp_map,
        Function.id_comp]

section SuccessiveBlocks

variable {n : ℕ} {α : Fin n → Type*} {S : Type*} [CommRing S] {τ : S →+* S}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

private noncomputable abbrev asBlockGroup {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) :
    blockTriangularGroup S (@Sigma.fst (Fin n) α) :=
  ⟨hu.unit, mem_blockTriangularGroup_iff.mpr hA⟩

/-- A block triangular matrix intertwines the inclusion of two successive leading blocks. -/
lemma leadingBlock_succ_mul_inclusion
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) (i : Fin n) :
    let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
      id (LeadingIdx.old i)
    (A.submatrix Subtype.val Subtype.val) * J = J * A.submatrix Subtype.val Subtype.val := by
  have h := leadingBlock_mul_inclusion (asBlockGroup hA hu)
    (fun j ↦ j.val < i.castSucc.val) (fun j ↦ j.val < i.succ.val)
    (Fin.isLowerSet_iff_exists_eq_setOf_val_lt.mpr ⟨_, rfl⟩)
    (Fin.isLowerSet_iff_exists_eq_setOf_val_lt.mpr ⟨_, rfl⟩) (fun _ hj ↦ Nat.lt_succ_of_lt hj)
  rw [coe_leadingBlock, coe_leadingBlock] at h
  exact h

/-- The last-block coordinate projection intertwines a leading matrix with its last diagonal
block. -/
lemma lastBlock_projection
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n) (D : Matrix (α i) (α i) S)
    (hdiag : ∀ a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = D a₁ a₂) :
    let C : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S :=
      A.submatrix Subtype.val Subtype.val
    C.submatrix (LeadingIdx.last i) id =
      D * (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
        (LeadingIdx.last i) id := by
  intro C
  have hs (a : α i) (p : LeadingIdx α i.succ) (hp : C (LeadingIdx.last i a) p ≠ 0) :
      p ∈ Set.range (LeadingIdx.last i) := by
    obtain ⟨⟨j, c⟩, hj⟩ := p
    have hji : j ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hj)
    have he : j = i := le_antisymm hji (le_of_not_gt fun hlt ↦ hp (hA hlt))
    subst j
    exact ⟨c, Subtype.ext rfl⟩
  have hright := Matrix.submatrix_mul_of_injective C
    (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S)
    (LeadingIdx.last i) (LeadingIdx.last i) id (LeadingIdx.last i).injective hs
  rw [Matrix.mul_one, show C.submatrix (LeadingIdx.last i) (LeadingIdx.last i) =
      D from Matrix.ext hdiag] at hright
  exact hright

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- Extension by zero from the earlier blocks agrees with the vector there and vanishes on the
new block. -/
theorem extend_old_apply (i : Fin n) (v : LeadingIdx α i.castSucc → S)
    (p : LeadingIdx α i.succ) :
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v p =
      if h : p.val.fst.val < i.val then v ⟨p.val, h⟩ else 0 := by
  split
  · next h =>
    exact Function.ExtendByZero.linearMap_apply_of_injective S
      (LeadingIdx.old i).injective v ⟨p.val, h⟩
  · next h =>
    apply Function.ExtendByZero.linearMap_apply_of_notMem_range
    rintro ⟨q, rfl⟩
    exact h q.property

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- A leading vector is the sum of its earlier-block and last-block coordinates, extended by
zero. -/
lemma extend_old_add_extend_last (i : Fin n) (v : LeadingIdx α i.succ → S)
    (p : LeadingIdx α i.succ) :
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (LinearMap.funLeft S S (LeadingIdx.old i) v) p +
      Function.ExtendByZero.linearMap S S (LeadingIdx.last i)
        (LinearMap.funLeft S S (LeadingIdx.last i) v) p = v p := by
  rw [extend_old_apply]
  by_cases h : p.val.fst.val < i.val
  · rw [dite_eq_left h, Function.ExtendByZero.linearMap_apply_of_notMem_range,
      add_zero]
    · -- The subtype constructor with the same value recovers p by proof irrelevance.
      rfl
    · rintro ⟨a, rfl⟩; exact lt_irrefl _ h
  · rw [dite_eq_right h, zero_add]
    cases p with | mk x hx => cases x with | mk j a =>
      have heq : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hx) (not_lt.mp h))
      subst heq
      exact Function.ExtendByZero.linearMap_apply_of_injective S
        (LeadingIdx.last j).injective _ a

/-- The basis matrix for extension by zero along an embedding consists of the
corresponding columns of the identity. -/
lemma _root_.LinearMap.toMatrix_extendByZero {ι κ S : Type*} [CommSemiring S]
    [Fintype ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] (e : ι ↪ κ) :
    LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S e) =
      (1 : Matrix κ κ S).submatrix id e := by
  ext q p
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply,
    Function.ExtendByZero.linearMap_single S e.injective]
  simp [Pi.single_apply, Matrix.one_apply]

/-- The matrix of the earlier-block inclusion intertwines the two leading blocks after a
coefficient map. -/
lemma oldBlockLinearMap_comm
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (hu : IsUnit A) (i : Fin n) :
    let L := LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
      (Function.ExtendByZero.linearMap S S (LeadingIdx.old i))
    L.map τ * A.submatrix Subtype.val Subtype.val = A.submatrix Subtype.val Subtype.val * L := by
  intro L
  let J := (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
    id (LeadingIdx.old i)
  dsimp only [L]
  rw [LinearMap.toMatrix_extendByZero, show J.map τ = J from Matrix.map_submatrix_one τ _ _]
  exact (leadingBlock_succ_mul_inclusion hA hu i).symm

/-- The leading action of a block unitriangular matrix commutes with extension by zero from the
earlier blocks. -/
lemma leading_mulVec_extend_old
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockUnitriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.castSucc → S) :
    G.submatrix Subtype.val Subtype.val *ᵥ
        (Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v) =
      Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (G.submatrix Subtype.val Subtype.val *ᵥ v) := by
  have he := leadingBlock_succ_mul_inclusion hG.blockTriangular
    ((Matrix.isUnit_iff_isUnit_det G).mpr hG.isUnit_det) i
  let J := Function.ExtendByZero.linearMap S S (LeadingIdx.old (α := α) i)
  have hJ (w : LeadingIdx α i.castSucc → S) :
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix id
        (LeadingIdx.old i) *ᵥ w = J w := by
    rw [← LinearMap.toMatrix_extendByZero, LinearMap.toMatrix_eq_toMatrix']
    exact LinearMap.toMatrix'_mulVec J w
  have hv (w : LeadingIdx α i.castSucc → S) := congrArg (fun A ↦ A *ᵥ w) he
  simp only [← Matrix.mulVec_mulVec] at hv
  rw [← hJ, ← hJ]
  exact hv v

/-- A block unitriangular matrix acts as the identity on the last block of a leading vector. -/
lemma leading_mulVec_last
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockUnitriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.succ → S) (a : α i) :
    (G.submatrix Subtype.val Subtype.val *ᵥ v) (LeadingIdx.last i a) = v (LeadingIdx.last i a) := by
  have hrow : (G.submatrix Subtype.val Subtype.val :
      Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S) (LeadingIdx.last i a) =
      (1 : Matrix _ _ S) (LeadingIdx.last i a) := by
    funext p
    rw [Matrix.submatrix_apply, Matrix.blockUnitriangular_iff_forall_le.mp hG _ _
      (Fin.le_def.mpr (Nat.lt_succ_iff.mp p.property))]
    simp [Matrix.one_apply, Subtype.ext_iff]
  -- Matrix-vector multiplication in this coordinate is the dot product with its row.
  change (G.submatrix Subtype.val Subtype.val) (LeadingIdx.last i a) ⬝ᵥ v = _
  rw [hrow]
  exact congrFun (Matrix.one_mulVec v) (LeadingIdx.last i a)

end SuccessiveBlocks

/-- The ratio of leading determinants at the closed and strict cuts at `a` is the determinant
on block `a`. This is an identity of units, without a domain hypothesis on the coefficient ring. -/
@[simp] theorem det_leadingBlock_le_div_lt (g : blockTriangularGroup R b) (a : α) :
    GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) /
      GeneralLinearGroup.det (leadingBlock (· < a) (IsLowerSet.Iio a) g) =
      GeneralLinearGroup.det (diagBlock b a g) := by
  apply div_eq_iff_eq_mul.mpr
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, Units.val_mul, coe_leadingBlock, coe_diagBlock]
  set A := (g.val : Matrix ι ι R)
  set B := A.toBlock (fun i ↦ b i ≤ a) fun i ↦ b i ≤ a
  have hA : A.BlockTriangular b := mem_blockTriangularGroup_iff.mp g.property
  have hdet := twoBlockTriangular_det B (fun i ↦ b (i : ι) < a) (fun i hi j hj ↦ by
    simpa only [B, toBlock_apply] using hA (hj.trans_le (le_of_not_gt hi)))
  have hlt : (B.toBlock (fun i ↦ b (i : ι) < a) fun i ↦ b (i : ι) < a).det =
      (A.toBlock (fun i ↦ b i < a) fun i ↦ b i < a).det :=
    A.det_toBlock_toBlock_of_imp (p := fun i ↦ b i < a) (q := fun i ↦ b i ≤ a) fun _ h ↦ h.le
  have heq : (B.toBlock (fun i ↦ ¬b (i : ι) < a) fun i ↦ ¬b (i : ι) < a).det =
      (A.toSquareBlock b a).det :=
    calc
      _ = (B.toBlock (fun i ↦ b (i : ι) = a) fun i ↦ b (i : ι) = a).det :=
        det_toBlock_congr rfl fun i ↦
          ⟨fun h ↦ i.property.antisymm (le_of_not_gt h), fun h ↦ h.not_lt⟩
      _ = _ := by
        rw [toSquareBlock_def]
        exact A.det_toBlock_toBlock_of_imp (p := fun i ↦ b i = a) (q := fun i ↦ b i ≤ a)
          fun _ h ↦ h.le
  rw [hdet, hlt, heq, mul_comm]

/-- For adjacent block labels, the ratio of their closed leading-block determinants is the
determinant of the block at the larger label. -/
theorem det_leadingBlock_le_div_le_of_covBy (g : blockTriangularGroup R b) {a a' : α}
    (h : a ⋖ a') :
    GeneralLinearGroup.det (leadingBlock (· ≤ a') (IsLowerSet.Iic a') g) /
      GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) =
      GeneralLinearGroup.det (diagBlock b a' g) := by
  have hcut : GeneralLinearGroup.det (leadingBlock (· ≤ a) (IsLowerSet.Iic a) g) =
      GeneralLinearGroup.det (leadingBlock (· < a') (IsLowerSet.Iio a') g) := by
    apply Units.ext
    simp only [GeneralLinearGroup.val_det_apply, coe_leadingBlock]
    exact det_toBlock_congr rfl fun _ ↦ h.lt_iff_le_left.symm
  rw [hcut, det_leadingBlock_le_div_lt]

/-- For a flag with blocks `0, …, m` and functions `χ j` (such as determinant characters), the
product of `χ j` over the ratios of successive leading determinants equals the product of `χ j`
over the determinants of the blocks `1, …, m`. -/
theorem prod_apply_det_leadingBlock_div {m : ℕ} {b : ι → Fin (m + 1)}
    {C : Type*} [CommMonoid C] (g : blockTriangularGroup R b) (χ : Fin m → Rˣ → C) :
    (∏ j : Fin m, χ j
      (GeneralLinearGroup.det (leadingBlock (· ≤ j.succ) (IsLowerSet.Iic j.succ) g) /
        GeneralLinearGroup.det (leadingBlock (· ≤ j.castSucc) (IsLowerSet.Iic j.castSucc) g))) =
      ∏ j : Fin m, χ j (GeneralLinearGroup.det (diagBlock b j.succ g)) := by
  refine Finset.prod_congr rfl fun j _ ↦ congrArg (χ j) ?_
  exact det_leadingBlock_le_div_le_of_covBy g
    (covBy_iff_le_iff_lt_left.mpr fun {_} ↦ Fin.le_castSucc_iff)

end TauCeti.BlockTriangularGroup
