/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExtendByZero
public import TauCeti.LinearAlgebra.Matrix.LDU
import Mathlib.Logic.Embedding.Set
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.Order.Fin.Basic

/-!
# Successive leading blocks of matrices

For blocks indexed by `Fin n`, the leading index set at step `k` collects the indices
in the first `k` blocks. At a successor step the indices split into the earlier blocks
and the last block. The coordinate inclusion and projection are compatible with
upper block triangular matrices.
-/

public section

open Matrix

namespace TauCeti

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

/-- A last-block index has the given block and coordinate as its underlying index. -/
@[simp] theorem LeadingIdx.coe_last (i : Fin n) (a : α i) :
    (LeadingIdx.last i a).val = ⟨i, a⟩ := (rfl)

@[simp] theorem leadingEquivLast_apply (p : LeadingIdx α (Fin.last n)) :
    leadingEquivLast α p = p.val := (rfl)

@[simp] theorem leadingEquivLast_symm_apply (p : Σ i : Fin n, α i) :
    (leadingEquivLast α).symm p = ⟨p, p.fst.isLt⟩ := (rfl)

@[simp] theorem leadingSumEquiv_apply_inl (i : Fin n) (p : LeadingIdx α i.castSucc) :
    leadingSumEquiv i (Sum.inl p) = LeadingIdx.old i p := by
  apply Subtype.ext
  simp [leadingSumEquiv, Equiv.subtypeEquivRight_apply, subtypeOrEquiv_symm_inl]

@[simp] theorem leadingSumEquiv_apply_inr (i : Fin n) (a : α i) :
    leadingSumEquiv i (Sum.inr a) = LeadingIdx.last i a := by
  apply Subtype.ext
  simp [leadingSumEquiv, Equiv.subtypeEquivRight_apply, subtypeOrEquiv_symm_inr,
    Equiv.sigmaSubtype]

@[simp] theorem leadingSumEquiv_symm_apply_old (i : Fin n) (p : LeadingIdx α i.castSucc) :
    (leadingSumEquiv i).symm (LeadingIdx.old i p) = Sum.inl p :=
  (leadingSumEquiv i).symm_apply_eq.mpr (leadingSumEquiv_apply_inl i p).symm

@[simp] theorem leadingSumEquiv_symm_apply_last (i : Fin n) (a : α i) :
    (leadingSumEquiv i).symm (LeadingIdx.last i a) = Sum.inr a :=
  (leadingSumEquiv i).symm_apply_eq.mpr (leadingSumEquiv_apply_inr i a).symm

/-- A leading index at a successor step that lies outside the earlier blocks is a last-block
index. -/
theorem LeadingIdx.eq_last_of_not_lt (i : Fin n) (p : LeadingIdx α i.succ)
    (h : ¬ p.val.fst.val < i.val) : ∃ a, p = LeadingIdx.last i a := by
  obtain ⟨⟨j, a⟩, hj⟩ := p
  have he : j = i := Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hj) (not_lt.mp h))
  subst j
  exact ⟨a, Subtype.ext rfl⟩

/-- A family of leading matrices compatible under the coordinate inclusion is determined by the
full matrix at the final step. -/
theorem LeadingIdx.eq_of_compatible {S : Type*}
    (C : (k : Fin (n + 1)) → Matrix (LeadingIdx α k) (LeadingIdx α k) S)
    (A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S)
    (hlast : ∀ q p, C (Fin.last n) q p = A q.val p.val)
    (hstep : ∀ (i : Fin n) q p,
      C i.castSucc q p = C i.succ (LeadingIdx.old i q) (LeadingIdx.old i p)) :
    ∀ k q p, C k q p = A q.val p.val := fun k ↦ by
  induction k using Fin.reverseInduction with
  | last => exact hlast
  | cast i ih => exact fun q p ↦ (hstep i q p).trans (ih _ _)

end FinLeadingIdx

section SuccessiveBlocks

variable {n : ℕ} {α : Fin n → Type*} {S : Type*} [Semiring S]
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- The submatrices of an upper block triangular matrix on successive leading index sets
intertwine the coordinate inclusion. -/
theorem _root_.Matrix.BlockTriangular.submatrix_mul_inclusion_old
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n) :
    A.submatrix Subtype.val Subtype.val *
        (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix id (LeadingIdx.old i) =
      (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix id (LeadingIdx.old i) *
        A.submatrix Subtype.val Subtype.val :=
  hA.submatrix_mul_inclusion (p := fun j ↦ j.val < i.castSucc.val)
    (q := fun j ↦ j.val < i.succ.val)
    (Fin.isLowerSet_iff_exists_eq_setOf_val_lt.mpr ⟨_, rfl⟩) (fun _ hj ↦ Nat.lt_succ_of_lt hj)

omit [∀ i, DecidableEq (α i)] in
/-- A matrix relation `G.map τ * A₁ = A₂ * G` with upper block triangular `A₁` and `G`
restricts to each leading block. -/
theorem _root_.Matrix.BlockTriangular.toBlock_map_mul_of_gauge
    (τ : S →+* S)
    {A₁ A₂ G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA₁ : A₁.BlockTriangular Sigma.fst) (hG : G.BlockTriangular Sigma.fst)
    (hgauge : G.map τ * A₁ = A₂ * G) (k : Fin (n + 1)) :
    (G.toBlock (fun j ↦ j.fst.val < k.val) (fun j ↦ j.fst.val < k.val)).map τ *
        A₁.toBlock (fun j ↦ j.fst.val < k.val) (fun j ↦ j.fst.val < k.val) =
      A₂.toBlock (fun j ↦ j.fst.val < k.val) (fun j ↦ j.fst.val < k.val) *
        G.toBlock (fun j ↦ j.fst.val < k.val) (fun j ↦ j.fst.val < k.val) := by
  have hdn : ∀ ⦃i j : Σ r : Fin n, α r⦄, j.fst ≤ i.fst → i.fst.val < k.val →
      j.fst.val < k.val := fun _ _ hji hi ↦ lt_of_le_of_lt hji hi
  have h₁ := hA₁.toSquareBlockProp_mul hdn (G.map τ)
  have h₂ := hG.toSquareBlockProp_mul hdn A₂
  rw [hgauge] at h₁
  simp only [Matrix.toBlock_def, Matrix.submatrix_map] at h₁ h₂ ⊢
  exact h₁.symm.trans h₂

/-- The last-block coordinate projection intertwines a leading matrix with its last diagonal
block. -/
theorem _root_.Matrix.BlockTriangular.submatrix_last_eq_mul_submatrix_one
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n) (D : Matrix (α i) (α i) S)
    (hdiag : ∀ a₁ a₂, A ⟨i, a₁⟩ ⟨i, a₂⟩ = D a₁ a₂) :
    (A.submatrix Subtype.val Subtype.val).submatrix (LeadingIdx.last i) id =
      D * (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S).submatrix
        (LeadingIdx.last i) id := by
  let C : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S :=
    A.submatrix Subtype.val Subtype.val
  have hs (a : α i) (p : LeadingIdx α i.succ) (hp : C (LeadingIdx.last i a) p ≠ 0) :
      p ∈ Set.range (LeadingIdx.last i) := by
    obtain ⟨c, rfl⟩ := LeadingIdx.eq_last_of_not_lt i p fun hlt ↦ hp (hA hlt)
    exact ⟨c, rfl⟩
  have hright := Matrix.submatrix_mul_of_injective C
    (1 : Matrix (LeadingIdx α i.succ) (LeadingIdx α i.succ) S)
    (LeadingIdx.last i) (LeadingIdx.last i) id (LeadingIdx.last i).injective hs
  rw [Matrix.mul_one, show C.submatrix (LeadingIdx.last i) (LeadingIdx.last i) =
      D from Matrix.ext hdiag] at hright
  exact hright

omit [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] in
/-- Extension by zero from the earlier blocks agrees with the vector there and vanishes on the
new block. -/
theorem LeadingIdx.extendByZero_old_apply (i : Fin n) (v : LeadingIdx α i.castSucc → S)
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
theorem LeadingIdx.extendByZero_old_add_extendByZero_last (i : Fin n) (v : LeadingIdx α i.succ → S)
    (p : LeadingIdx α i.succ) :
    Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (LinearMap.funLeft S S (LeadingIdx.old i) v) p +
      Function.ExtendByZero.linearMap S S (LeadingIdx.last i)
        (LinearMap.funLeft S S (LeadingIdx.last i) v) p = v p := by
  rw [LeadingIdx.extendByZero_old_apply]
  by_cases h : p.val.fst.val < i.val
  · rw [dite_eq_left h, Function.ExtendByZero.linearMap_apply_of_notMem_range,
      add_zero]
    · -- The subtype constructor with the same value recovers p by proof irrelevance.
      rfl
    · rintro ⟨a, rfl⟩; exact lt_irrefl _ h
  · rw [dite_eq_right h, zero_add]
    obtain ⟨a, rfl⟩ := LeadingIdx.eq_last_of_not_lt i p h
    exact Function.ExtendByZero.linearMap_apply_of_injective S
      (LeadingIdx.last i).injective _ a

omit [∀ i, DecidableEq (α i)] in
/-- The leading action of an upper block triangular matrix commutes with extension by zero
from the earlier blocks. -/
theorem _root_.Matrix.BlockTriangular.submatrix_mulVec_extendByZero_old
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockTriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.castSucc → S) :
    G.submatrix Subtype.val Subtype.val *ᵥ
        (Function.ExtendByZero.linearMap S S (LeadingIdx.old i) v) =
      Function.ExtendByZero.linearMap S S (LeadingIdx.old i)
        (G.submatrix Subtype.val Subtype.val *ᵥ v) := by
  classical
  have he := hG.submatrix_mul_inclusion_old i
  have hv := congrArg (fun A ↦ A *ᵥ v) he
  have hext (w : LeadingIdx α i.castSucc → S) :
      Function.ExtendByZero.linearMap S S (LeadingIdx.old i) w =
        Function.extend (LeadingIdx.old i) w 0 :=
    funext (Function.ExtendByZero.linearMap_apply S S _ w)
  simpa only [← Matrix.mulVec_mulVec, ← Matrix.mulVec_extend_zero (LeadingIdx.old i).injective,
    Matrix.one_mulVec, hext] using hv

/-- A block unitriangular matrix acts as the identity on the last block of a leading vector. -/
theorem _root_.Matrix.BlockUnitriangular.submatrix_mulVec_last
    {G : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hG : G.BlockUnitriangular Sigma.fst) (i : Fin n) (v : LeadingIdx α i.succ → S)
    (a : α i) :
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

/-- The scalar map of the earlier-block inclusion matrix intertwines consecutive leading blocks. -/
theorem _root_.Matrix.BlockTriangular.toMatrix_extendByZero_old_map_mul
    {n : ℕ} {α : Fin n → Type*} {S : Type*} [CommSemiring S]
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (τ : S →+* S)
    {A : Matrix (Σ i : Fin n, α i) (Σ i : Fin n, α i) S}
    (hA : A.BlockTriangular Sigma.fst) (i : Fin n) :
    (LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
        (Function.ExtendByZero.linearMap S S (LeadingIdx.old i))).map τ *
        A.submatrix Subtype.val Subtype.val =
      A.submatrix Subtype.val Subtype.val *
        LinearMap.toMatrix (Pi.basisFun S _) (Pi.basisFun S _)
          (Function.ExtendByZero.linearMap S S (LeadingIdx.old i)) := by
  simp only [Function.ExtendByZero.toMatrix_linearMap, Matrix.map_submatrix_one]
  exact (hA.submatrix_mul_inclusion_old i).symm

end TauCeti
