/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.NegOnePow
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Reflection
public import TauCeti.LinearAlgebra.Graded.Multilinear
public import TauCeti.Data.List.ProdOfFn

/-!
# Signed insertion of graded multilinear maps

This file defines one-slot substitution of multilinear maps.  The inputs are split into a prefix,
the block consumed by the inserted map, and a suffix.  Using sum types for these three blocks keeps
the evaluation rule definitional and avoids transports between propositionally equal finite
arities.

For graded maps, inserting a map of degree `q` after homogeneous prefix inputs of degrees `d i`
contributes the Koszul coefficient

`(-1) ^ (q * ∑ i, d i)`.

The signed operation takes the intended degrees of the homogeneous prefix inputs as an explicit
parameter.  The API does not enforce that these degrees correspond to the inputs; on the intended
component the sign is a scalar, so the result is again a multilinear map.  The homogeneity theorem
proves that insertion adds the degrees of the outer and inner operations.

## Main definitions

* `MultilinearMap.evalNat`: evaluate a finite-arity map on a natural-indexed input family.
* `TauCeti.replaceBlock`: collapse a consecutive block in a natural-indexed family.  Collapsing
  a block of homogeneous entries to a homogeneous entry keeps the family homogeneous
  (`TauCeti.replaceBlock_mem`), replacing a block of one entry is `Function.update`
  (`TauCeti.replaceBlock_one`), collapsing a block of a family in a monoid to the product of
  its entries keeps the product of the family (`TauCeti.prod_ofFn_replaceBlock`), and multiplying
  two neighbouring entries commutes with replacing a block
  (`TauCeti.replaceBlock_two_replaceBlock_add` and its neighbours).
* `TauCeti.IsComposableString`: natural-indexed arrows `aᵢ ⟶ bᵢ` forming a composable string;
  blocks of a composable string, and replacements of blocks, are composable
  (`TauCeti.IsComposableString.block`, `TauCeti.IsComposableString.replaceBlock`).
* `Fin.blockEquiv` and `Fin.oneSlotEquiv`: canonical reindexings for one-slot substitution.
* `MultilinearMap.oneSlot`: substitute one multilinear map into a specified block of another.
* `MultilinearMap.koszulSign`: the sign acquired by crossing the prefix inputs.
* `MultilinearMap.signedOneSlot`: one-slot substitution scaled by the Koszul sign for supplied
  prefix degrees, correct when the prefix inputs have those degrees.

## References

* Ezra Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1--2.
* Bernhard Keller, *Introduction to A-infinity algebras and modules*, Section 3.1.
-/

public section

open scoped BigOperators
open TauCeti
open MultilinearMap

universe uR uα uβ uγ uM uN

namespace MultilinearMap

section EvalNat

variable {R : Type uR} {M : Type uM} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Evaluate an arity-`k` operation on the first `k` entries of a family indexed by the naturals. -/
def evalNat {k : ℕ} {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N) (x : ℕ → M) : N :=
  f fun i ↦ x i.val

theorem evalNat_def {k : ℕ} {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N) (x : ℕ → M) :
    evalNat f x = f (fun i ↦ x i.val) := (rfl)

/-- `evalNat` only reads the entries whose indices are below the operation's arity. -/
theorem evalNat_congr {k : ℕ} {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N) {x y : ℕ → M}
    (h : ∀ i < k, x i = y i) : evalNat f x = evalNat f y := by
  rw [evalNat_def, evalNat_def]
  congr 1
  funext i
  exact h i i.isLt

@[simp]
theorem evalNat_smul {k : ℕ} {N : Type uN} [AddCommMonoid N] [Module R N]
    [SMulCommClass R R N]
    (c : R) (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ M) N) (x : ℕ → M) :
    evalNat (c • f) x = c • evalNat f x := by
  simp [evalNat]

@[simp]
theorem evalNat_one {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ M) N) (x : ℕ → M) :
    evalNat f x = f ![x 0] := by
  exact congrArg f (FinVec.etaExpand_eq _).symm

@[simp]
theorem evalNat_two {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 2 ↦ M) N) (x : ℕ → M) :
    evalNat f x = f ![x 0, x 1] := by
  exact congrArg f (FinVec.etaExpand_eq _).symm

@[simp]
theorem evalNat_three {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 3 ↦ M) N) (x : ℕ → M) :
    evalNat f x = f ![x 0, x 1, x 2] := by
  exact congrArg f (FinVec.etaExpand_eq _).symm

@[simp]
theorem evalNat_four {N : Type uN} [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin 4 ↦ M) N) (x : ℕ → M) :
    evalNat f x = f ![x 0, x 1, x 2, x 3] := by
  exact congrArg f (FinVec.etaExpand_eq _).symm

/-- **Reindexing composite terms.** A sum over `k ≤ n` of an operation `F (n - k)` fed the output
of `G k` on the first `k` entries of `b` and the next `n - k` entries of `b`, written with
`Fin (n + 1)`, is the same sum over `Finset.range (n + 1)` written with `evalNat`. -/
theorem sum_fin_apply_apply_eq_sum_range_evalNat {V W : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    (F : (j : ℕ) → V → MultilinearMap (RingHom.id R) (fun _ : Fin j ↦ M) W)
    (G : (i : ℕ) → MultilinearMap (RingHom.id R) (fun _ : Fin i ↦ M) V) (n : ℕ) (b : ℕ → M) :
    ∑ k : Fin (n + 1), F (n - k) (G k fun l ↦ b l) (fun l ↦ b (k + l)) =
      ∑ k ∈ Finset.range (n + 1), evalNat (F (n - k) (evalNat (G k) b)) fun j ↦ b (k + j) :=
  Fin.sum_univ_eq_sum_range (fun k ↦ F (n - k) (G k fun l ↦ b l) fun l ↦ b (k + l)) (n + 1)

end EvalNat

section OneSlot

variable {R : Type uR} {M : Type uM} {N : Type uN}
  [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private def OneSlotArity (β : Type uβ) : α ⊕ (Unit ⊕ γ) → Type uβ
  | .inl _ => ULift.{uβ} Unit
  | .inr (.inl _) => β
  | .inr (.inr _) => ULift.{uβ} Unit

private def oneSlotIndexEquiv (α : Type uα) (β : Type uβ) (γ : Type uγ) :
    (Σ i, OneSlotArity (α := α) (γ := γ) β i) ≃ α ⊕ (β ⊕ γ) where
  toFun
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr (.inl ()), j⟩ => .inr (.inl j)
    | ⟨.inr (.inr i), _⟩ => .inr (.inr i)
  invFun
    | .inl i => ⟨.inl i, ⟨()⟩⟩
    | .inr (.inl j) => ⟨.inr (.inl ()), j⟩
    | .inr (.inr i) => ⟨.inr (.inr i), ⟨()⟩⟩
  left_inv
    | ⟨.inl _, ⟨()⟩⟩ => rfl
    | ⟨.inr (.inl ()), _⟩ => rfl
    | ⟨.inr (.inr _), ⟨()⟩⟩ => rfl
  right_inv x := by rcases x with i | (j | i) <;> rfl

private def unaryId : MultilinearMap (RingHom.id R) (fun _ : ULift.{uβ} Unit ↦ M) M where
  toFun x := x ⟨()⟩
  map_update_add' _ i := by rcases i with ⟨i⟩; rcases i with ⟨⟩; simp
  map_update_smul' _ i := by rcases i with ⟨i⟩; rcases i with ⟨⟩; simp

private def oneSlotMaps {α : Type uα} {β : Type uβ} {γ : Type uγ}
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) :
    (i : α ⊕ (Unit ⊕ γ)) → MultilinearMap (RingHom.id R) (fun _ : OneSlotArity β i ↦ M) M
  | .inl _ => unaryId
  | .inr (.inl _) => g
  | .inr (.inr _) => unaryId

/-- Substitute `g` into the middle input of `f`.

The domain is divided into prefix inputs `α`, the inputs `β` consumed by `g`, and suffix
inputs `γ`.  Correspondingly, `f` has prefix inputs, one middle input, and suffix inputs. -/
def oneSlot {α : Type uα} {β : Type uβ} {γ : Type uγ}
    (f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N)
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) :
    MultilinearMap (RingHom.id R) (fun _ : α ⊕ (β ⊕ γ) ↦ M) N :=
  (f.compMultilinearMap (oneSlotMaps g)).domDomCongr (oneSlotIndexEquiv α β γ)

/-- Evaluating `oneSlot f g` substitutes the value of `g` on the middle block between the
unchanged prefix and suffix inputs of `f`. -/
@[simp]
theorem oneSlot_apply {α : Type uα} {β : Type uβ} {γ : Type uγ}
    (f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N)
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) (x : α ⊕ (β ⊕ γ) → M) :
    oneSlot f g x = f (Sum.elim (fun i ↦ x (.inl i)) <|
      Sum.elim (fun _ ↦ g fun j ↦ x (.inr (.inl j))) (fun i ↦ x (.inr (.inr i)))) :=
  by
    rw [oneSlot, _root_.MultilinearMap.domDomCongr_apply,
      _root_.MultilinearMap.compMultilinearMap_apply]
    congr 1
    funext i
    rcases i with i | (i | i)
    · rfl
    · rcases i with ⟨⟩
      congr 1
    · rfl

end OneSlot

end MultilinearMap

namespace TauCeti

/-- Replace the block of `s` entries at position `p` of a natural-indexed family by `v`. -/
def replaceBlock {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) : ℕ → α := fun i ↦
  if i < p then x i else if i = p then v else x (i + s - 1)

@[simp]
theorem replaceBlock_of_lt {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) {i : ℕ} (h : i < p) :
    replaceBlock x p s v i = x i := by simp [replaceBlock, h]

@[simp]
theorem replaceBlock_self {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) :
    replaceBlock x p s v p = v := by simp [replaceBlock]

@[simp]
theorem replaceBlock_of_gt {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) {i : ℕ} (h : p < i) :
    replaceBlock x p s v i = x (i + s - 1) := by
  simp only [replaceBlock]
  split_ifs with h₁ h₂
  · exact absurd h₁ (by omega)
  · exact absurd h₂ (by omega)
  · rfl

/-- `replaceBlock` as a case distinction on the position relative to the block. -/
theorem replaceBlock_apply {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x p s v i = if i < p then x i else if i = p then v else x (i + s - 1) :=
  (rfl)

/-- Replacing a block of a family of length `n` by its last entry leaves the last entry
of the family unchanged. -/
theorem replaceBlock_last {α : Type*} (a : ℕ → α) {n p d : ℕ} (hpd : p + d ≤ n) :
    replaceBlock a p d (a (p + d - 1)) (p + 1 + (n - p - d) - 1) = a (n - 1) := by
  rcases Nat.eq_or_lt_of_le (show p ≤ p + 1 + (n - p - d) - 1 by omega) with he | hlt
  · rw [← he, replaceBlock_self, show p + d - 1 = n - 1 by omega]
  · rw [replaceBlock_of_gt _ _ _ _ hlt, show p + 1 + (n - p - d) - 1 + d - 1 = n - 1 by omega]

/-- Replacing a block by its first entry leaves the first entry of the family unchanged. -/
theorem replaceBlock_zero {α : Type*} (b : ℕ → α) (p d : ℕ) :
    replaceBlock b p d (b p) 0 = b 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact replaceBlock_self _ _ _ _
  · exact replaceBlock_of_lt _ _ _ _ hp

/-- After replacing a block at the start of a family by one entry, the entries after it are those
of the family shifted by the length of the block. -/
theorem replaceBlock_zero_succ {α : Type*} (x : ℕ → α) (s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x 0 s v (i + 1) = x (i + s) := by
  rw [replaceBlock_of_gt _ _ _ _ (Nat.succ_pos i)]
  congr 1
  omega

/-- Replacing a block commutes with dropping the first entry of a family. -/
theorem replaceBlock_succ_succ {α : Type*} (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    replaceBlock x (p + 1) s v (i + 1) = replaceBlock (fun j ↦ x (j + 1)) p s v i := by
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- After replacing a block of two entries before the position `p`, the entry at `p + l` is the
entry of the family at `p + 1 + l`. -/
theorem replaceBlock_two_add_of_lt {α : Type*} (x : ℕ → α) {k p : ℕ} (h : k < p) (v : α)
    (l : ℕ) : replaceBlock x k 2 v (p + l) = x (p + 1 + l) := by
  rw [replaceBlock_of_gt _ _ _ _ (by omega)]
  exact congrArg x (by omega)

/-- Replacing a block of two entries after the `s` entries from `p` on leaves those entries
unchanged. -/
theorem replaceBlock_add_add_two {α : Type*} (x : ℕ → α) (p s t : ℕ) (v : α) :
    (fun l : Fin s ↦ replaceBlock x (p + s + t) 2 v (p + l)) = fun l : Fin s ↦ x (p + l) :=
  funext fun l ↦ replaceBlock_of_lt _ _ _ _ (by omega)

/-! The following lemmas commute the product of the entries `k` and `k + 1` of a family,
`replaceBlock x k 2 (x k * x (k + 1))`, with the replacement of a block of `s` entries by an
entry `v`, `replaceBlock x p s v`. -/

/-- Multiplying two entries before a replaced block commutes with the replacement. -/
theorem replaceBlock_two_replaceBlock_succ_of_lt {α : Type*} [Mul α] (x : ℕ → α) {k p : ℕ}
    (h : k < p) (s : ℕ) (v : α) :
    replaceBlock (replaceBlock x (p + 1) s v) k 2
        (replaceBlock x (p + 1) s v k * replaceBlock x (p + 1) s v (k + 1)) =
      replaceBlock (replaceBlock x k 2 (x k * x (k + 1))) p s v := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Multiplying the entry that replaces a block by the entry before it replaces the block and
that entry by their product. -/
theorem replaceBlock_two_replaceBlock_succ_self {α : Type*} [Mul α] (x : ℕ → α) (p s : ℕ)
    (v : α) :
    replaceBlock (replaceBlock x (p + 1) s v) p 2
        (replaceBlock x (p + 1) s v p * replaceBlock x (p + 1) s v (p + 1)) =
      replaceBlock x p (s + 1) (x p * v) := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- Multiplying the entry that replaces a block by the entry after it replaces the block and
that entry by their product. -/
theorem replaceBlock_two_replaceBlock_self {α : Type*} [Mul α] (x : ℕ → α) (p s : ℕ) (v : α) :
    replaceBlock (replaceBlock x p s v) p 2
        (replaceBlock x p s v p * replaceBlock x p s v (p + 1)) =
      replaceBlock x p (s + 1) (v * x (p + s)) := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega) |
    exact congrArg (v * x ·) (by omega)

/-- Multiplying two entries after a replaced block commutes with the replacement. -/
theorem replaceBlock_two_replaceBlock_add {α : Type*} [Mul α] (x : ℕ → α) (p t s : ℕ) (v : α) :
    replaceBlock (replaceBlock x p s v) (p + 1 + t) 2
        (replaceBlock x p s v (p + 1 + t) * replaceBlock x p s v (p + 1 + t + 1)) =
      replaceBlock (replaceBlock x (p + s + t) 2 (x (p + s + t) * x (p + s + t + 1))) p s v := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega) |
    exact congrArg₂ (x · * x ·) (by omega) (by omega)

/-- Multiplying two neighbouring entries of a block and then replacing the shortened block is
replacing the original block. -/
theorem replaceBlock_replaceBlock_two_add {α : Type*} [Mul α] (x : ℕ → α) {m s : ℕ} (h : m < s)
    (p : ℕ) (v : α) :
    replaceBlock (replaceBlock x (p + m) 2 (x (p + m) * x (p + m + 1))) p s v =
      replaceBlock x p (s + 1) v := by
  funext j
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega | exact congrArg x (by omega)

/-- Multiplying two neighbouring entries from the position `p` on commutes with dropping the
first `p` entries of a family. -/
theorem replaceBlock_two_add_apply_add {α : Type*} [Mul α] (x : ℕ → α) (p m l : ℕ) :
    replaceBlock x (p + m) 2 (x (p + m) * x (p + m + 1)) (p + l) =
      replaceBlock (fun l ↦ x (p + l)) m 2 (x (p + m) * x (p + (m + 1))) l := by
  simp only [replaceBlock_apply]
  split_ifs <;> first | rfl | omega

/-- A function applied entrywise commutes with replacing a block of entries. -/
theorem apply_replaceBlock {α β : Type*} (g : α → β) (x : ℕ → α) (p s : ℕ) (v : α) (i : ℕ) :
    g (replaceBlock x p s v i) = replaceBlock (fun j ↦ g (x j)) p s (g v) i := by
  simp only [replaceBlock]
  split_ifs <;> rfl

/-- A function of two arguments applied entrywise to two families commutes with replacing the
same block of entries in both. -/
theorem apply₂_replaceBlock {α β γ : Type*} (g : α → β → γ) (x : ℕ → α) (y : ℕ → β) (p s : ℕ)
    (v : α) (w : β) (i : ℕ) :
    g (replaceBlock x p s v i) (replaceBlock y p s w i) =
      replaceBlock (fun j ↦ g (x j) (y j)) p s (g v w) i := by
  simp only [replaceBlock]
  split_ifs <;> rfl

/-- Replacing a block of one entry is updating that entry. -/
theorem replaceBlock_one {α : Type*} (x : ℕ → α) (p : ℕ) (v : α) :
    replaceBlock x p 1 v = Function.update x p v := by
  funext i
  rcases lt_trichotomy i p with h | rfl | h
  · rw [replaceBlock_of_lt _ _ _ _ h, Function.update_of_ne h.ne]
  · rw [replaceBlock_self, Function.update_self]
  · rw [replaceBlock_of_gt _ _ _ _ h, Nat.add_sub_cancel, Function.update_of_ne h.ne']

/-- Replacing an entry by itself does not change a family. -/
@[simp]
theorem replaceBlock_one_self {α : Type*} (x : ℕ → α) (p : ℕ) :
    replaceBlock x p 1 (x p) = x := by
  rw [replaceBlock_one, Function.update_eq_self]

/-- Replacing the entry at `p` of a family by `v` changes the sum of its first `m` entries by
`v - x p` when `p < m`, and does not change it otherwise. -/
theorem sum_range_replaceBlock_one {β : Type*} [AddCommGroup β] (x : ℕ → β) (p : ℕ) (v : β)
    (m : ℕ) :
    ∑ i ∈ Finset.range m, replaceBlock x p 1 v i =
      ∑ i ∈ Finset.range m, x i + if p < m then v - x p else 0 := by
  rw [replaceBlock_one]
  split_ifs with h
  · rw [Finset.sum_update_of_mem (Finset.mem_range.2 h),
      Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_range.2 h)]
    abel
  · rw [Finset.sum_update_of_notMem (by simpa using h), add_zero]

/-- Collapsing a block of a family of homogeneous entries to a homogeneous entry gives a family of
homogeneous entries, whose degrees are collapsed in the same way. -/
theorem replaceBlock_mem {ι σ M : Type*} [SetLike σ M] (S : ι → σ) {x : ℕ → M} {e : ℕ → ι}
    {n p s : ℕ} (hx : ∀ i < n, x i ∈ S (e i)) {v : M} {k : ι} (hv : v ∈ S k) (hps : p + s ≤ n)
    {i : ℕ} (hi : i < p + 1 + (n - p - s)) :
    replaceBlock x p s v i ∈ S (replaceBlock e p s k i) := by
  rcases lt_trichotomy i p with h | rfl | h
  · rw [replaceBlock_of_lt _ _ _ _ h, replaceBlock_of_lt _ _ _ _ h]
    exact hx i (by omega)
  · rwa [replaceBlock_self, replaceBlock_self]
  · rw [replaceBlock_of_gt _ _ _ _ h, replaceBlock_of_gt _ _ _ _ h]
    exact hx _ (by omega)

/-- Collapsing a block of a family in a monoid to the product of its entries does not change the
product of the family. -/
theorem prod_ofFn_replaceBlock {M : Type*} [Monoid M] (b : ℕ → M) (p d t : ℕ) :
    (List.ofFn fun j : Fin (p + 1 + t) ↦
        replaceBlock b p d (List.ofFn fun j : Fin d ↦ b (p + j)).prod j).prod =
      (List.ofFn fun j : Fin (p + d + t) ↦ b j).prod := by
  induction t with
  | zero =>
    rw [add_zero, add_zero, List.prod_ofFn_val_succ, List.prod_ofFn_val_add b p d,
      replaceBlock_self, List.prod_ofFn_val_congr fun i hi ↦ replaceBlock_of_lt b p d _ hi]
  | succ t ih =>
    rw [← add_assoc, List.prod_ofFn_val_succ, ih, ← add_assoc (p + d), List.prod_ofFn_val_succ,
      replaceBlock_of_gt _ _ _ _ (by omega : p < p + 1 + t)]
    congr 2
    omega

section IsComposableString

variable {α : Type*}

/-- The arrows `aᵢ ⟶ bᵢ`, for `i < n`, of a natural-indexed family form a **composable string**
in the input order of `A∞` operations: the source of each arrow is the target of the next one. -/
structure IsComposableString (a b : ℕ → α) (n : ℕ) : Prop where
  /-- The target of the arrow after the `i`-th is the source of the `i`-th. -/
  eq : ∀ i, i + 1 < n → b (i + 1) = a i

/-- A block of a composable string is composable. -/
theorem IsComposableString.block {a b : ℕ → α} {n p s : ℕ} (h : IsComposableString a b n)
    (hps : p + s ≤ n) : IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) s :=
  ⟨fun j hj ↦ by simpa [Nat.add_assoc] using h.eq (p + j) (by omega)⟩

/-- Replacing a nonempty block of a composable string by an arrow from the source of its last arrow
to the target of its first leaves a composable string. -/
theorem IsComposableString.replaceBlock {a b : ℕ → α} {n p s : ℕ} (h : IsComposableString a b n)
    (hs : 1 ≤ s) (hps : p + s ≤ n) :
    IsComposableString (TauCeti.replaceBlock a p s (a (p + s - 1)))
      (TauCeti.replaceBlock b p s (b p)) (p + 1 + (n - p - s)) := by
  refine ⟨fun i hi ↦ ?_⟩
  rcases lt_trichotomy (i + 1) p with hlt | heq | hgt
  · rw [replaceBlock_of_lt _ _ _ _ hlt, replaceBlock_of_lt _ _ _ _ (by omega)]
    exact h.eq i (by omega)
  · rw [← heq, replaceBlock_self, replaceBlock_of_lt _ _ _ _ (by omega)]
    exact h.eq i (by omega)
  · rw [replaceBlock_of_gt _ _ _ _ hgt]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hgt) with rfl | hip
    · rw [replaceBlock_self]
      convert h.eq (p + s - 1) (by omega) using 2
      omega
    · rw [replaceBlock_of_gt _ _ _ _ hip]
      convert h.eq (i + s - 1) (by omega) using 2
      omega

/-- If a string is not composable, then for every decomposition `n = p + s + t` either the block
of length `s` at `p` is not composable, or replacing it by a single arrow leaves a string which is
not composable. -/
theorem not_isComposableString_block_or_replaceBlock {a b : ℕ → α} {n p s : ℕ}
    (h : ¬ IsComposableString a b n) :
    ¬ IsComposableString (fun j ↦ a (p + j)) (fun j ↦ b (p + j)) s ∨
      ¬ IsComposableString (replaceBlock a p s (a (p + s - 1))) (replaceBlock b p s (b p))
        (p + 1 + (n - p - s)) := by
  obtain ⟨j, hj, hne⟩ : ∃ j, ∃ (_ : j + 1 < n), b (j + 1) ≠ a j := by
    by_contra! hc
    exact h ⟨hc⟩
  by_cases hblock : p ≤ j ∧ j + 1 < p + s
  · refine .inl fun hc ↦ hne ?_
    simpa [show p + (j - p) = j by omega, show p + (j - p + 1) = j + 1 by omega] using
      hc.eq (j - p) (by omega)
  · refine .inr fun hc ↦ hne ?_
    rcases Nat.lt_or_ge j p with hjp | hjp
    · have e := hc.eq j (by omega)
      rw [replaceBlock_of_lt _ _ _ _ hjp] at e
      rcases Nat.lt_or_ge (j + 1) p with hj1 | hj1
      · rwa [replaceBlock_of_lt _ _ _ _ hj1] at e
      · rwa [show j + 1 = p by omega, replaceBlock_self, ← show j + 1 = p by omega] at e
    · have e := hc.eq (j + 1 - s) (by omega)
      rw [replaceBlock_of_gt _ _ _ _ (by omega), show j + 1 - s + 1 + s - 1 = j + 1 by omega] at e
      rcases Nat.eq_or_lt_of_le (show p ≤ j + 1 - s by omega) with hp | hp
      · rwa [← hp, replaceBlock_self, show p + s - 1 = j by omega] at e
      · rwa [replaceBlock_of_gt _ _ _ _ hp, show j + 1 - s + s - 1 = j by omega] at e

end IsComposableString

end TauCeti

namespace MultilinearMap

open TauCeti

/-- Evaluating an operation on a tuple whose replaced entry is scaled scales the value: the
replaced entry sits in a single slot, in which the operation is linear. -/
theorem evalNat_replaceBlock_smul {u : ℕ} {N : Type uN}
    {R : Type uR} {A : Type uA} [Semiring R] [AddCommMonoid A] [Module R A]
    [AddCommMonoid N] [Module R N]
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin u ↦ A) N)
    (x : ℕ → A) {p : ℕ} (s : ℕ) (hp : p < u) (c : R) (v : A) :
    evalNat f (replaceBlock x p s (c • v)) = c • evalNat f (replaceBlock x p s v) := by
  have hupd (w : A) : (fun i : Fin u ↦ replaceBlock x p s w i.val) =
      Function.update (fun i : Fin u ↦ replaceBlock x p s v i.val) ⟨p, hp⟩ w := by
    funext i
    by_cases hi : i = ⟨p, hp⟩
    · subst i
      simp
    · have h : (i : ℕ) ≠ p := by simpa [Fin.ext_iff] using hi
      simp [replaceBlock, Function.update_of_ne hi, h]
  rw [evalNat_def, evalNat_def, hupd (c • v), MultilinearMap.map_update_smul, ← hupd v,
    RingHom.id_apply]

end MultilinearMap

namespace Fin

/-- Identify a prefix, inserted block, and suffix with their total finite arity. -/
def blockEquiv (p s t : ℕ) : Fin p ⊕ (Fin s ⊕ Fin t) ≃ Fin (p + s + t) :=
  (Equiv.sumCongr (Equiv.refl (Fin p))
      (finSumFinEquiv : Fin s ⊕ Fin t ≃ Fin (s + t))).trans <|
    (finSumFinEquiv : Fin p ⊕ Fin (s + t) ≃ Fin (p + (s + t))).trans
      (finCongr (by omega))

@[simp]
theorem blockEquiv_inl_val (p s t : ℕ) (i : Fin p) :
    (blockEquiv p s t (.inl i) : ℕ) = i := by
  simp [blockEquiv]

@[simp]
theorem blockEquiv_middle_val (p s t : ℕ) (j : Fin s) :
    (blockEquiv p s t (.inr (.inl j)) : ℕ) = p + j := by
  simp [blockEquiv]

@[simp]
theorem blockEquiv_suffix_val (p s t : ℕ) (j : Fin t) :
    (blockEquiv p s t (.inr (.inr j)) : ℕ) = p + s + j := by
  simp [blockEquiv]
  omega

/-- Identify a prefix, one collapsed slot, and suffix with their total finite arity. -/
def oneSlotEquiv (p t : ℕ) : Fin p ⊕ (Unit ⊕ Fin t) ≃ Fin (p + 1 + t) :=
  (Equiv.sumCongr (Equiv.refl (Fin p))
    (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin t)))).trans (blockEquiv p 1 t)

@[simp]
theorem oneSlotEquiv_inl_val (p t : ℕ) (i : Fin p) :
    (oneSlotEquiv p t (.inl i) : ℕ) = i := by
  simp [oneSlotEquiv]

@[simp]
theorem oneSlotEquiv_middle_val (p t : ℕ) :
    (oneSlotEquiv p t (.inr (.inl ())) : ℕ) = p := by
  simp [oneSlotEquiv]

@[simp]
theorem oneSlotEquiv_suffix_val (p t : ℕ) (j : Fin t) :
    (oneSlotEquiv p t (.inr (.inr j)) : ℕ) = p + 1 + j := by
  simp [oneSlotEquiv]

end Fin

namespace MultilinearMap

section Homogeneous

variable {R : Type uR} {M : Type uM} {N : Type uN} {ι : Type*}
  [Semiring R] [AddCommMonoid ι] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]
  {σM : Type*} {σN : Type*} [SetLike σM M] [SetLike σN N]

/-- One-slot substitution adds the degree of the inserted map to the degree of the outer map. -/
@[grind →]
theorem IsHomogeneous.oneSlot {α : Type uα} {β : Type uβ} {γ : Type uγ}
    [Fintype α] [Fintype β] [Fintype γ]
    {f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N}
    {g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M}
    {A : α → ι → σM} {B : β → ι → σM} {C : γ → ι → σM}
    {D : ι → σM} {E : ι → σN} {p q : ι}
    (hf : IsHomogeneous f (Sum.elim A (Sum.elim (fun _ ↦ D) C)) E p)
    (hg : IsHomogeneous g B D q) :
    IsHomogeneous (f.oneSlot g) (Sum.elim A (Sum.elim B C)) E (q + p) := by
  rw [isHomogeneous_def]
  intro d x hx
  have hgx := hg.map_mem (fun i ↦ d (.inr (.inl i))) (fun i ↦ x (.inr (.inl i)))
    fun i ↦ hx (.inr (.inl i))
  have hfx := hf.map_mem
    (Sum.elim (fun i ↦ d (.inl i)) <| Sum.elim
      (fun _ ↦ (∑ i, d (.inr (.inl i))) + q) (fun i ↦ d (.inr (.inr i))))
    (Sum.elim (fun i ↦ x (.inl i)) <| Sum.elim
      (fun _ ↦ g fun j ↦ x (.inr (.inl j))) (fun i ↦ x (.inr (.inr i)))) <| by
      rintro (i | (_ | i))
      · exact hx (.inl i)
      · exact hgx
      · exact hx (.inr (.inr i))
  rw [← oneSlot_apply] at hfx
  convert hfx using 1
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  ac_rfl

end Homogeneous

section Signed

variable {R : Type uR}

section KoszulSign

variable [Ring R]

/-- The Koszul coefficient acquired when a degree-`q` operation crosses homogeneous inputs with
degrees `d i`. -/
def koszulSign {α : Type uα} [Fintype α] (q : ℤ) (d : α → ℤ) : R :=
  TauCeti.negOnePowCast R (q * ∑ i, d i)

/-- The Koszul coefficient is the ground-ring power of negative one. -/
@[simp]
theorem koszulSign_eq_negOnePowCast {α : Type uα} [Fintype α] (q : ℤ) (d : α → ℤ) :
    koszulSign (R := R) q d = TauCeti.negOnePowCast R (q * ∑ i, d i) := (rfl)

theorem koszulSign_add_degree {α : Type uα} [Fintype α] (q q' : ℤ) (d : α → ℤ) :
    koszulSign (R := R) (q + q') d =
      koszulSign (R := R) q d * koszulSign (R := R) q' d := by
  simp only [koszulSign, add_mul, TauCeti.negOnePowCast_add]

end KoszulSign

section SignedOneSlot

variable [CommRing R]

/-- Signed one-slot substitution using `d` as the supplied degrees of the homogeneous prefix
inputs.

The API does not enforce that `d` corresponds to the input components.  On the intended component
the sign is constant, so scalar multiplication preserves multilinearity. -/
def signedOneSlot {M : Type uM} {N : Type uN} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {α : Type uα} [Fintype α] {β : Type uβ} {γ : Type uγ}
    (q : ℤ) (d : α → ℤ)
    (f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N)
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) :
    MultilinearMap (RingHom.id R) (fun _ : α ⊕ (β ⊕ γ) ↦ M) N :=
  koszulSign (R := R) q d • f.oneSlot g

/-- Evaluating `signedOneSlot q d f g` gives the one-slot substitution formula multiplied by the
Koszul sign determined by `q` and the supplied prefix degrees `d`. -/
@[simp]
theorem signedOneSlot_apply {M : Type uM} {N : Type uN} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {α : Type uα} [Fintype α] {β : Type uβ} {γ : Type uγ}
    (q : ℤ) (d : α → ℤ)
    (f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N)
    (g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M) (x : α ⊕ (β ⊕ γ) → M) :
    signedOneSlot q d f g x = koszulSign (R := R) q d • f (Sum.elim (fun i ↦ x (.inl i)) <|
      Sum.elim (fun _ ↦ g fun j ↦ x (.inr (.inl j))) (fun i ↦ x (.inr (.inr i)))) :=
  by rw [signedOneSlot, smul_apply, oneSlot_apply]

end SignedOneSlot

end Signed

section SignedHomogeneous

variable {R : Type uR} {M : Type uM} {N : Type uN}
  [CommRing R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  {σM : Type*} {σN : Type*} [SetLike σM M] [SetLike σN N] [SMulMemClass σN R N]

/-- Signed one-slot substitution has the sum of the degrees of its two operations. -/
theorem IsHomogeneous.signedOneSlot {α : Type uα} {β : Type uβ} {γ : Type uγ}
    [Fintype α] [Fintype β] [Fintype γ]
    {f : MultilinearMap (RingHom.id R) (fun _ : α ⊕ (Unit ⊕ γ) ↦ M) N}
    {g : MultilinearMap (RingHom.id R) (fun _ : β ↦ M) M}
    {A : α → ℤ → σM} {B : β → ℤ → σM} {C : γ → ℤ → σM}
    {D : ℤ → σM} {E : ℤ → σN} {p q : ℤ} (d : α → ℤ)
    (hf : IsHomogeneous f (Sum.elim A (Sum.elim (fun _ ↦ D) C)) E p)
    (hg : IsHomogeneous g B D q) :
    IsHomogeneous (f.signedOneSlot q d g) (Sum.elim A (Sum.elim B C)) E (q + p) := by
  rw [MultilinearMap.signedOneSlot]
  exact (hf.oneSlot hg).smul (koszulSign q d)

grind_pattern IsHomogeneous.signedOneSlot =>
  IsHomogeneous (MultilinearMap.signedOneSlot q d f g) (Sum.elim A (Sum.elim B C)) E (q + p),
  IsHomogeneous g B D q

end SignedHomogeneous

end MultilinearMap
