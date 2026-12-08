/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Quiver.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Amalgamation of concatenated double words and subword mutation localization

This module realizes the BFZ weighted ice quiver of a concatenated word `w₁ ++ w₂` as the
amalgamation of `w₁.bfzQuiver` and `w₂.bfzQuiver` along their shared boundary vertices followed
by defrosting the interior boundary vertices (`List.bfzQuiver_append`), and deduces compatibility
with mutation at mutable vertices of either factor (`List.mutation_bfzQuiver_append_left`,
`List.mutation_bfzQuiver_append_right`).

For a three-word decomposition `u ++ v ++ w`, the same amalgamation realizes
`(u ++ v ++ w).bfzQuiver` as the amalgamation of `Q(u)`, `Q(v)`, and `Q(w)`
(`List.bfzQuiver_append_append`), showing that mutation at an internal mutable vertex of `v`
acts locally on the `Q(v)` factor (`List.mutation_bfzQuiver_subword`) and leaves all entries of
`fullMatrix` with a row or column outside the `v`-factor unchanged.
-/

public section

namespace List

open TauCeti

section SegmentHelpers

variable {I : Type*} [DecidableEq I]

/-- Left factor vertex embedding `w₁.BFZVertex ↪ (w₁ ++ w₂).BFZVertex`. -/
@[expose] def bfzConcatLeftEmb (w₁ w₂ : List (I ⊕ I)) :
    w₁.BFZVertex ↪ (w₁ ++ w₂).BFZVertex where
  toFun v := ⟨v.fst, ⟨v.snd, by simp only [bfzColorCount_append]; omega⟩⟩
  inj' u v h := by
    dsimp only at h
    have hfst : u.fst = v.fst := congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ x.fst) h
    have hsnd : (u.snd : ℕ) = v.snd := congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ (x.snd : ℕ)) h
    exact bfzVertex_ext hfst hsnd

@[simp]
theorem bfzConcatLeftEmb_apply (w₁ w₂ : List (I ⊕ I)) (v : w₁.BFZVertex) :
    (bfzConcatLeftEmb w₁ w₂ v).fst = v.fst ∧
      ((bfzConcatLeftEmb w₁ w₂ v).snd : ℕ) = v.snd :=
  ⟨rfl, rfl⟩

/-- Right factor vertex embedding `w₂.BFZVertex ↪ (w₁ ++ w₂).BFZVertex`, shifting occurrence
indices of colour `i` by `w₁.bfzColorCount i`. -/
@[expose] def bfzConcatRightEmb (w₁ w₂ : List (I ⊕ I)) :
    w₂.BFZVertex ↪ (w₁ ++ w₂).BFZVertex where
  toFun v := ⟨v.fst, ⟨w₁.bfzColorCount v.fst + v.snd, by
    simp only [bfzColorCount_append]; omega⟩⟩
  inj' u v h := by
    dsimp only at h
    have hfst : u.fst = v.fst := congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ x.fst) h
    have hsnd : w₁.bfzColorCount u.fst + u.snd = w₁.bfzColorCount v.fst + v.snd :=
      congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ (x.snd : ℕ)) h
    have hsnd' : (u.snd : ℕ) = v.snd := by
      rw [congrArg w₁.bfzColorCount hfst] at hsnd
      omega
    exact bfzVertex_ext hfst hsnd'

@[simp]
theorem bfzConcatRightEmb_apply (w₁ w₂ : List (I ⊕ I)) (v : w₂.BFZVertex) :
    (bfzConcatRightEmb w₁ w₂ v).fst = v.fst ∧
      ((bfzConcatRightEmb w₁ w₂ v).snd : ℕ) = w₁.bfzColorCount v.fst + v.snd :=
  ⟨rfl, rfl⟩

private theorem bfzFactorEmb_castAdd (w₁ w₂ : List (I ⊕ I)) (m : Fin w₁.length) :
    ((w₁ ++ w₂).bfzFactorEmb ((m.castAdd w₂.length).cast List.length_append.symm) :
        (I ⊕ Unit) → (w₁ ++ w₂).BFZVertex) =
      bfzConcatLeftEmb w₁ w₂ ∘ w₁.bfzFactorEmb m := by
  funext x
  rcases x with j | ⟨⟨⟩⟩
  · apply bfzVertex_ext <;>
      simp [List.take_append_of_le_length (Nat.le_of_lt m.isLt)]
  · apply bfzVertex_ext
    · simp [Fin.getElem_fin, List.getElem_append_left m.isLt]
    · simp [Fin.getElem_fin, List.take_append_of_le_length (Nat.le_of_lt m.isLt),
        List.getElem_append_left m.isLt]

private theorem bfzFactorEmb_natAdd (w₁ w₂ : List (I ⊕ I)) (m : Fin w₂.length) :
    ((w₁ ++ w₂).bfzFactorEmb ((m.natAdd w₁.length).cast List.length_append.symm) :
        (I ⊕ Unit) → (w₁ ++ w₂).BFZVertex) =
      bfzConcatRightEmb w₁ w₂ ∘ w₂.bfzFactorEmb m := by
  funext x
  have htake : ((w₁ ++ w₂).take (w₁.length + m)) = w₁ ++ w₂.take m := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rcases x with j | ⟨⟨⟩⟩
  · apply bfzVertex_ext <;>
      simp [htake, bfzColorCount_append]
  · apply bfzVertex_ext
    · simp [Fin.getElem_fin, List.getElem_append_right (Nat.le_add_right w₁.length m)]
    · simp [Fin.getElem_fin, htake, bfzColorCount_append,
        List.getElem_append_right (Nat.le_add_right w₁.length m), add_assoc]

private theorem sum_bfzSegment (A : Matrix I I ℤ)
    (w₀ w : List (I ⊕ I)) (f : Fin w₀.length ↪ Fin w.length) (e : w₀.BFZVertex ↪ w.BFZVertex)
    (hle : ∀ m : Fin w₀.length, w[f m] = w₀[m] ∧
      (w.bfzFactorEmb (f m) : (I ⊕ Unit) → w.BFZVertex) = e ∘ w₀.bfzFactorEmb m) :
    (∑ m : Fin w₀.length, (bfzElementaryMatrix A w[f m]).extendByZero
        (w.bfzFactorEmb (f m)) (w.bfzFactorEmb (f m))) =
      (∑ m : Fin w₀.length, (bfzElementaryMatrix A w₀[m]).extendByZero
        (w₀.bfzFactorEmb m) (w₀.bfzFactorEmb m)).extendByZero e e := by
  rw [Matrix.extendByZero_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  obtain ⟨hwm, hcomp⟩ := hle m
  have hcomp' : w.bfzFactorEmb (f m) = (w₀.bfzFactorEmb m).trans e := DFunLike.ext' hcomp
  rw [hwm, hcomp', Matrix.extendByZero_extendByZero]

private theorem fullMatrix_bfzFrozenQuiver_append (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    ((w₁ ++ w₂).bfzFrozenQuiver A s hs hA).fullMatrix =
      ((w₁.bfzFrozenQuiver A s hs hA).fullMatrix).extendByZero
          (bfzConcatLeftEmb w₁ w₂) (bfzConcatLeftEmb w₁ w₂) +
        ((w₂.bfzFrozenQuiver A s hs hA).fullMatrix).extendByZero
          (bfzConcatRightEmb w₁ w₂) (bfzConcatRightEmb w₁ w₂) := by
  rw [fullMatrix_bfzFrozenQuiver, fullMatrix_bfzFrozenQuiver w₁, fullMatrix_bfzFrozenQuiver w₂]
  have hsum : (∑ m : Fin (w₁ ++ w₂).length,
        (bfzElementaryMatrix A (w₁ ++ w₂)[m]).extendByZero
          ((w₁ ++ w₂).bfzFactorEmb m) ((w₁ ++ w₂).bfzFactorEmb m)) =
      ∑ m : Fin (w₁.length + w₂.length),
        (bfzElementaryMatrix A (w₁ ++ w₂)[m.cast List.length_append.symm]).extendByZero
          ((w₁ ++ w₂).bfzFactorEmb (m.cast List.length_append.symm))
          ((w₁ ++ w₂).bfzFactorEmb (m.cast List.length_append.symm)) :=
    (Fintype.sum_equiv (finCongr List.length_append) _ _ (fun _ ↦ by rfl))
  rw [hsum, Fin.sum_univ_add]
  congr 1
  · exact sum_bfzSegment A w₁ (w₁ ++ w₂)
      ⟨fun m ↦ (m.castAdd w₂.length).cast List.length_append.symm, fun x y h ↦
        Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)⟩
      (bfzConcatLeftEmb w₁ w₂) (fun m ↦ ⟨by
        change (w₁ ++ w₂)[(m : ℕ)] = w₁[m]
        exact List.getElem_append_left m.isLt,
        bfzFactorEmb_castAdd w₁ w₂ m⟩)
  · exact sum_bfzSegment A w₂ (w₁ ++ w₂)
      ⟨fun m ↦ (m.natAdd w₁.length).cast List.length_append.symm, fun x y h ↦
        Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h)⟩
      (bfzConcatRightEmb w₁ w₂) (fun m ↦ ⟨by
        change (w₁ ++ w₂)[w₁.length + (m : ℕ)] = w₂[m]
        rw [List.getElem_append_right (Nat.le_add_right w₁.length m)]
        simp [Fin.getElem_fin],
        bfzFactorEmb_natAdd w₁ w₂ m⟩)

end SegmentHelpers

section BinaryConcat

variable {I : Type*} [DecidableEq I]

/-- Select the `b`-th factor in the binary concatenation `w₁ ++ w₂`. -/
abbrev bfzConcatPiece (w₁ w₂ : List (I ⊕ I)) : Bool → List (I ⊕ I)
  | false => w₁
  | true => w₂

/-- The vertex embedding for factor `b : Bool` of the concatenated word `w₁ ++ w₂`. -/
@[expose] def bfzConcatEmb (w₁ w₂ : List (I ⊕ I)) :
    (b : Bool) → (bfzConcatPiece w₁ w₂ b).BFZVertex ↪ (w₁ ++ w₂).BFZVertex
  | false => bfzConcatLeftEmb w₁ w₂
  | true => bfzConcatRightEmb w₁ w₂

theorem bfzConcat_disjoint (w₁ w₂ : List (I ⊕ I)) :
    ∀ a b : Bool, a ≠ b → ∀ (k : (bfzConcatPiece w₁ w₂ a).BFZMutable)
        (i : (bfzConcatPiece w₁ w₂ b).BFZVertex),
      bfzConcatEmb w₁ w₂ a ((bfzConcatPiece w₁ w₂ a).bfzMutableEmb k) ≠
        bfzConcatEmb w₁ w₂ b i := by
  intro a b hab k i h
  have hfst := congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ x.fst) h
  have hsnd := congrArg (fun x : (w₁ ++ w₂).BFZVertex ↦ (x.snd : ℕ)) h
  rcases a with ⟨⟩ <;> rcases b with ⟨⟩
  · exact hab rfl
  · change k.val.fst = i.fst at hfst
    change (k.val.snd : ℕ) = w₁.bfzColorCount i.fst + i.snd at hsnd
    have hk : (k.val.snd : ℕ) < w₁.bfzColorCount k.val.fst := k.property.2
    have hcnt := congrArg w₁.bfzColorCount hfst
    omega
  · change k.val.fst = i.fst at hfst
    change w₁.bfzColorCount k.val.fst + k.val.snd = (i.snd : ℕ) at hsnd
    have hk : 0 < (k.val.snd : ℕ) := k.property.1
    have hi : (i.snd : ℕ) < w₁.bfzColorCount i.fst + 1 := i.snd.isLt
    have hcnt := congrArg w₁.bfzColorCount hfst
    omega
  · exact hab rfl

/-- Amalgamation of `Q(w₁)` and `Q(w₂)` along their shared boundary vertices. -/
noncomputable def bfzConcatAmalgamate (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
      (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)) :=
  WeightedIceQuiver.amalgamate
    (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
    (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
    (fun b ↦ match b with
      | false => w₁.bfzQuiver A s hs hA
      | true => w₂.bfzQuiver A s hs hA)
    (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
    (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])

theorem fullMatrix_bfzConcatAmalgamate (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzConcatAmalgamate w₁ w₂ A s hs hA).fullMatrix =
      ((w₁ ++ w₂).bfzFrozenQuiver A s hs hA).fullMatrix := by
  rw [bfzConcatAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate, Fintype.sum_bool,
    fullMatrix_bfzFrozenQuiver_append]
  dsimp only [bfzConcatEmb]
  rw [fullMatrix_bfzQuiver w₁, fullMatrix_bfzQuiver w₂, add_comm]

theorem isIntegralAt_bfzConcatAmalgamate (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (v : (w₁ ++ w₂).BFZMutable) :
    (bfzConcatAmalgamate w₁ w₂ A s hs hA).IsIntegralAt v.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff]
  simp_rw [fullMatrix_bfzConcatAmalgamate]
  exact (WeightedIceQuiver.isIntegralAt_iff _).mp
    ((w₁ ++ w₂).isIntegralAt_bfzFrozenQuiver A s hs hA v)

/-- Embedding of the mutable vertices of `Q(w₁)` and `Q(w₂)` into `(w₁ ++ w₂).BFZMutable`. -/
@[expose] def bfzConcatMutableEmb (w₁ w₂ : List (I ⊕ I)) :
    (Σ b : Bool, (bfzConcatPiece w₁ w₂ b).BFZMutable) ↪ (w₁ ++ w₂).BFZMutable where
  toFun p := ⟨bfzConcatEmb w₁ w₂ p.fst p.snd.val, by
    rcases p with ⟨false | true, k⟩
    · simp only [IsBFZMutable, bfzConcatEmb, bfzConcatLeftEmb_apply, bfzColorCount_append]
      exact ⟨k.property.1, Nat.lt_of_lt_of_le k.property.2 (Nat.le_add_right _ _)⟩
    · simp only [IsBFZMutable, bfzConcatEmb, bfzConcatRightEmb_apply, bfzColorCount_append]
      exact ⟨Nat.add_pos_right _ k.property.1, Nat.add_lt_add_left k.property.2 _⟩⟩
  inj' p₁ p₂ h := by
    dsimp only at h
    have hval := congrArg Subtype.val h
    rcases p₁ with ⟨b₁, k₁⟩
    rcases p₂ with ⟨b₂, k₂⟩
    by_cases hb : b₁ = b₂
    · subst hb
      exact congrArg (Sigma.mk b₁) (Subtype.ext ((bfzConcatEmb w₁ w₂ b₁).injective hval))
    · exfalso
      exact bfzConcat_disjoint w₁ w₂ b₁ b₂ hb k₁ k₂.val hval

theorem bfzConcatMutableEmb_row (w₁ w₂ : List (I ⊕ I))
    (p : Σ b : Bool, (bfzConcatPiece w₁ w₂ b).BFZMutable) :
    (w₁ ++ w₂).bfzMutableEmb (bfzConcatMutableEmb w₁ w₂ p) =
      WeightedIceQuiver.amalgamateRow (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
        (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂) p := by
  rcases p with ⟨b, k⟩
  rw [WeightedIceQuiver.amalgamateRow_apply]
  rcases b <;> rfl

/-- Defrosting the interior boundary vertices of the amalgamation of `Q(w₁)` and `Q(w₂)` yields
`(w₁ ++ w₂).bfzQuiver`. -/
theorem bfzQuiver_append (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzConcatAmalgamate w₁ w₂ A s hs hA).defrost
        (bfzConcatMutableEmb w₁ w₂) (w₁ ++ w₂).bfzMutableEmb
        (bfzConcatMutableEmb_row w₁ w₂)
        (fun k _ ↦ (w₁ ++ w₂).bfzMutableEmb_apply k ▸
          isIntegralAt_bfzConcatAmalgamate w₁ w₂ A s hs hA k) =
      (w₁ ++ w₂).bfzQuiver A s hs hA := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · ext v
    simp [bfzConcatAmalgamate]
  · rw [WeightedIceQuiver.fullMatrix_defrost, fullMatrix_bfzConcatAmalgamate,
      fullMatrix_bfzQuiver]

/-- Mutating `(w₁ ++ w₂).bfzQuiver` at a mutable vertex of `w₁` agrees with mutating `Q(w₁)`
before amalgamating with `Q(w₂)` and defrosting the interior boundary vertices. -/
theorem mutation_bfzQuiver_append_left (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (k : w₁.BFZMutable) :
    ((w₁ ++ w₂).bfzQuiver A s hs hA).mutation (bfzConcatMutableEmb w₁ w₂ ⟨false, k⟩) =
      (WeightedIceQuiver.amalgamate
          (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
          (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
          (Function.update (fun b : Bool ↦ match b with
            | false => w₁.bfzQuiver A s hs hA
            | true => w₂.bfzQuiver A s hs hA) false ((w₁.bfzQuiver A s hs hA).mutation k))
          (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
          (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])).defrost
        (bfzConcatMutableEmb w₁ w₂) (w₁ ++ w₂).bfzMutableEmb
        (bfzConcatMutableEmb_row w₁ w₂)
        (fun l _ ↦ by
          have hl := (bfzConcatAmalgamate w₁ w₂ A s hs hA).isIntegralAt_mutation_iff
            ⟨false, k⟩ (i := (w₁ ++ w₂).bfzMutableEmb l)
          have h0 := (w₁ ++ w₂).bfzMutableEmb_apply l ▸
            isIntegralAt_bfzConcatAmalgamate w₁ w₂ A s hs hA l
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
            (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
            (fun b : Bool ↦ match b with
              | false => w₁.bfzQuiver A s hs hA
              | true => w₂.bfzQuiver A s hs hA)
            (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
            (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])
            false k
          rw [bfzConcatAmalgamate, hmut] at hl
          exact hl.2 h0) := by
  rw [← bfzQuiver_append w₁ w₂ A s hs hA, ← WeightedIceQuiver.defrost_mutation]
  congr 1
  exact WeightedIceQuiver.mutation_amalgamate
    (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
    (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
    (fun b : Bool ↦ match b with
      | false => w₁.bfzQuiver A s hs hA
      | true => w₂.bfzQuiver A s hs hA)
    (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
    (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])
    false k

/-- Mutating `(w₁ ++ w₂).bfzQuiver` at a mutable vertex of `w₂` agrees with mutating `Q(w₂)`
before amalgamating with `Q(w₁)` and defrosting the interior boundary vertices. -/
theorem mutation_bfzQuiver_append_right (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (k : w₂.BFZMutable) :
    ((w₁ ++ w₂).bfzQuiver A s hs hA).mutation (bfzConcatMutableEmb w₁ w₂ ⟨true, k⟩) =
      (WeightedIceQuiver.amalgamate
          (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
          (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
          (Function.update (fun b : Bool ↦ match b with
            | false => w₁.bfzQuiver A s hs hA
            | true => w₂.bfzQuiver A s hs hA) true ((w₂.bfzQuiver A s hs hA).mutation k))
          (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
          (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])).defrost
        (bfzConcatMutableEmb w₁ w₂) (w₁ ++ w₂).bfzMutableEmb
        (bfzConcatMutableEmb_row w₁ w₂)
        (fun l _ ↦ by
          have hl := (bfzConcatAmalgamate w₁ w₂ A s hs hA).isIntegralAt_mutation_iff
            ⟨true, k⟩ (i := (w₁ ++ w₂).bfzMutableEmb l)
          have h0 := (w₁ ++ w₂).bfzMutableEmb_apply l ▸
            isIntegralAt_bfzConcatAmalgamate w₁ w₂ A s hs hA l
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
            (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
            (fun b : Bool ↦ match b with
              | false => w₁.bfzQuiver A s hs hA
              | true => w₂.bfzQuiver A s hs hA)
            (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
            (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])
            true k
          rw [bfzConcatAmalgamate, hmut] at hl
          exact hl.2 h0) := by
  rw [← bfzQuiver_append w₁ w₂ A s hs hA, ← WeightedIceQuiver.defrost_mutation]
  congr 1
  exact WeightedIceQuiver.mutation_amalgamate
    (fun b : Bool ↦ (bfzConcatPiece w₁ w₂ b).bfzMutableEmb)
    (bfzConcatEmb w₁ w₂) (bfzConcat_disjoint w₁ w₂)
    (fun b : Bool ↦ match b with
      | false => w₁.bfzQuiver A s hs hA
      | true => w₂.bfzQuiver A s hs hA)
    (fun v ↦ s v.fst) (fun v ↦ hs v.fst)
    (fun b v ↦ by rcases b <;> simp [bfzConcatEmb])
    true k

end BinaryConcat

section ThreeWordSubword

variable {I : Type*} [DecidableEq I]

/-- Select the `j`-th subword in the three-part split `u ++ v ++ w`. -/
abbrev bfzSubwordPiece (u v w : List (I ⊕ I)) : Fin 3 → List (I ⊕ I)
  | 0 => u
  | 1 => v
  | 2 => w

/-- Vertex embedding of the `j`-th piece of `u ++ v ++ w` into `(u ++ v ++ w).BFZVertex`. -/
@[expose] def bfzSubwordEmb (u v w : List (I ⊕ I)) :
    (j : Fin 3) → (bfzSubwordPiece u v w j).BFZVertex ↪ (u ++ v ++ w).BFZVertex
  | 0 => (bfzConcatLeftEmb u v).trans (bfzConcatLeftEmb (u ++ v) w)
  | 1 => (bfzConcatRightEmb u v).trans (bfzConcatLeftEmb (u ++ v) w)
  | 2 => bfzConcatRightEmb (u ++ v) w

/-- Starting occurrence offset of piece `j : Fin 3` inside `u ++ v ++ w` for colour `i`. -/
@[expose] def bfzSubwordOffset (u v _w : List (I ⊕ I)) (i : I) : Fin 3 → ℕ
  | 0 => 0
  | 1 => u.bfzColorCount i
  | 2 => u.bfzColorCount i + v.bfzColorCount i

@[simp]
theorem bfzSubwordEmb_fst (u v w : List (I ⊕ I)) (j : Fin 3)
    (x : (bfzSubwordPiece u v w j).BFZVertex) :
    (bfzSubwordEmb u v w j x).fst = x.fst := by
  fin_cases j <;> rfl

@[simp]
theorem bfzSubwordEmb_snd (u v w : List (I ⊕ I)) (j : Fin 3)
    (x : (bfzSubwordPiece u v w j).BFZVertex) :
    ((bfzSubwordEmb u v w j x).snd : ℕ) = bfzSubwordOffset u v w x.fst j + x.snd := by
  fin_cases j <;> simp [bfzSubwordEmb, bfzSubwordOffset]

private theorem bfzSubwordOffset_add_le_of_lt (u v w : List (I ⊕ I)) (i : I)
    {a b : Fin 3} (hab : a < b) :
    bfzSubwordOffset u v w i a + (bfzSubwordPiece u v w a).bfzColorCount i ≤
      bfzSubwordOffset u v w i b := by
  fin_cases a <;> fin_cases b <;> simp_all [bfzSubwordOffset]

private theorem bfzSubwordOffset_add_le_total (u v w : List (I ⊕ I)) (i : I) :
    ∀ j : Fin 3, bfzSubwordOffset u v w i j + (bfzSubwordPiece u v w j).bfzColorCount i ≤
      (u ++ v ++ w).bfzColorCount i
  | 0 => by simp [bfzSubwordOffset, bfzColorCount_append]
  | 1 => by simp [bfzSubwordOffset, bfzColorCount_append]
  | 2 => by simp [bfzSubwordOffset, bfzColorCount_append, bfzSubwordPiece]; omega

private theorem bfzSubword_disjoint_of_lt (u v w : List (I ⊕ I)) {a b : Fin 3} (hab : a < b)
    (k : (bfzSubwordPiece u v w a).BFZMutable) (i : (bfzSubwordPiece u v w b).BFZVertex) :
    bfzSubwordEmb u v w a ((bfzSubwordPiece u v w a).bfzMutableEmb k) ≠
      bfzSubwordEmb u v w b i := by
  intro h
  have hfst : k.val.fst = i.fst := by
    simpa [bfzSubwordEmb_fst, bfzMutableEmb] using
      congrArg (fun x : (u ++ v ++ w).BFZVertex ↦ x.fst) h
  have hsnd : bfzSubwordOffset u v w k.val.fst a + k.val.snd =
      bfzSubwordOffset u v w i.fst b + i.snd := by
    simpa [bfzSubwordEmb_snd, bfzMutableEmb] using
      congrArg (fun x : (u ++ v ++ w).BFZVertex ↦ (x.snd : ℕ)) h
  have hle := bfzSubwordOffset_add_le_of_lt u v w k.val.fst hab
  have hk := k.property.2
  have h1 := congrArg (fun c ↦ bfzSubwordOffset u v w c a) hfst
  have h2 := congrArg (fun c ↦ bfzSubwordOffset u v w c b) hfst
  have h3 := congrArg (bfzSubwordPiece u v w a).bfzColorCount hfst
  omega

theorem bfzSubword_disjoint (u v w : List (I ⊕ I)) :
    ∀ a b : Fin 3, a ≠ b → ∀ (k : (bfzSubwordPiece u v w a).BFZMutable)
        (i : (bfzSubwordPiece u v w b).BFZVertex),
      bfzSubwordEmb u v w a ((bfzSubwordPiece u v w a).bfzMutableEmb k) ≠
        bfzSubwordEmb u v w b i := by
  intro a b hab k i h
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact bfzSubword_disjoint_of_lt u v w hlt k i h
  · have hfst : k.val.fst = i.fst := by
      simpa [bfzSubwordEmb_fst, bfzMutableEmb] using
        congrArg (fun x : (u ++ v ++ w).BFZVertex ↦ x.fst) h
    have hsnd : bfzSubwordOffset u v w k.val.fst a + k.val.snd =
        bfzSubwordOffset u v w i.fst b + i.snd := by
      simpa [bfzSubwordEmb_snd, bfzMutableEmb] using
        congrArg (fun x : (u ++ v ++ w).BFZVertex ↦ (x.snd : ℕ)) h
    have hle := bfzSubwordOffset_add_le_of_lt u v w i.fst hgt
    have hk : 0 < (k.val.snd : ℕ) := k.property.1
    have h1 := congrArg (fun c ↦ bfzSubwordOffset u v w c a) hfst
    have h2 := congrArg (fun c ↦ bfzSubwordOffset u v w c b) hfst
    omega

/-- Amalgamation of `Q(u)`, `Q(v)`, and `Q(w)` along shared boundary vertices in `u ++ v ++ w`. -/
noncomputable def bfzSubwordAmalgamate (u v w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
      (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w)) :=
  WeightedIceQuiver.amalgamate
    (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
    (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w)
    (fun j ↦ match j with
      | 0 => u.bfzQuiver A s hs hA
      | 1 => v.bfzQuiver A s hs hA
      | 2 => w.bfzQuiver A s hs hA)
    (fun x ↦ s x.fst) (fun x ↦ hs x.fst)
    (fun j x ↦ by fin_cases j <;> simp)

theorem fullMatrix_bfzSubwordAmalgamate (u v w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzSubwordAmalgamate u v w A s hs hA).fullMatrix =
      ((u ++ v ++ w).bfzFrozenQuiver A s hs hA).fullMatrix := by
  rw [bfzSubwordAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate, Fin.sum_univ_three]
  rw [fullMatrix_bfzFrozenQuiver_append (u ++ v) w, fullMatrix_bfzFrozenQuiver_append u v]
  simp only [bfzSubwordEmb, Matrix.extendByZero_add, Matrix.extendByZero_extendByZero,
    fullMatrix_bfzQuiver, add_assoc]

theorem isIntegralAt_bfzSubwordAmalgamate (u v w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (k : (u ++ v ++ w).BFZMutable) :
    (bfzSubwordAmalgamate u v w A s hs hA).IsIntegralAt k.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff]
  simp_rw [fullMatrix_bfzSubwordAmalgamate]
  exact (WeightedIceQuiver.isIntegralAt_iff _).mp
    ((u ++ v ++ w).isIntegralAt_bfzFrozenQuiver A s hs hA k)

/-- Embedding of the mutable vertices of `Q(u)`, `Q(v)`, and `Q(w)` into `u ++ v ++ w`. -/
@[expose] def bfzSubwordMutableEmb (u v w : List (I ⊕ I)) :
    (Σ j : Fin 3, (bfzSubwordPiece u v w j).BFZMutable) ↪ (u ++ v ++ w).BFZMutable where
  toFun p := ⟨bfzSubwordEmb u v w p.fst p.snd.val, by
    simp only [IsBFZMutable, bfzSubwordEmb_fst, bfzSubwordEmb_snd]
    have hk1 : 0 < (p.snd.val.snd : ℕ) := p.snd.property.1
    have hk2 : (p.snd.val.snd : ℕ) < (bfzSubwordPiece u v w p.fst).bfzColorCount p.snd.val.fst :=
      p.snd.property.2
    have hle := bfzSubwordOffset_add_le_total u v w p.snd.val.fst p.fst
    omega⟩
  inj' p₁ p₂ h := by
    dsimp only at h
    have hval := congrArg Subtype.val h
    rcases p₁ with ⟨j₁, k₁⟩
    rcases p₂ with ⟨j₂, k₂⟩
    by_cases hj : j₁ = j₂
    · subst hj
      have hk := (bfzSubwordEmb u v w j₁).injective hval
      exact congrArg (Sigma.mk j₁) (Subtype.ext hk)
    · exfalso
      exact bfzSubword_disjoint u v w j₁ j₂ hj k₁ k₂.val hval

@[simp]
theorem bfzSubwordMutableEmb_val (u v w : List (I ⊕ I)) (j : Fin 3)
    (k : (bfzSubwordPiece u v w j).BFZMutable) :
    (bfzSubwordMutableEmb u v w ⟨j, k⟩).val = bfzSubwordEmb u v w j k.val :=
  rfl

theorem bfzSubwordMutableEmb_row (u v w : List (I ⊕ I))
    (p : Σ j : Fin 3, (bfzSubwordPiece u v w j).BFZMutable) :
    (u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w p) =
      WeightedIceQuiver.amalgamateRow (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
        (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w) p := by
  rcases p with ⟨j, k⟩
  rw [WeightedIceQuiver.amalgamateRow_apply]
  fin_cases j <;> rfl

/-- Defrosting the interior boundary vertices of the three-word amalgamation yields
`(u ++ v ++ w).bfzQuiver`. -/
theorem bfzQuiver_append_append (u v w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (bfzSubwordAmalgamate u v w A s hs hA).defrost
        (bfzSubwordMutableEmb u v w) (u ++ v ++ w).bfzMutableEmb
        (bfzSubwordMutableEmb_row u v w)
        (fun k _ ↦ (u ++ v ++ w).bfzMutableEmb_apply k ▸
          isIntegralAt_bfzSubwordAmalgamate u v w A s hs hA k) =
      (u ++ v ++ w).bfzQuiver A s hs hA := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · ext x
    simp [bfzSubwordAmalgamate]
  · rw [WeightedIceQuiver.fullMatrix_defrost, fullMatrix_bfzSubwordAmalgamate,
      fullMatrix_bfzQuiver]

/-- Mutating `Q(u ++ v ++ w)` at a mutable vertex `k` of the middle subword `v` acts only on the
`Q(v)` factor in the three-word amalgamation and keeps `Q(u)` and `Q(w)` unchanged. -/
theorem mutation_bfzQuiver_subword (u v w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (k : v.BFZMutable) :
    ((u ++ v ++ w).bfzQuiver A s hs hA).mutation (bfzSubwordMutableEmb u v w ⟨1, k⟩) =
      (WeightedIceQuiver.amalgamate
          (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
          (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w)
          (Function.update (fun j : Fin 3 ↦ match j with
            | 0 => u.bfzQuiver A s hs hA
            | 1 => v.bfzQuiver A s hs hA
            | 2 => w.bfzQuiver A s hs hA) (1 : Fin 3) ((v.bfzQuiver A s hs hA).mutation k))
          (fun x ↦ s x.fst) (fun x ↦ hs x.fst)
          (fun j x ↦ by fin_cases j <;> simp)).defrost
        (bfzSubwordMutableEmb u v w) (u ++ v ++ w).bfzMutableEmb
        (bfzSubwordMutableEmb_row u v w)
        (fun l _ ↦ by
          have hl := (bfzSubwordAmalgamate u v w A s hs hA).isIntegralAt_mutation_iff
            ⟨1, k⟩ (i := (u ++ v ++ w).bfzMutableEmb l)
          have h0 := (u ++ v ++ w).bfzMutableEmb_apply l ▸
            isIntegralAt_bfzSubwordAmalgamate u v w A s hs hA l
          have hmut := WeightedIceQuiver.mutation_amalgamate
            (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
            (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w)
            (fun j : Fin 3 ↦ match j with
              | 0 => u.bfzQuiver A s hs hA
              | 1 => v.bfzQuiver A s hs hA
              | 2 => w.bfzQuiver A s hs hA)
            (fun x ↦ s x.fst) (fun x ↦ hs x.fst)
            (fun j x ↦ by fin_cases j <;> simp)
            (1 : Fin 3) k
          rw [bfzSubwordAmalgamate, hmut] at hl
          exact hl.2 h0) := by
  rw [← bfzQuiver_append_append u v w A s hs hA, ← WeightedIceQuiver.defrost_mutation]
  congr 1
  exact WeightedIceQuiver.mutation_amalgamate
    (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb)
    (bfzSubwordEmb u v w) (bfzSubword_disjoint u v w)
    (fun j : Fin 3 ↦ match j with
      | 0 => u.bfzQuiver A s hs hA
      | 1 => v.bfzQuiver A s hs hA
      | 2 => w.bfzQuiver A s hs hA)
    (fun x ↦ s x.fst) (fun x ↦ hs x.fst)
    (fun j x ↦ by fin_cases j <;> simp)
    (1 : Fin 3) k

/-- Mutating `Q(u ++ v ++ w)` at a mutable vertex of `v` leaves every full-matrix row outside the
image of `Q(v)` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_subword_of_notMem_row (u v w : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (k : v.BFZMutable)
    {x : (u ++ v ++ w).BFZVertex} (hx : x ∉ Set.range (bfzSubwordEmb u v w 1))
    (y : (u ++ v ++ w).BFZVertex) :
    (((u ++ v ++ w).bfzQuiver A s hs hA).mutation
        (bfzSubwordMutableEmb u v w ⟨1, k⟩)).fullMatrix x y =
      ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix x y := by
  have hQ : ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix =
      (bfzSubwordAmalgamate u v w A s hs hA).fullMatrix := by
    rw [fullMatrix_bfzQuiver, fullMatrix_bfzSubwordAmalgamate]
  have hx_ne : x ≠ (u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩) := fun h ↦
    hx ⟨k.val, by simpa using h.symm⟩
  have hxm : ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix x
      ((u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩)) = 0 := by
    rw [hQ, bfzSubwordMutableEmb_row, WeightedIceQuiver.amalgamateRow_apply,
      bfzSubwordAmalgamate]
    exact WeightedIceQuiver.fullMatrix_amalgamate_apply_col_of_notMem_range
      (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb) _ _ _ _ _ _ 1 hx k
  rw [WeightedIceQuiver.fullMatrix_mutation_apply]
  by_cases hy : y = (u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩)
  · rw [ite_eq_left (Or.inr hy), hy, hxm, neg_zero]
  · rw [ite_eq_right (not_or.mpr ⟨hx_ne, hy⟩), hxm]
    simp

/-- Mutating `Q(u ++ v ++ w)` at a mutable vertex of `v` leaves every full-matrix column outside
the image of `Q(v)` unchanged. -/
theorem fullMatrix_mutation_bfzQuiver_subword_of_notMem_col (u v w : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (k : v.BFZMutable)
    (x : (u ++ v ++ w).BFZVertex) {y : (u ++ v ++ w).BFZVertex}
    (hy : y ∉ Set.range (bfzSubwordEmb u v w 1)) :
    (((u ++ v ++ w).bfzQuiver A s hs hA).mutation
        (bfzSubwordMutableEmb u v w ⟨1, k⟩)).fullMatrix x y =
      ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix x y := by
  have hQ : ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix =
      (bfzSubwordAmalgamate u v w A s hs hA).fullMatrix := by
    rw [fullMatrix_bfzQuiver, fullMatrix_bfzSubwordAmalgamate]
  have hy_ne : y ≠ (u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩) := fun h ↦
    hy ⟨k.val, by simpa using h.symm⟩
  have hmy : ((u ++ v ++ w).bfzQuiver A s hs hA).fullMatrix
      ((u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩)) y = 0 := by
    rw [hQ, bfzSubwordMutableEmb_row, WeightedIceQuiver.amalgamateRow_apply,
      bfzSubwordAmalgamate]
    exact WeightedIceQuiver.fullMatrix_amalgamate_apply_row_of_notMem_range
      (fun j : Fin 3 ↦ (bfzSubwordPiece u v w j).bfzMutableEmb) _ _ _ _ _ _ 1 k hy
  rw [WeightedIceQuiver.fullMatrix_mutation_apply]
  by_cases hx : x = (u ++ v ++ w).bfzMutableEmb (bfzSubwordMutableEmb u v w ⟨1, k⟩)
  · rw [ite_eq_left (Or.inl hx), hx, hmy, neg_zero]
  · rw [ite_eq_right (not_or.mpr ⟨hx, hy_ne⟩), hmy]
    simp

end ThreeWordSubword

end List
