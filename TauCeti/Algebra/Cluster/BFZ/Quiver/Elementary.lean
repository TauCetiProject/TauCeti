/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.IceQuiver.Amalgamation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Sort

/-!
# Elementary BFZ quivers and double-word vertex combinatorics

For an integer matrix `A` on an index type `I` with positive weights `s` satisfying
`s i * A j i = s j * A i j`, each signed letter `l : I ⊕ I` (`Sum.inl` positive, `Sum.inr`
negative) determines an all-frozen elementary weighted ice quiver `bfzElementaryQuiver` on
`I ⊕ Unit` (Goncharov–Shen §11.2.1, transposed to the column convention).

For any double word `w : List (I ⊕ I)`, this module also defines the vertex type `w.BFZVertex`,
the non-extremal mutable subtype `w.BFZMutable`, the factor embeddings `w.bfzFactorEmb`, the
all-frozen amalgamated quiver `w.bfzFrozenQuiver`, and the occurrence-position and active-interval
combinatorics (`w.bfzColorPos`, `w.bfzIntervalLo`, `w.bfzIntervalHi`) used to analyze its matrix
entries.
-/

public section

namespace TauCeti

section Elementary

variable {I : Type*} [DecidableEq I] (A : Matrix I I ℤ)

/-- The rational full matrix of the elementary all-frozen quiver `J_∘(i)` (for `Sum.inl i`) or
`J_∘(ī)` (for `Sum.inr i`), transposed to the column convention. -/
@[expose] noncomputable def bfzElementaryMatrix (l : I ⊕ I) : Matrix (I ⊕ Unit) (I ⊕ Unit) ℚ :=
  let i := Sum.elim id id l
  let e : ℚ := if l.isLeft then 1 else -1
  Matrix.of fun u v ↦ match u, v with
    | .inl a, .inr () => if a = i then e else (e / 2) * A i a
    | .inr (), .inl b => if b = i then -e else -(e / 2) * A b i
    | .inl a, .inl b =>
      if a = i ∧ b ≠ i then (e / 2) * A b i
      else if a ≠ i ∧ b = i then -(e / 2) * A i a
      else 0
    | .inr (), .inr () => 0

@[simp]
theorem bfzElementaryMatrix_inl_self_inr (l : I ⊕ I) :
    bfzElementaryMatrix A l (.inl (Sum.elim id id l)) (.inr ()) = if l.isLeft then 1 else -1 := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inr_inl_self (l : I ⊕ I) :
    bfzElementaryMatrix A l (.inr ()) (.inl (Sum.elim id id l)) =
      -(if l.isLeft then 1 else -1 : ℚ) := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inl_inr_of_ne (l : I ⊕ I) {a : I} (ha : a ≠ Sum.elim id id l) :
    bfzElementaryMatrix A l (.inl a) (.inr ()) =
      ((if l.isLeft then 1 else -1 : ℚ) / 2) * A (Sum.elim id id l) a := by
  simp [bfzElementaryMatrix, ha]

@[simp]
theorem bfzElementaryMatrix_inr_inl_of_ne (l : I ⊕ I) {b : I} (hb : b ≠ Sum.elim id id l) :
    bfzElementaryMatrix A l (.inr ()) (.inl b) =
      -((if l.isLeft then 1 else -1 : ℚ) / 2) * A b (Sum.elim id id l) := by
  simp [bfzElementaryMatrix, hb]

@[simp]
theorem bfzElementaryMatrix_inl_self_inl_of_ne (l : I ⊕ I) {b : I}
    (hb : b ≠ Sum.elim id id l) :
    bfzElementaryMatrix A l (.inl (Sum.elim id id l)) (.inl b) =
      ((if l.isLeft then 1 else -1 : ℚ) / 2) * A b (Sum.elim id id l) := by
  simp [bfzElementaryMatrix, hb]

@[simp]
theorem bfzElementaryMatrix_inl_inl_self_of_ne (l : I ⊕ I) {a : I}
    (ha : a ≠ Sum.elim id id l) :
    bfzElementaryMatrix A l (.inl a) (.inl (Sum.elim id id l)) =
      -((if l.isLeft then 1 else -1 : ℚ) / 2) * A (Sum.elim id id l) a := by
  simp [bfzElementaryMatrix, ha]

@[simp]
theorem bfzElementaryMatrix_inl_self_inl_self (l : I ⊕ I) :
    bfzElementaryMatrix A l (.inl (Sum.elim id id l)) (.inl (Sum.elim id id l)) = 0 := by
  simp [bfzElementaryMatrix]

@[simp]
theorem bfzElementaryMatrix_inl_inl_of_ne (l : I ⊕ I) {a b : I}
    (ha : a ≠ Sum.elim id id l) (hb : b ≠ Sum.elim id id l) :
    bfzElementaryMatrix A l (.inl a) (.inl b) = 0 := by
  simp [bfzElementaryMatrix, ha, hb]

@[simp]
theorem bfzElementaryMatrix_inr_inr (l : I ⊕ I) :
    bfzElementaryMatrix A l (.inr ()) (.inr ()) = 0 := by
  simp [bfzElementaryMatrix]

/-- Negating the sign of a letter negates the elementary matrix. -/
@[simp]
theorem bfzElementaryMatrix_swap (l : I ⊕ I) :
    bfzElementaryMatrix A l.swap = -bfzElementaryMatrix A l := by
  ext u v
  rcases l with i | i <;> rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;>
    simp only [bfzElementaryMatrix, Matrix.neg_apply, Matrix.of_apply, Sum.swap_inl, Sum.swap_inr,
      Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true, Sum.elim_inl,
      Sum.elim_inr] <;>
    (try split_ifs) <;> ring

/-- The vertex weights `s` (extended to `Unit` by `s (Sum.elim id id l)`) skew-symmetrize the
elementary matrix when `s i * A j i = s j * A i j`. -/
theorem isSkewSymmetrizer_bfzElementaryMatrix (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (bfzElementaryMatrix A l).IsSkewSymmetrizer
      fun u ↦ ((Sum.elim s (fun _ ↦ s (Sum.elim id id l)) u : ℤ) : ℚ) := by
  refine ⟨fun u ↦ by rcases u with a | ⟨⟩ <;> exact_mod_cast hs _, fun u v ↦ ?_⟩
  set i := Sum.elim id id l
  have hq (x : I) : (s i : ℚ) * A x i = (s x : ℚ) * A i x := by exact_mod_cast hA i x
  rcases u with a | ⟨⟩ <;> rcases v with b | ⟨⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · by_cases ha : a = i <;> by_cases hb : b = i
    · simp [bfzElementaryMatrix, i, ha, hb]
    · subst ha
      simp only [bfzElementaryMatrix, Matrix.of_apply, i, hb, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte, not_true_eq_false]
      calc (s i : ℚ) * (((if l.isLeft then 1 else -1 : ℚ) / 2) * A b i)
          = ((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s i : ℚ) * A b i) := by ring
        _ = ((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s b : ℚ) * A i b) := by rw [hq b]
        _ = -((s b : ℚ) * (-((if l.isLeft then 1 else -1 : ℚ) / 2) * A i b)) := by ring
    · subst hb
      simp only [bfzElementaryMatrix, Matrix.of_apply, i, ha, ne_eq, not_false_eq_true,
        and_self, ↓reduceIte]
      calc (s a : ℚ) * (-((if l.isLeft then 1 else -1 : ℚ) / 2) * A i a)
          = -((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s a : ℚ) * A i a) := by ring
        _ = -((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s i : ℚ) * A a i) := by rw [hq a]
        _ = -((s i : ℚ) * (((if l.isLeft then 1 else -1 : ℚ) / 2) * A a i)) := by ring
    · simp [bfzElementaryMatrix, i, ha, hb]
  · by_cases ha : a = i
    · subst ha; simp [bfzElementaryMatrix, i]
    · rw [bfzElementaryMatrix_inl_inr_of_ne A l ha, bfzElementaryMatrix_inr_inl_of_ne A l ha]
      calc (s a : ℚ) * (((if l.isLeft then 1 else -1 : ℚ) / 2) * A i a)
          = ((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s a : ℚ) * A i a) := by ring
        _ = ((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s i : ℚ) * A a i) := by rw [hq a]
        _ = -((s i : ℚ) * (-((if l.isLeft then 1 else -1 : ℚ) / 2) * A a i)) := by ring
  · by_cases hb : b = i
    · subst hb; simp [bfzElementaryMatrix, i]
    · rw [bfzElementaryMatrix_inr_inl_of_ne A l hb, bfzElementaryMatrix_inl_inr_of_ne A l hb]
      calc (s i : ℚ) * (-((if l.isLeft then 1 else -1 : ℚ) / 2) * A b i)
          = -((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s i : ℚ) * A b i) := by ring
        _ = -((if l.isLeft then 1 else -1 : ℚ) / 2) * ((s b : ℚ) * A i b) := by rw [hq b]
        _ = -((s b : ℚ) * (((if l.isLeft then 1 else -1 : ℚ) / 2) * A i b)) := by ring
  · simp [bfzElementaryMatrix]

/-- The all-frozen elementary weighted ice quiver associated to a signed letter `l : I ⊕ I`. -/
noncomputable def bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    WeightedIceQuiver (Function.Embedding.ofIsEmpty : Empty ↪ I ⊕ Unit) :=
  WeightedIceQuiver.ofFullMatrix
    (Sum.elim s fun _ ↦ s (Sum.elim id id l))
    (bfzElementaryMatrix A l)
    ⟨isSkewSymmetrizer_bfzElementaryMatrix A s hs hA l, fun k ↦ k.elim, fun _ k ↦ k.elim⟩

@[simp]
theorem weight_bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (bfzElementaryQuiver A s hs hA l).weight =
      Sum.elim s fun _ ↦ s (Sum.elim id id l) := by
  simp [bfzElementaryQuiver]

@[simp]
theorem fullMatrix_bfzElementaryQuiver (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (bfzElementaryQuiver A s hs hA l).fullMatrix = bfzElementaryMatrix A l := by
  simp [bfzElementaryQuiver]

end Elementary

end TauCeti

namespace List

open TauCeti

section WordVertices

variable {I : Type*} [DecidableEq I]

/-- The number of occurrences of colour `i` in the signed word `w`. -/
@[expose] def bfzColorCount (w : List (I ⊕ I)) (i : I) : ℕ :=
  (w.map (Sum.elim id id)).count i

@[simp]
theorem bfzColorCount_nil (i : I) : bfzColorCount ([] : List (I ⊕ I)) i = 0 := by
  simp [bfzColorCount]

@[simp]
theorem bfzColorCount_cons (l : I ⊕ I) (w : List (I ⊕ I)) (i : I) :
    bfzColorCount (l :: w) i = bfzColorCount w i + if Sum.elim id id l = i then 1 else 0 := by
  simp only [bfzColorCount, List.map_cons, List.count_cons, beq_iff_eq]

@[simp]
theorem bfzColorCount_append (w₁ w₂ : List (I ⊕ I)) (i : I) :
    bfzColorCount (w₁ ++ w₂) i = bfzColorCount w₁ i + bfzColorCount w₂ i := by
  simp [bfzColorCount, List.map_append, List.count_append]

theorem bfzColorCount_take_le (w : List (I ⊕ I)) (i : I) {m n : ℕ} (h : m ≤ n) :
    bfzColorCount (w.take m) i ≤ bfzColorCount (w.take n) i := by
  simp only [bfzColorCount, List.map_take]
  exact ((w.map (Sum.elim id id)).take_prefix_take_left h).sublist.count_le i

theorem bfzColorCount_take_succ (w : List (I ⊕ I)) (i : I) (m : Fin w.length) :
    bfzColorCount (w.take (m + 1)) i =
      bfzColorCount (w.take m) i + if Sum.elim id id w[m] = i then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem m.isLt, Option.toList_some,
    bfzColorCount_append, bfzColorCount_cons, bfzColorCount_nil, Nat.zero_add, Fin.getElem_fin]

theorem bfzColorCount_take_add_one_le (w : List (I ⊕ I)) (m : Fin w.length) :
    bfzColorCount (w.take m) (Sum.elim id id w[m]) + 1 ≤
      bfzColorCount w (Sum.elim id id w[m]) := by
  have h1 : bfzColorCount (w.take (m + 1)) (Sum.elim id id w[m]) ≤
      bfzColorCount w (Sum.elim id id w[m]) := by
    simpa using bfzColorCount_take_le w (Sum.elim id id w[m]) m.isLt
  rw [bfzColorCount_take_succ, ite_eq_left rfl] at h1
  exact h1

/-- The vertices of the amalgamated BFZ quiver of `w`: for each colour `i`, its occurrences
from `0` (initial boundary) to `bfzColorCount w i` (terminal boundary). -/
abbrev BFZVertex (w : List (I ⊕ I)) : Type _ :=
  Σ i : I, Fin (w.bfzColorCount i + 1)

/-- Extensionality for `w.BFZVertex` by colour and occurrence index. -/
theorem bfzVertex_ext {w : List (I ⊕ I)} {u v : w.BFZVertex}
    (h1 : u.fst = v.fst) (h2 : (u.snd : ℕ) = (v.snd : ℕ)) : u = v := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  dsimp at h1 h2
  subst h1
  exact congrArg (Sigma.mk i) (Fin.ext h2)

/-- Non-extremal vertices of `w.BFZVertex` are mutable in the BFZ quiver. -/
@[expose] def IsBFZMutable (w : List (I ⊕ I)) (v : w.BFZVertex) : Prop :=
  0 < (v.snd : ℕ) ∧ (v.snd : ℕ) < w.bfzColorCount v.fst

instance (w : List (I ⊕ I)) (v : w.BFZVertex) : Decidable (w.IsBFZMutable v) :=
  inferInstanceAs (Decidable (0 < (v.snd : ℕ) ∧ (v.snd : ℕ) < w.bfzColorCount v.fst))

theorem isBFZMutable_iff (w : List (I ⊕ I)) (v : w.BFZVertex) :
    w.IsBFZMutable v ↔ 0 < (v.snd : ℕ) ∧ (v.snd : ℕ) < w.bfzColorCount v.fst :=
  Iff.rfl

/-- The mutable vertices of `w.BFZVertex`. -/
abbrev BFZMutable (w : List (I ⊕ I)) : Type _ :=
  {v : w.BFZVertex // w.IsBFZMutable v}

/-- The canonical embedding of mutable vertices into all vertices of `w`. -/
@[expose] def bfzMutableEmb (w : List (I ⊕ I)) : w.BFZMutable ↪ w.BFZVertex :=
  Function.Embedding.subtype _

@[simp]
theorem bfzMutableEmb_apply (w : List (I ⊕ I)) (k : w.BFZMutable) :
    w.bfzMutableEmb k = k.val := by
  simp [bfzMutableEmb]

/-- Embedding of the `m`-th elementary quiver `I ⊕ Unit` into `w.BFZVertex`. -/
@[expose] def bfzFactorEmb (w : List (I ⊕ I)) (m : Fin w.length) : (I ⊕ Unit) ↪ w.BFZVertex where
  toFun
    | .inl j => ⟨j, ⟨(w.take m).bfzColorCount j,
        Nat.lt_succ_of_le (by simpa using bfzColorCount_take_le w j m.isLt.le)⟩⟩
    | .inr () => ⟨Sum.elim id id w[m], ⟨(w.take m).bfzColorCount (Sum.elim id id w[m]) + 1,
        Nat.lt_succ_of_le (bfzColorCount_take_add_one_le w m)⟩⟩
  inj' := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · cases h; rfl
    · have hc : a = Sum.elim id id w[m] := congrArg Sigma.fst h
      subst hc
      have hv : (w.take m).bfzColorCount (Sum.elim id id w[m]) =
          (w.take m).bfzColorCount (Sum.elim id id w[m]) + 1 := by
        simpa [Fin.ext_iff] using eq_of_heq (Sigma.ext_iff.mp h).2
      omega
    · have hc : Sum.elim id id w[m] = b := congrArg Sigma.fst h
      subst hc
      have hv : (w.take m).bfzColorCount (Sum.elim id id w[m]) + 1 =
          (w.take m).bfzColorCount (Sum.elim id id w[m]) := by
        simpa [Fin.ext_iff] using eq_of_heq (Sigma.ext_iff.mp h).2
      omega
    · rfl

@[simp]
theorem bfzFactorEmb_inl (w : List (I ⊕ I)) (m : Fin w.length) (j : I) :
    (w.bfzFactorEmb m (.inl j)).fst = j ∧
      ((w.bfzFactorEmb m (.inl j)).snd : ℕ) = (w.take m).bfzColorCount j :=
  ⟨rfl, rfl⟩

@[simp]
theorem bfzFactorEmb_inr (w : List (I ⊕ I)) (m : Fin w.length) :
    (w.bfzFactorEmb m (.inr ())).fst = Sum.elim id id w[m] ∧
      ((w.bfzFactorEmb m (.inr ())).snd : ℕ) =
        (w.take m).bfzColorCount (Sum.elim id id w[m]) + 1 :=
  ⟨rfl, rfl⟩

/-- The all-frozen amalgamated weighted ice quiver of a double word `w`. -/
noncomputable def bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (Function.Embedding.ofIsEmpty : Empty ↪ w.BFZVertex) :=
  WeightedIceQuiver.reindex
    (Equiv.refl w.BFZVertex) (Equiv.equivEmpty (Σ _ : Fin w.length, Empty))
    (fun k ↦ k.2.elim)
    (WeightedIceQuiver.amalgamate (fun _ ↦ Function.Embedding.ofIsEmpty) (w.bfzFactorEmb)
      (fun _ _ _ k ↦ k.elim) (fun m ↦ bfzElementaryQuiver A s hs hA w[m])
      (fun v ↦ s v.fst) (fun v ↦ hs v.fst) (fun m u ↦ by
        rcases u with j | ⟨⟩ <;> simp [bfzFactorEmb]))

@[simp]
theorem weight_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (v : w.BFZVertex) :
    (w.bfzFrozenQuiver A s hs hA).weight v = s v.fst := by
  simp [bfzFrozenQuiver]

theorem fullMatrix_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix =
      ∑ m : Fin w.length,
        (bfzElementaryMatrix A w[m]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) := by
  simp [bfzFrozenQuiver, WeightedIceQuiver.fullMatrix_amalgamate]

end WordVertices

section PositionsAndIntervals

variable {I : Type*} [DecidableEq I]

private def bfzColorPosFinset (w : List (I ⊕ I)) (i : I) : Finset (Fin w.length) :=
  Finset.univ.filter fun m : Fin w.length ↦ Sum.elim id id w[m] = i

private theorem card_bfzColorPosFinset (w : List (I ⊕ I)) (i : I) :
    (bfzColorPosFinset w i).card = w.bfzColorCount i := by
  have hw : w.bfzColorCount i =
      (Finset.univ.filter fun m : Fin w.length ↦ Sum.elim id id (w.get m) = i).card := by
    simpa only [bfzColorCount, List.map_ofFn, ← List.ofFn_getElem_eq_map,
      List.get_eq_getElem] using List.count_ofFn (fun m : Fin w.length ↦ Sum.elim id id (w.get m)) i
  rw [hw]
  rfl

/-- The `k`-th position in `w` whose underlying colour is `i`. -/
def bfzColorPos (w : List (I ⊕ I)) (i : I) (k : Fin (w.bfzColorCount i)) : Fin w.length :=
  (bfzColorPosFinset w i).orderEmbOfFin (card_bfzColorPosFinset w i) k

theorem bfzColorPos_strictMono (w : List (I ⊕ I)) (i : I) :
    StrictMono (bfzColorPos w i) :=
  ((bfzColorPosFinset w i).orderEmbOfFin (card_bfzColorPosFinset w i)).strictMono

@[simp]
theorem bfzColorPos_color (w : List (I ⊕ I)) (i : I) (k : Fin (w.bfzColorCount i)) :
    Sum.elim id id w[(w.bfzColorPos i k : ℕ)] = i :=
  (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (bfzColorPosFinset w i)
    (card_bfzColorPosFinset w i) k)).2

private theorem bfzColorCount_take_eq_card_filter (w : List (I ⊕ I)) (i : I) (n : ℕ)
    (hn : n ≤ w.length) :
    (w.take n).bfzColorCount i =
      ((bfzColorPosFinset w i).filter fun j : Fin w.length ↦ (j : ℕ) < n).card := by
  have hw : (w.take n).bfzColorCount i =
      (Finset.univ.filter fun m : Fin (w.take n).length ↦
        Sum.elim id id ((w.take n).get m) = i).card := by
    simpa only [bfzColorCount, List.map_ofFn, ← List.ofFn_getElem_eq_map,
      List.get_eq_getElem] using
      List.count_ofFn (fun m : Fin (w.take n).length ↦ Sum.elim id id ((w.take n).get m)) i
  rw [hw]
  refine Finset.card_bij
    (fun m _ ↦ ⟨m.val, Nat.lt_of_lt_of_le m.isLt (by simp [List.length_take])⟩)
    ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hmlt : m.val < n := lt_of_lt_of_le m.isLt (by simp [List.length_take, hn])
    simp only [bfzColorPosFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hmlt⟩
    simpa [List.get_eq_getElem, List.getElem_take] using hm
  · intro m₁ _ m₂ _ h
    exact Fin.ext (by simpa [Fin.ext_iff] using h)
  · intro j hj
    simp only [bfzColorPosFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.val, by simp [List.length_take, hj.2, hn]⟩, ?_, Fin.ext rfl⟩
    simpa [List.get_eq_getElem, List.getElem_take] using hj.1

@[simp]
theorem bfzColorCount_take_bfzColorPos (w : List (I ⊕ I)) (i : I)
    (k : Fin (w.bfzColorCount i)) :
    (w.take (w.bfzColorPos i k)).bfzColorCount i = k := by
  rw [bfzColorCount_take_eq_card_filter w i _ (w.bfzColorPos i k).isLt.le]
  have h := (Finset.orderEmbOfFin_eq_iff (bfzColorPosFinset w i) (card_bfzColorPosFinset w i)
    k (w.bfzColorPos i k)).mp rfl
  simpa [Fin.lt_def, -Fin.val_fin_lt] using h.2

theorem bfzColorPos_eq_iff (w : List (I ⊕ I)) (i : I) (k : Fin (w.bfzColorCount i))
    (m : Fin w.length) :
    w.bfzColorPos i k = m ↔ Sum.elim id id w[m] = i ∧ (w.take m).bfzColorCount i = k := by
  rw [bfzColorPos, Finset.orderEmbOfFin_eq_iff, bfzColorPosFinset, Finset.mem_filter,
    bfzColorCount_take_eq_card_filter w i m m.isLt.le]
  simp [bfzColorPosFinset, Fin.lt_def, -Fin.val_fin_lt]

theorem exists_bfzColorPos_eq (w : List (I ⊕ I)) (m : Fin w.length) :
    ∃ k : Fin (w.bfzColorCount (Sum.elim id id w[m])),
      w.bfzColorPos (Sum.elim id id w[m]) k = m := by
  have hk : (w.take m).bfzColorCount (Sum.elim id id w[m]) <
      w.bfzColorCount (Sum.elim id id w[m]) := by
    have := bfzColorCount_take_add_one_le w m
    omega
  exact ⟨⟨_, hk⟩, (bfzColorPos_eq_iff w _ ⟨_, hk⟩ m).mpr ⟨rfl, rfl⟩⟩

/-- The lower endpoint of the prefix interval where `x.fst` has occurrence count `x.snd`. -/
@[expose] def bfzIntervalLo (w : List (I ⊕ I)) (x : w.BFZVertex) : ℕ :=
  if h : 0 < (x.snd : ℕ) then
    (w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ : ℕ) + 1
  else 0

/-- The upper endpoint of the prefix interval where `x.fst` has occurrence count `x.snd`. -/
@[expose] def bfzIntervalHi (w : List (I ⊕ I)) (x : w.BFZVertex) : ℕ :=
  if h : (x.snd : ℕ) < w.bfzColorCount x.fst then
    (w.bfzColorPos x.fst ⟨x.snd, h⟩ : ℕ)
  else w.length

theorem bfzIntervalLo_le_bfzIntervalHi (w : List (I ⊕ I)) (x : w.BFZVertex) :
    w.bfzIntervalLo x ≤ w.bfzIntervalHi x := by
  unfold bfzIntervalLo bfzIntervalHi
  split_ifs with h1 h2
  · exact Nat.succ_le_of_lt (bfzColorPos_strictMono w x.fst
      (Fin.mk_lt_mk.mpr (by omega)))
  · exact Nat.succ_le_of_lt (w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩).isLt
  · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem bfzIntervalHi_le_length (w : List (I ⊕ I)) (x : w.BFZVertex) :
    w.bfzIntervalHi x ≤ w.length := by
  unfold bfzIntervalHi
  split_ifs with h
  · exact (w.bfzColorPos x.fst ⟨x.snd, h⟩).isLt.le
  · exact le_rfl

private theorem bfzColorCount_take_eq_imp (w : List (I ⊕ I)) (x : w.BFZVertex) (m : ℕ)
    (hm : m ≤ w.length) (hcard : (w.take m).bfzColorCount x.fst = x.snd) :
    w.bfzIntervalLo x ≤ m ∧ m ≤ w.bfzIntervalHi x := by
  rw [bfzColorCount_take_eq_card_filter w x.fst m hm] at hcard
  set S := bfzColorPosFinset w x.fst
  have hc : S.card = w.bfzColorCount x.fst := card_bfzColorPosFinset w x.fst
  refine ⟨?_, ?_⟩
  · unfold bfzIntervalLo
    split_ifs with h0
    · by_contra hlt
      have hle : m ≤ (w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ : ℕ) := by omega
      have hsub : (S.filter fun j : Fin w.length ↦ (j : ℕ) < m) ⊆
          S.filter fun j : Fin w.length ↦
            j < w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ := by
        intro j hj
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hle)⟩
      have hcard2 := Finset.card_le_card hsub
      have heq := ((Finset.orderEmbOfFin_eq_iff S hc ⟨(x.snd : ℕ) - 1, by omega⟩
        (w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩)).mp rfl).2
      dsimp at heq
      omega
    · exact Nat.zero_le _
  · unfold bfzIntervalHi
    split_ifs with hlt
    · by_contra hgt
      have hltm : (w.bfzColorPos x.fst ⟨x.snd, hlt⟩ : ℕ) < m := by omega
      have hmem : w.bfzColorPos x.fst ⟨x.snd, hlt⟩ ∈
          S.filter fun j : Fin w.length ↦ (j : ℕ) < m :=
        Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hc _, hltm⟩
      have hsub : S.filter (fun j : Fin w.length ↦ j < w.bfzColorPos x.fst ⟨x.snd, hlt⟩) ⊂
          S.filter fun j : Fin w.length ↦ (j : ℕ) < m := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨w.bfzColorPos x.fst ⟨x.snd, hlt⟩, hmem, fun h ↦
            (Finset.mem_filter.mp h).2.ne rfl⟩
        · intro j hj
          simp only [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, (Fin.lt_def.mp hj.2).trans hltm⟩
      have hcard2 := Finset.card_lt_card hsub
      have heq := ((Finset.orderEmbOfFin_eq_iff S hc ⟨x.snd, hlt⟩
        (w.bfzColorPos x.fst ⟨x.snd, hlt⟩)).mp rfl).2
      dsimp at heq
      omega
    · exact hm

private theorem bfzColorCount_take_eq_of_interval (w : List (I ⊕ I)) (x : w.BFZVertex) (m : ℕ)
    (hm : m ≤ w.length) (hlo : w.bfzIntervalLo x ≤ m) (hhi : m ≤ w.bfzIntervalHi x) :
    (w.take m).bfzColorCount x.fst = x.snd := by
  rw [bfzColorCount_take_eq_card_filter w x.fst m hm]
  set S := bfzColorPosFinset w x.fst
  have hc : S.card = w.bfzColorCount x.fst := card_bfzColorPosFinset w x.fst
  have hfilt : (S.filter fun j : Fin w.length ↦ (j : ℕ) < m) =
      Finset.image (S.orderEmbOfFin hc) (Finset.univ.filter fun k : Fin (w.bfzColorCount x.fst) ↦
        (k : ℕ) < (x.snd : ℕ)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hjS, hjm⟩
      have hjRange : j ∈ Set.range (S.orderEmbOfFin hc) := by
        rw [Finset.range_orderEmbOfFin]; exact hjS
      obtain ⟨k, hk⟩ := Set.mem_range.mp hjRange
      refine ⟨k, ?_, hk⟩
      by_contra hge
      have hle : (x.snd : ℕ) ≤ (k : ℕ) := by omega
      have hlt : (x.snd : ℕ) < w.bfzColorCount x.fst := lt_of_le_of_lt hle k.isLt
      have hlePos : w.bfzColorPos x.fst ⟨x.snd, hlt⟩ ≤ j :=
        hk ▸ (bfzColorPos_strictMono w x.fst).monotone hle
      have hhi' : w.bfzIntervalHi x = (w.bfzColorPos x.fst ⟨x.snd, hlt⟩ : ℕ) := by
        simp [bfzIntervalHi, hlt]
      omega
    · rintro ⟨k, hkx, rfl⟩
      refine ⟨Finset.orderEmbOfFin_mem S hc k, ?_⟩
      have hpos : 0 < (x.snd : ℕ) := by omega
      have hle := (bfzColorPos_strictMono w x.fst).monotone
        (show k ≤ ⟨(x.snd : ℕ) - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have hlo' : (w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ : ℕ) + 1 ≤ m := by
        simpa [bfzIntervalLo, hpos] using hlo
      exact lt_of_le_of_lt (Fin.le_def.mp hle) hlo'
  rw [hfilt, Finset.card_image_of_injective _ (S.orderEmbOfFin hc).injective]
  calc (Finset.univ.filter fun k : Fin (w.bfzColorCount x.fst) ↦
        (k : ℕ) < (x.snd : ℕ)).card
      = (Finset.range (x.snd : ℕ)).card := by
          refine Finset.card_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_
          · intro k hk; simpa using hk
          · intro k₁ _ k₂ _ h; exact Fin.ext h
          · intro a ha
            have ha' : a < (x.snd : ℕ) := Finset.mem_range.mp ha
            exact ⟨⟨a, lt_of_lt_of_le ha' (Nat.lt_succ_iff.mp x.snd.isLt)⟩,
              by simpa using ha', rfl⟩
    _ = x.snd := Finset.card_range _

theorem bfzColorCount_take_eq_iff (w : List (I ⊕ I)) (x : w.BFZVertex) (m : ℕ)
    (hm : m ≤ w.length) :
    (w.take m).bfzColorCount x.fst = x.snd ↔ w.bfzIntervalLo x ≤ m ∧ m ≤ w.bfzIntervalHi x :=
  ⟨bfzColorCount_take_eq_imp w x m hm, fun h ↦ bfzColorCount_take_eq_of_interval w x m hm h.1 h.2⟩

theorem bfzFactorEmb_inr_eq_iff (w : List (I ⊕ I)) (m : Fin w.length) (x : w.BFZVertex) :
    w.bfzFactorEmb m (.inr ()) = x ↔ 0 < (x.snd : ℕ) ∧ (m : ℕ) + 1 = w.bfzIntervalLo x := by
  constructor
  · intro h
    have hc : Sum.elim id id w[m] = x.fst := by
      simpa [bfzFactorEmb_inr] using congrArg Sigma.fst h
    have hsnd : (w.take m).bfzColorCount (Sum.elim id id w[m]) + 1 = x.snd := by
      simpa [bfzFactorEmb_inr] using congrArg (fun v : w.BFZVertex ↦ (v.snd : ℕ)) h
    have h0 : 0 < (x.snd : ℕ) := by omega
    have hcnt : (w.take m).bfzColorCount x.fst = (x.snd : ℕ) - 1 := by
      have hsub : (w.take m).bfzColorCount (Sum.elim id id w[m]) = (x.snd : ℕ) - 1 := by omega
      exact (congrArg (fun c : I ↦ (w.take m).bfzColorCount c) hc).symm.trans hsub
    have hpos : w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ = m :=
      (bfzColorPos_eq_iff w x.fst ⟨(x.snd : ℕ) - 1, by omega⟩ m).mpr ⟨hc, hcnt⟩
    refine ⟨h0, ?_⟩
    simp [bfzIntervalLo, h0, hpos]
  · rintro ⟨h0, hlo⟩
    have hx : (x.snd : ℕ) - 1 < w.bfzColorCount x.fst := by omega
    have hpos : w.bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, hx⟩ = m := by
      apply Fin.ext
      simp only [bfzIntervalLo, h0, ↓reduceDIte] at hlo
      omega
    have hc : Sum.elim id id w[m] = x.fst :=
      (congrArg (fun p : Fin w.length ↦ Sum.elim id id w[p]) hpos).symm.trans
        (w.bfzColorPos_color x.fst ⟨(x.snd : ℕ) - 1, hx⟩)
    have hcnt : (w.take m).bfzColorCount (Sum.elim id id w[m]) = (x.snd : ℕ) - 1 := by
      have h1 := congrArg (fun p : Fin w.length ↦ (w.take p).bfzColorCount x.fst) hpos
      have h2 := h1.symm.trans (w.bfzColorCount_take_bfzColorPos x.fst ⟨(x.snd : ℕ) - 1, hx⟩)
      exact (congrArg (fun c : I ↦ (w.take m).bfzColorCount c) hc).trans h2
    apply bfzVertex_ext
    · simpa [bfzFactorEmb_inr] using hc
    · simp only [bfzFactorEmb_inr, Fin.getElem_fin] at hcnt ⊢; omega

theorem bfzFactorEmb_inl_eq_iff (w : List (I ⊕ I)) (m : Fin w.length) (c : I)
    (x : w.BFZVertex) :
    w.bfzFactorEmb m (.inl c) = x ↔
      c = x.fst ∧ w.bfzIntervalLo x ≤ (m : ℕ) ∧ (m : ℕ) ≤ w.bfzIntervalHi x := by
  constructor
  · intro h
    have hc : c = x.fst := by
      simpa [bfzFactorEmb_inl] using congrArg Sigma.fst h
    subst hc
    have hsnd : (w.take m).bfzColorCount x.fst = x.snd := by
      simpa [bfzFactorEmb_inl] using congrArg (fun v : w.BFZVertex ↦ (v.snd : ℕ)) h
    exact ⟨rfl, (bfzColorCount_take_eq_iff w x m m.isLt.le).mp hsnd⟩
  · rintro ⟨rfl, hlo, hhi⟩
    have hsnd : (w.take m).bfzColorCount x.fst = x.snd :=
      (bfzColorCount_take_eq_iff w x m m.isLt.le).mpr ⟨hlo, hhi⟩
    exact bfzVertex_ext rfl (by simpa [bfzFactorEmb_inl] using hsnd)

theorem bfzFactorEmb_inl_eq_and_color (w : List (I ⊕ I)) {m : Fin w.length}
    {x : w.BFZVertex} (hc : Sum.elim id id w[m] = x.fst)
    (hinl : w.bfzFactorEmb m (.inl x.fst) = x) :
    ∃ h : (x.snd : ℕ) < w.bfzColorCount x.fst, m = w.bfzColorPos x.fst ⟨x.snd, h⟩ := by
  have hsnd : (w.take m).bfzColorCount x.fst = x.snd := by
    simpa [bfzFactorEmb_inl] using congrArg (fun v : w.BFZVertex ↦ (v.snd : ℕ)) hinl
  have hlt : (x.snd : ℕ) < w.bfzColorCount x.fst := by
    have := bfzColorCount_take_add_one_le w m
    rw [hc, hsnd] at this
    omega
  exact ⟨hlt, ((bfzColorPos_eq_iff w x.fst ⟨x.snd, hlt⟩ m).mpr ⟨hc, hsnd⟩).symm⟩

theorem bfzIntervalLo_ne_bfzColorPos_add_one (w : List (I ⊕ I)) {u v : w.BFZVertex}
    (huv : u.fst ≠ v.fst) (k : Fin (w.bfzColorCount v.fst)) :
    w.bfzIntervalLo u ≠ (w.bfzColorPos v.fst k : ℕ) + 1 := by
  unfold bfzIntervalLo
  split_ifs with h0
  · intro heq
    have hpos : w.bfzColorPos u.fst ⟨(u.snd : ℕ) - 1, by omega⟩ = w.bfzColorPos v.fst k :=
      Fin.ext (by omega)
    have hc1 := w.bfzColorPos_color u.fst ⟨(u.snd : ℕ) - 1, by omega⟩
    have hc2 := w.bfzColorPos_color v.fst k
    exact huv
      (hc1.symm.trans ((congrArg (fun p : Fin w.length ↦ Sum.elim id id w[p]) hpos).trans hc2))
  · omega

theorem bfzIntervalHi_ne_bfzColorPos (w : List (I ⊕ I)) {u v : w.BFZVertex}
    (huv : u.fst ≠ v.fst) (k : Fin (w.bfzColorCount v.fst)) :
    w.bfzIntervalHi u ≠ (w.bfzColorPos v.fst k : ℕ) := by
  unfold bfzIntervalHi
  split_ifs with hlt
  · intro heq
    have hpos : w.bfzColorPos u.fst ⟨u.snd, hlt⟩ = w.bfzColorPos v.fst k := Fin.ext heq
    have hc1 := w.bfzColorPos_color u.fst ⟨u.snd, hlt⟩
    have hc2 := w.bfzColorPos_color v.fst k
    exact huv
      (hc1.symm.trans ((congrArg (fun p : Fin w.length ↦ Sum.elim id id w[p]) hpos).trans hc2))
  · exact (w.bfzColorPos v.fst k).isLt.ne'

end PositionsAndIntervals

end List
