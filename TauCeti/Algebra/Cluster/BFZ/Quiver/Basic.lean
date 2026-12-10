/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Quiver.Elementary
public import TauCeti.Algebra.Cluster.BFZ.Rank

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The BFZ double-word quiver

Amalgamating the elementary all-frozen quivers `J_∘(w[a])` along a double word `w : List (I ⊕ I)`
gives `w.bfzFrozenQuiver`, whose rows and columns at exchangeable vertices have integer entries.
Its exchangeable columns agree with `w.bfzExchangeMatrix A`. Defrosting all exchangeable vertices
produces `w.bfzQuiver A s hs hAs`, whose exchange matrix equals `w.bfzExchangeMatrix A` and
therefore has full column rank over every nontrivial commutative ring.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §§2.2–2.3.
* V. Fock and A. Goncharov, *Cluster X-varieties, amalgamation, and Poisson–Lie groups*,
  Algebra, Arithmetic, and Geometry (2009), §3.2.
* A. Goncharov and L. Shen, *Quantum geometry of moduli spaces of local systems and
  representation theory*, §11.2.1 and §11.3.
-/

public section

namespace List

open TauCeti

variable {I : Type*} [DecidableEq I]

private theorem bfzColorCount_singleton_self (l : I ⊕ I) :
    [l].bfzColorCount (Sum.elim id id l) = 1 := by
  rw [bfzColorCount_cons, bfzColorCount_nil]
  simp

private theorem bfzColorCount_singleton_ne (l : I ⊕ I) {c : I} (hc : c ≠ Sum.elim id id l) :
    [l].bfzColorCount c = 0 := by
  rw [bfzColorCount_cons, bfzColorCount_nil]
  simp [hc.symm]

private theorem letter_of_wordPrefix_length_eq (w : List (I ⊕ I)) {u : w.BfzVertex}
    (hu : 0 < u.level) {a : Fin w.length} (hlen : u.wordPrefix.length = a.val + 1) :
    u.letter = w[a] := by
  have hp : w.take a ++ [w[a]] <+: w :=
    (take_succ_eq_append_getElem a.isLt).symm ▸ take_prefix (a.val + 1) w
  let v := BfzVertex.ofPrefix (w.take a) w[a] hp
  have hvlen : v.wordPrefix.length = a.val + 1 := by
    rw [BfzVertex.wordPrefix_ofPrefix, length_append, length_singleton, length_take,
      Nat.min_eq_left a.isLt.le]
  rw [BfzVertex.eq_of_wordPrefix_length_eq hu (hlen.trans hvlen.symm), BfzVertex.letter_ofPrefix]

private theorem color_of_wordPrefix_length_eq (w : List (I ⊕ I)) {u : w.BfzVertex}
    (hu : 0 < u.level) {a : Fin w.length} (hlen : u.wordPrefix.length = a.val + 1) :
    u.color = Sum.elim id id w[a] := by
  rw [← u.color_letter, letter_of_wordPrefix_length_eq w hu hlen]

private theorem sign_of_wordPrefix_length_eq (w : List (I ⊕ I)) {u : w.BfzVertex}
    (hu : 0 < u.level) {a : Fin w.length} (hlen : u.wordPrefix.length = a.val + 1) :
    (u.sign : ℚ) = if w[a].isLeft then 1 else -1 := by
  simp [BfzVertex.sign_def, letter_of_wordPrefix_length_eq w hu hlen]

private theorem fullMatrix_elementary_same_color_zero_one (w : List (I ⊕ I)) (a : Fin w.length)
    {x y : [w[a]].BfzVertex} (hxy : x.color = y.color) (hyk : y.color = Sum.elim id id w[a])
    (hx0 : x.level = 0) (hy1 : y.level = 1) :
    (w.bfzLetterVertexEmb a x).successor = some (w.bfzLetterVertexEmb a y) ∧
      (w.bfzLetterVertexEmb a y).wordPrefix.length = a.val + 1 ∧
      (w.bfzLetterVertexEmb a y).successor ≠ some (w.bfzLetterVertexEmb a x) ∧
      ((w.bfzLetterVertexEmb a y).sign : ℚ) = if w[a].isLeft then 1 else -1 := by
  have hsucc : (w.bfzLetterVertexEmb a x).successor = some (w.bfzLetterVertexEmb a y) :=
    BfzVertex.successor_eq_some_iff.mpr
      ⟨by simpa only [color_bfzLetterVertexEmb] using hxy,
       by simp only [level_bfzLetterVertexEmb, hxy, hx0, hy1]⟩
  have hne : (w.bfzLetterVertexEmb a y).successor ≠ some (w.bfzLetterVertexEmb a x) := by
    intro h
    have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hsucc
    have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some h
    omega
  have hlen : (w.bfzLetterVertexEmb a y).wordPrefix.length = a.val + 1 :=
    ((bfzLetterVertexEmb_level_one_eq_iff w a y ⟨hyk, hy1⟩ _).mp rfl).2
  have h0 : 0 < (w.bfzLetterVertexEmb a y).level := by
    simp only [level_bfzLetterVertexEmb, hy1]; omega
  exact ⟨hsucc, hlen, hne, sign_of_wordPrefix_length_eq w h0 hlen⟩

private theorem fullMatrix_elementary_extendByZero_same_color_in_range (w : List (I ⊕ I))
    (A : Matrix I I ℤ) (a : Fin w.length) {u v : w.BfzVertex} (huv : u.color = v.color)
    (x y : [w[a]].BfzVertex) (hx : w.bfzLetterVertexEmb a x = u)
    (hy : w.bfzLetterVertexEmb a y = v) :
    bfzElementaryFullMatrix A w[a] x y =
      (if u.successor = some v ∧ v.wordPrefix.length = a.val + 1 then (v.sign : ℚ) else 0) +
      (if v.successor = some u ∧ u.wordPrefix.length = a.val + 1 then -(u.sign : ℚ) else 0) := by
  subst hx hy
  have hxyc : x.color = y.color := by simpa only [color_bfzLetterVertexEmb] using huv
  by_cases hxk : x.color = Sum.elim id id w[a]
  · have hyk : y.color = Sum.elim id id w[a] := hxyc.symm.trans hxk
    rw [bfzElementaryFullMatrix_apply_of_color_eq A w[a] hxk hyk]
    have hxle : x.level ≤ 1 := by
      simpa [hxk, bfzColorCount_singleton_self] using x.level_le
    have hyle : y.level ≤ 1 := by
      simpa [hyk, bfzColorCount_singleton_self] using y.level_le
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxle with hx0 | hx1 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hyle with hy0 | hy1
    · have heq : w.bfzLetterVertexEmb a x = w.bfzLetterVertexEmb a y := by
        rw [BfzVertex.ext_iff]
        simp only [color_bfzLetterVertexEmb, level_bfzLetterVertexEmb, hxyc, hx0, hy0, and_self]
      simp [heq, hx0, hy0]
    · obtain ⟨hsucc, hlen, hne, hsign⟩ :=
        fullMatrix_elementary_same_color_zero_one w a hxyc hyk hx0 hy1
      simp [hsucc, hne, hlen, hsign, hx0, hy1]
    · obtain ⟨hsucc, hlen, hne, hsign⟩ :=
        fullMatrix_elementary_same_color_zero_one w a hxyc.symm hxk hy0 hx1
      simp [hsucc, hne, hlen, hsign, hx1, hy0]
    · have heq : w.bfzLetterVertexEmb a x = w.bfzLetterVertexEmb a y := by
        rw [BfzVertex.ext_iff]
        simp only [color_bfzLetterVertexEmb, level_bfzLetterVertexEmb, hxyc, hx1, hy1, and_self]
      simp [heq, hx1, hy1]
  · have hyk : y.color ≠ Sum.elim id id w[a] := fun h ↦ hxk (hxyc.trans h)
    rw [bfzElementaryFullMatrix_apply_of_color_ne A w[a] hxk hyk]
    have hx0 : x.level = 0 := by
      have := x.level_le; rw [bfzColorCount_singleton_ne w[a] hxk] at this; omega
    have hy0 : y.level = 0 := by
      have := y.level_le; rw [bfzColorCount_singleton_ne w[a] hyk] at this; omega
    have heq : w.bfzLetterVertexEmb a x = w.bfzLetterVertexEmb a y := by
      rw [BfzVertex.ext_iff]
      simp only [color_bfzLetterVertexEmb, level_bfzLetterVertexEmb, hxyc, hx0, hy0, and_self]
    simp [heq]

private theorem fullMatrix_elementary_extendByZero_same_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (a : Fin w.length) {u v : w.BfzVertex} (huv : u.color = v.color) :
    (bfzElementaryFullMatrix A w[a]).extendByZero
        (w.bfzLetterVertexEmb a) (w.bfzLetterVertexEmb a) u v =
      (if u.successor = some v ∧ v.wordPrefix.length = a.val + 1 then (v.sign : ℚ) else 0) +
      (if v.successor = some u ∧ u.wordPrefix.length = a.val + 1 then -(u.sign : ℚ) else 0) := by
  have h1le : 1 ≤ [w[a]].bfzColorCount (Sum.elim id id w[a]) := by
    rw [bfzColorCount_singleton_self]
  by_cases hu : u ∈ Set.range (w.bfzLetterVertexEmb a)
  · by_cases hv : v ∈ Set.range (w.bfzLetterVertexEmb a)
    · obtain ⟨x, hx⟩ := hu; obtain ⟨y, hy⟩ := hv
      rw [← hx, ← hy, Matrix.extendByZero_apply, hx, hy]
      exact fullMatrix_elementary_extendByZero_same_color_in_range w A a huv x y hx hy
    · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv]
      have h1 : ¬(u.successor = some v ∧ v.wordPrefix.length = a.val + 1) := by
        rintro ⟨hs, hlen⟩
        have hpos : 0 < v.level := by obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs; omega
        exact hv ⟨⟨Sum.elim id id w[a], 1, h1le⟩,
          (bfzLetterVertexEmb_level_one_eq_iff w a _ ⟨rfl, rfl⟩ v).mpr ⟨hpos, hlen⟩⟩
      have h2 : ¬(v.successor = some u ∧ u.wordPrefix.length = a.val + 1) := by
        rintro ⟨hs, hlen⟩
        have hsp : v.successorPrefixLength = WithTop.some (a.val + 1) := by
          rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, hlen]
        exact hv ⟨⟨Sum.elim id id w[a], 0, Nat.zero_le _⟩,
          (bfzLetterVertexEmb_level_zero_of_color_eq_iff w a _ ⟨rfl, rfl⟩ v).mpr hsp⟩
      simp only [h1, h2, ↓reduceIte, add_zero]
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu]
    have h1 : ¬(u.successor = some v ∧ v.wordPrefix.length = a.val + 1) := by
      rintro ⟨hs, hlen⟩
      have hsp : u.successorPrefixLength = WithTop.some (a.val + 1) := by
        rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, hlen]
      exact hu ⟨⟨Sum.elim id id w[a], 0, Nat.zero_le _⟩,
        (bfzLetterVertexEmb_level_zero_of_color_eq_iff w a _ ⟨rfl, rfl⟩ u).mpr hsp⟩
    have h2 : ¬(v.successor = some u ∧ u.wordPrefix.length = a.val + 1) := by
      rintro ⟨hs, hlen⟩
      have hpos : 0 < u.level := by obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs; omega
      exact hu ⟨⟨Sum.elim id id w[a], 1, h1le⟩,
        (bfzLetterVertexEmb_level_one_eq_iff w a _ ⟨rfl, rfl⟩ u).mpr ⟨hpos, hlen⟩⟩
    simp only [h1, h2, ↓reduceIte, add_zero]

private theorem sum_ite_wordPrefix_length_eq (w : List (I ⊕ I)) (v : w.BfzVertex) (P : Prop)
    [Decidable P] (f : ℚ) (hv : P → 0 < v.level) :
    (∑ a : Fin w.length, if P ∧ v.wordPrefix.length = a.val + 1 then f else 0) =
      if P then f else 0 := by
  by_cases hP : P
  · have hpos : 0 < v.wordPrefix.length := by
      rw [pos_iff_ne_zero]
      intro h0
      have hnil := (v.wordPrefix_eq_nil_iff).mp (List.eq_nil_of_length_eq_zero h0)
      exact (hv hP).ne' hnil
    have hlt : v.wordPrefix.length - 1 < w.length := by
      have := v.wordPrefix_isPrefix.length_le; omega
    let a₀ : Fin w.length := ⟨v.wordPrefix.length - 1, hlt⟩
    rw [Finset.sum_eq_single a₀]
    · simp [hP, a₀, Nat.sub_add_cancel hpos]
    · intro a _ ha
      have hne : v.wordPrefix.length ≠ a.val + 1 := fun h ↦ ha (Fin.ext (by simp [a₀, h]))
      simp [hne]
    · simp
  · simp [hP]

private theorem fullMatrix_bfzFrozenQuiver_apply_same_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    {u v : w.BfzVertex} (huv : u.color = v.color) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix u v =
      if u.successor = some v then (v.sign : ℚ)
      else if v.successor = some u then -(u.sign : ℚ)
      else 0 := by
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_elementary_extendByZero_same_color w A _ huv, Finset.sum_add_distrib]
  rw [sum_ite_wordPrefix_length_eq w v (u.successor = some v) (v.sign : ℚ)
      (fun h ↦ by obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp h; omega),
    sum_ite_wordPrefix_length_eq w u (v.successor = some u) (-(u.sign : ℚ))
      (fun h ↦ by obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp h; omega)]
  by_cases h1 : u.successor = some v <;> by_cases h2 : v.successor = some u
  · have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some h1
    have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some h2
    omega
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

private noncomputable def bfzHalfContrib (w : List (I ⊕ I)) (u v : w.BfzVertex) : ℚ :=
  (if 0 < v.level ∧ u.wordPrefix.length < v.wordPrefix.length ∧
      WithTop.some v.wordPrefix.length < u.successorPrefixLength
    then (1 / 2 : ℚ) * (v.sign : ℚ) else 0) -
  match v.successor with
  | none => 0
  | some v' =>
    if u.wordPrefix.length < v'.wordPrefix.length ∧
        WithTop.some v'.wordPrefix.length < u.successorPrefixLength
      then (1 / 2 : ℚ) * (v'.sign : ℚ) else 0

private noncomputable def bfzHalfContribAt (w : List (I ⊕ I)) (a : Fin w.length)
    (u v : w.BfzVertex) : ℚ :=
  (if 0 < v.level ∧ u.wordPrefix.length < v.wordPrefix.length ∧
      WithTop.some v.wordPrefix.length < u.successorPrefixLength ∧
      v.wordPrefix.length = a.val + 1
    then (1 / 2 : ℚ) * (v.sign : ℚ) else 0) -
  match v.successor with
  | none => 0
  | some v' =>
    if u.wordPrefix.length < v'.wordPrefix.length ∧
        WithTop.some v'.wordPrefix.length < u.successorPrefixLength ∧
        v'.wordPrefix.length = a.val + 1
      then (1 / 2 : ℚ) * (v'.sign : ℚ) else 0

private theorem sum_bfzHalfContribAt (w : List (I ⊕ I)) (u v : w.BfzVertex) :
    (∑ a : Fin w.length, bfzHalfContribAt w a u v) = bfzHalfContrib w u v := by
  simp only [bfzHalfContribAt, bfzHalfContrib, Finset.sum_sub_distrib]
  congr 1
  · simp_rw [← and_assoc]
    exact sum_ite_wordPrefix_length_eq w v _ _ (fun h ↦ h.1.1)
  · cases hs : v.successor with
    | none => simp
    | some v' =>
      simp_rw [← and_assoc]
      exact sum_ite_wordPrefix_length_eq w v' _ _
        (fun _ ↦ by obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs; omega)

private theorem bfzHalfContribAt_eq_zero_of_color_ne (w : List (I ⊕ I)) (a : Fin w.length)
    (u v : w.BfzVertex) (hv : v.color ≠ Sum.elim id id w[a]) :
    bfzHalfContribAt w a u v = 0 := by
  have h1 : ¬(0 < v.level ∧ u.wordPrefix.length < v.wordPrefix.length ∧
      WithTop.some v.wordPrefix.length < u.successorPrefixLength ∧
      v.wordPrefix.length = a.val + 1) :=
    fun h ↦ hv (color_of_wordPrefix_length_eq w h.1 h.2.2.2)
  rw [bfzHalfContribAt]
  simp only [h1, ↓reduceIte, zero_sub, neg_eq_zero]
  cases hs : v.successor with
  | none => rfl
  | some v' =>
    dsimp only
    rw [ite_eq_right]
    rintro ⟨_, _, hlen⟩
    obtain ⟨hc, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs
    exact hv (hc.trans (color_of_wordPrefix_length_eq w (by omega) hlen))

private theorem bfzHalfContribAt_of_color_eq (w : List (I ⊕ I)) (a : Fin w.length)
    (u v : w.BfzVertex) (hu : u.color ≠ Sum.elim id id w[a]) (hv : v.color = Sum.elim id id w[a])
    (x : [w[a]].BfzVertex) (hx : w.bfzLetterVertexEmb a x = v) :
    bfzHalfContribAt w a u v =
      @ite ℚ (u ∈ Set.range (w.bfzLetterVertexEmb a)) (Classical.propDecidable _)
        ((if w[a].isLeft then (1 : ℚ) else -1) * ((x.level : ℚ) - 1 / 2)) 0 := by
  classical
  have hxk : x.color = Sum.elim id id w[a] := by rw [← color_bfzLetterVertexEmb w a x, hx, hv]
  have hxle : x.level ≤ 1 := by
    simpa [hxk, bfzColorCount_singleton_self] using x.level_le
  have hur : u ∈ Set.range (w.bfzLetterVertexEmb a) ↔
      u.wordPrefix.length < a.val + 1 ∧ WithTop.some (a.val + 1) < u.successorPrefixLength :=
    bfzLetterVertexEmb_of_color_ne_iff w a hu
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hxle with hx0 | hx1
  · have hsp : v.successorPrefixLength = WithTop.some (a.val + 1) :=
      (bfzLetterVertexEmb_level_zero_of_color_eq_iff w a x ⟨hxk, hx0⟩ v).mp hx
    cases hs : v.successor with
    | none =>
      rw [(BfzVertex.successorPrefixLength_eq_top_iff v).mpr
        ((BfzVertex.successor_eq_none_iff v).mp hs)] at hsp
      exact False.elim (WithTop.top_ne_coe hsp)
    | some v' =>
      have hlen : v'.wordPrefix.length = a.val + 1 := by
        rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs] at hsp
        exact WithTop.coe_inj.mp hsp
      have hne : v.wordPrefix.length ≠ a.val + 1 := by
        have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hs; omega
      have hv'pos : 0 < v'.level := by
        obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hs; omega
      have hsign : (v'.sign : ℚ) = if w[a].isLeft then 1 else -1 :=
        sign_of_wordPrefix_length_eq w hv'pos hlen
      simp only [bfzHalfContribAt, hne, and_false, ↓reduceIte, zero_sub, hs, hlen, and_true,
        hsign, ← hur, hx0, Nat.cast_zero]
      split_ifs <;> ring
  · obtain ⟨hvpos, hlen⟩ :=
      (bfzLetterVertexEmb_level_one_eq_iff w a x ⟨hxk, hx1⟩ v).mp hx
    have hsign : (v.sign : ℚ) = if w[a].isLeft then 1 else -1 :=
      sign_of_wordPrefix_length_eq w hvpos hlen
    have hne2 : ∀ v', v.successor = some v' → v'.wordPrefix.length ≠ a.val + 1 := fun v' hs ↦ by
      have := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hs; omega
    simp only [bfzHalfContribAt, hvpos, true_and, hlen, and_true, hsign, ← hur, hx1]
    cases hs : v.successor with
    | none => simp only [sub_zero]; split_ifs <;> ring
    | some v' =>
      simp only [hne2 v' hs, and_false, ↓reduceIte, sub_zero]
      split_ifs <;> ring

private theorem bfzHalfContribAt_eq_zero_of_notMem_range (w : List (I ⊕ I)) (a : Fin w.length)
    (u v : w.BfzVertex) (hv : v ∉ Set.range (w.bfzLetterVertexEmb a)) :
    bfzHalfContribAt w a u v = 0 := by
  have h1le : 1 ≤ [w[a]].bfzColorCount (Sum.elim id id w[a]) := by
    rw [bfzColorCount_singleton_self]
  by_cases hvc : v.color = Sum.elim id id w[a]
  · have hn1 : ¬(0 < v.level ∧ u.wordPrefix.length < v.wordPrefix.length ∧
        WithTop.some v.wordPrefix.length < u.successorPrefixLength ∧
        v.wordPrefix.length = a.val + 1) := fun h ↦
      hv ⟨⟨Sum.elim id id w[a], 1, h1le⟩,
        (bfzLetterVertexEmb_level_one_eq_iff w a _ ⟨rfl, rfl⟩ v).mpr ⟨h.1, h.2.2.2⟩⟩
    rw [bfzHalfContribAt]
    simp only [hn1, ↓reduceIte, zero_sub, neg_eq_zero]
    cases hs : v.successor with
    | none => rfl
    | some v' =>
      dsimp only
      rw [ite_eq_right]
      rintro ⟨_, _, hlen⟩
      have hsp : v.successorPrefixLength = WithTop.some (a.val + 1) := by
        rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs, hlen]
      exact hv ⟨⟨Sum.elim id id w[a], 0, Nat.zero_le _⟩,
        (bfzLetterVertexEmb_level_zero_of_color_eq_iff w a _ ⟨rfl, rfl⟩ v).mpr hsp⟩
  · exact bfzHalfContribAt_eq_zero_of_color_ne w a u v hvc

private theorem fullMatrix_elementary_ne_color_in_range (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (a : Fin w.length) {u v : w.BfzVertex} (huv : u.color ≠ v.color)
    (x y : [w[a]].BfzVertex) (hx : w.bfzLetterVertexEmb a x = u)
    (hy : w.bfzLetterVertexEmb a y = v) :
    bfzElementaryFullMatrix A w[a] x y =
      (bfzHalfContribAt w a u v - bfzHalfContribAt w a v u) * (A v.color u.color : ℚ) := by
  classical
  set k := Sum.elim id id w[a]
  by_cases huc : u.color = k
  · have hvc : v.color ≠ k := fun h ↦ huv (huc.trans h.symm)
    have hxk : x.color = k := by rw [← color_bfzLetterVertexEmb w a x, hx, huc]
    have hyk : y.color ≠ k := by rw [← color_bfzLetterVertexEmb w a y, hy]; exact hvc
    rw [bfzElementaryFullMatrix_apply_of_color_eq_ne A w[a] hxk hyk,
      bfzHalfContribAt_eq_zero_of_color_ne w a u v hvc,
      bfzHalfContribAt_of_color_eq w a v u hvc huc x hx]
    simp only [show v ∈ Set.range (w.bfzLetterVertexEmb a) from ⟨y, hy⟩, ↓reduceIte]
    have hyc : y.color = v.color := by rw [← color_bfzLetterVertexEmb w a y, hy]
    rw [hyc, huc]; ring
  · by_cases hvc : v.color = k
    · have hxk : x.color ≠ k := by rw [← color_bfzLetterVertexEmb w a x, hx]; exact huc
      have hyk : y.color = k := by rw [← color_bfzLetterVertexEmb w a y, hy, hvc]
      rw [bfzElementaryFullMatrix_apply_of_color_ne_eq A w[a] hxk hyk,
        bfzHalfContribAt_eq_zero_of_color_ne w a v u huc,
        bfzHalfContribAt_of_color_eq w a u v huc hvc y hy]
      simp only [show u ∈ Set.range (w.bfzLetterVertexEmb a) from ⟨x, hx⟩, ↓reduceIte]
      have hxc : x.color = u.color := by rw [← color_bfzLetterVertexEmb w a x, hx]
      rw [hxc, hvc]; ring
    · have hxk : x.color ≠ k := by rw [← color_bfzLetterVertexEmb w a x, hx]; exact huc
      have hyk : y.color ≠ k := by rw [← color_bfzLetterVertexEmb w a y, hy]; exact hvc
      rw [bfzElementaryFullMatrix_apply_of_color_ne A w[a] hxk hyk,
        bfzHalfContribAt_eq_zero_of_color_ne w a u v hvc,
        bfzHalfContribAt_eq_zero_of_color_ne w a v u huc]
      simp

private theorem fullMatrix_elementary_extendByZero_ne_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (a : Fin w.length) {u v : w.BfzVertex} (huv : u.color ≠ v.color) :
    (bfzElementaryFullMatrix A w[a]).extendByZero
        (w.bfzLetterVertexEmb a) (w.bfzLetterVertexEmb a) u v =
      (bfzHalfContribAt w a u v - bfzHalfContribAt w a v u) * (A v.color u.color : ℚ) := by
  classical
  set k := Sum.elim id id w[a]
  by_cases hu : u ∈ Set.range (w.bfzLetterVertexEmb a) <;>
    by_cases hv : v ∈ Set.range (w.bfzLetterVertexEmb a)
  · obtain ⟨x, hx⟩ := hu; obtain ⟨y, hy⟩ := hv
    rw [← hx, ← hy, Matrix.extendByZero_apply, hx, hy]
    exact fullMatrix_elementary_ne_color_in_range w A a huv x y hx hy
  · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv,
      bfzHalfContribAt_eq_zero_of_notMem_range w a u v hv]
    have h2 : bfzHalfContribAt w a v u = 0 := by
      by_cases huc : u.color = k
      · obtain ⟨x, hx⟩ := hu
        rw [bfzHalfContribAt_of_color_eq w a v u (fun h ↦ huv (huc.trans h.symm)) huc x hx]
        simp only [hv, ↓reduceIte]
      · exact bfzHalfContribAt_eq_zero_of_color_ne w a v u huc
    rw [h2]; simp
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu,
      bfzHalfContribAt_eq_zero_of_notMem_range w a v u hu]
    have h1 : bfzHalfContribAt w a u v = 0 := by
      by_cases hvc : v.color = k
      · obtain ⟨y, hy⟩ := hv
        rw [bfzHalfContribAt_of_color_eq w a u v (fun h ↦ huv (h.trans hvc.symm)) hvc y hy]
        simp only [hu, ↓reduceIte]
      · exact bfzHalfContribAt_eq_zero_of_color_ne w a u v hvc
    rw [h1]; simp
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu,
      bfzHalfContribAt_eq_zero_of_notMem_range w a u v hv,
      bfzHalfContribAt_eq_zero_of_notMem_range w a v u hu]
    simp

private theorem fullMatrix_bfzFrozenQuiver_apply_ne_color (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    {u v : w.BfzVertex} (huv : u.color ≠ v.color) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix u v =
      (bfzHalfContrib w u v - bfzHalfContrib w v u) * (A v.color u.color : ℚ) := by
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_elementary_extendByZero_ne_color w A _ huv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, sum_bfzHalfContribAt]

private theorem not_isInclinedPair_of_color_eq {w : List (I ⊕ I)} {u v : w.BfzVertex}
    (huv : u.color = v.color) : ¬u.IsInclinedPair v := by
  intro h
  have hlt := h.wordPrefix_length_lt
  have hsp := h.wordPrefix_length_lt_successorPrefixLength
  cases hs : u.successor with
  | none =>
    have hl := (BfzVertex.wordPrefix_length_lt_iff_of_color_eq huv).mp hlt
    have hv := v.level_le
    rw [← huv, ← (BfzVertex.successor_eq_none_iff u).mp hs] at hv
    omega
  | some u' =>
    rw [BfzVertex.successorPrefixLength_of_successor_eq_some hs] at hsp
    have hle := BfzVertex.wordPrefix_length_le_of_successor_eq_some hs huv hlt
    exact (WithTop.coe_lt_coe.mp hsp).not_ge hle

private theorem fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable_same_color
    (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hAs : ∀ i j, s i * A j i = s j * A i j) {u : w.BfzVertex} {v : w.BfzExchangeable}
    (huv : u.color = v.val.color) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix u v.val = (w.bfzExchangeMatrix A u v : ℚ) := by
  rw [fullMatrix_bfzFrozenQuiver_apply_same_color w A s hs hAs huv]
  by_cases h1 : u.successor = some v.val
  · simp [h1]
  · by_cases h2 : v.val.successor = some u
    · have hgt : v.val.wordPrefix.length < u.wordPrefix.length :=
        BfzVertex.wordPrefix_length_lt_of_successor_eq_some h2
      simp [h1, h2, bfzExchangeMatrix_apply_of_gt w A u v hgt]
    · simp only [h1, h2, ↓reduceIte]
      rcases lt_trichotomy u.wordPrefix.length v.val.wordPrefix.length with hlt | heq | hgt
      · have hni : ¬u.IsInclinedPair v.val := not_isInclinedPair_of_color_eq huv
        rw [bfzExchangeMatrix_apply_of_lt w A u v hlt, ite_eq_right h1, ite_eq_right hni]
        simp
      · have hequv : u = v.val :=
          (BfzVertex.eq_of_wordPrefix_length_eq v.property.level_pos heq.symm).symm
        subst hequv
        simp
      · have hni : ¬v.val.IsInclinedPair u := not_isInclinedPair_of_color_eq huv.symm
        rw [bfzExchangeMatrix_apply_of_gt w A u v hgt, ite_eq_right h2, ite_eq_right hni]
        simp

private theorem sign_eq_one_or_neg_one {w : List (I ⊕ I)} (v : w.BfzVertex) :
    (v.sign : ℚ) = 1 ∨ (v.sign : ℚ) = -1 := by
  rw [BfzVertex.sign_def]; split <;> simp

private theorem sign_eq_neg_of_ne {w : List (I ⊕ I)} {u v : w.BfzVertex} (hne : u.sign ≠ v.sign) :
    (u.sign : ℚ) = -(v.sign : ℚ) := by
  rcases sign_eq_one_or_neg_one u with h | h <;> rcases sign_eq_one_or_neg_one v with h' | h'
  · exact absurd (Int.cast_injective (α := ℚ) (h.trans h'.symm)) hne
  · rw [h, h']; ring
  · rw [h, h']
  · exact absurd (Int.cast_injective (α := ℚ) (h.trans h'.symm)) hne

private theorem sign_eq_of_ne_neg {w : List (I ⊕ I)} {u v : w.BfzVertex} (hne : u.sign ≠ -v.sign) :
    (u.sign : ℚ) = (v.sign : ℚ) := by
  rcases sign_eq_one_or_neg_one u with h | h <;> rcases sign_eq_one_or_neg_one v with h' | h'
  · rw [h, h']
  · exact absurd (Int.cast_injective (α := ℚ) (by push_cast; linarith)) hne
  · exact absurd (Int.cast_injective (α := ℚ) (by push_cast; linarith)) hne
  · rw [h, h']

private theorem bfzHalfContrib_sub_lt_none {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} {v' : w.BfzVertex} (hv' : v.val.successor = some v')
    (hlt : u.wordPrefix.length < v.val.wordPrefix.length) (hu : u.successor = none) :
    (if u.wordPrefix.length < v.val.wordPrefix.length ∧
          WithTop.some v.val.wordPrefix.length < u.successorPrefixLength
        then (1 / 2 : ℚ) * (v.val.sign : ℚ) else 0) -
      (if u.wordPrefix.length < v'.wordPrefix.length ∧
          WithTop.some v'.wordPrefix.length < u.successorPrefixLength
        then (1 / 2 : ℚ) * (v'.sign : ℚ) else 0) =
      if u.IsInclinedPair v.val then (v.val.sign : ℚ) else 0 := by
  have hvv' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hv'
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have htop := (BfzVertex.successorPrefixLength_eq_top_iff u).mpr
    ((BfzVertex.successor_eq_none_iff u).mp hu)
  have hltv' : u.wordPrefix.length < v'.wordPrefix.length := hlt.trans hvv'
  simp only [hlt, hltv', htop, WithTop.coe_lt_top, and_self, ↓reduceIte]
  by_cases hv's : v'.sign = -v.val.sign
  · have hi : u.IsInclinedPair v.val := (BfzVertex.isInclinedPair_iff _ _).mpr
      ⟨hlt, Or.inr ⟨by rw [hspv, WithTop.coe_lt_coe]; exact hvv',
        by rw [hspv, htop]; exact WithTop.coe_lt_top _, by simp [hv', hv's]⟩⟩
    simp only [hi, ↓reduceIte, hv's, Int.cast_neg]; ring
  · have hi : ¬u.IsInclinedPair v.val := by
      rw [BfzVertex.isInclinedPair_iff]
      rintro ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
      · rw [htop] at h2; exact not_lt_of_ge le_top h2
      · simp only [hv', Option.map_some, Option.some.injEq] at h3; exact hv's h3
    simp only [hi, ↓reduceIte, sign_eq_of_ne_neg hv's]; ring

private theorem bfzHalfContrib_sub_lt_some_after {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} {v' u' : w.BfzVertex}
    (hv' : v.val.successor = some v') (hlt : u.wordPrefix.length < v.val.wordPrefix.length)
    (hu : u.successor = some u') (hgt2 : v'.wordPrefix.length < u'.wordPrefix.length) :
    (1 / 2 : ℚ) * (v.val.sign : ℚ) - (1 / 2 : ℚ) * (v'.sign : ℚ) =
      if u.IsInclinedPair v.val then (v.val.sign : ℚ) else 0 := by
  have hvv' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hv'
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have hspu := BfzVertex.successorPrefixLength_of_successor_eq_some hu
  by_cases hv's : v'.sign = -v.val.sign
  · have hi : u.IsInclinedPair v.val := (BfzVertex.isInclinedPair_iff _ _).mpr
      ⟨hlt, Or.inr ⟨by rw [hspv]; exact WithTop.coe_lt_coe.mpr hvv',
        by rw [hspu, hspv]; exact WithTop.coe_lt_coe.mpr hgt2, by simp [hv', hv's]⟩⟩
    simp only [hi, ↓reduceIte, hv's, Int.cast_neg]; ring
  · have hi : ¬u.IsInclinedPair v.val := by
      rw [BfzVertex.isInclinedPair_iff]
      rintro ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
      · rw [hspu, hspv, WithTop.coe_lt_coe] at h2; omega
      · simp only [hv', Option.map_some, Option.some.injEq] at h3; exact hv's h3
    simp only [hi, ↓reduceIte, sign_eq_of_ne_neg hv's]; ring

private theorem bfzHalfContrib_sub_lt_some {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} {v' u' : w.BfzVertex} (huv : u.color ≠ v.val.color)
    (hv' : v.val.successor = some v') (hlt : u.wordPrefix.length < v.val.wordPrefix.length)
    (hu : u.successor = some u') :
    (if u.wordPrefix.length < v.val.wordPrefix.length ∧
          WithTop.some v.val.wordPrefix.length < u.successorPrefixLength
        then (1 / 2 : ℚ) * (v.val.sign : ℚ) else 0) -
      (if u.wordPrefix.length < v'.wordPrefix.length ∧
          WithTop.some v'.wordPrefix.length < u.successorPrefixLength
        then (1 / 2 : ℚ) * (v'.sign : ℚ) else 0) +
      (if v.val.wordPrefix.length < u'.wordPrefix.length ∧
          WithTop.some u'.wordPrefix.length < v.val.successorPrefixLength
        then (1 / 2 : ℚ) * (u'.sign : ℚ) else 0) =
      if u.IsInclinedPair v.val then (v.val.sign : ℚ) else 0 := by
  have hvpos := v.property.level_pos
  have hv'pos : 0 < v'.level := by
    obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hv'; omega
  have hvv' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hv'
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have hspu := BfzVertex.successorPrefixLength_of_successor_eq_some hu
  have hu'ne1 : u'.wordPrefix.length ≠ v.val.wordPrefix.length := fun h ↦ huv <| by
    rw [(BfzVertex.successor_eq_some_iff.mp hu).1,
      ← BfzVertex.eq_of_wordPrefix_length_eq hvpos h.symm]
  have hu'ne2 : u'.wordPrefix.length ≠ v'.wordPrefix.length := fun h ↦ huv <| by
    rw [(BfzVertex.successor_eq_some_iff.mp hu).1,
      ← BfzVertex.eq_of_wordPrefix_length_eq hv'pos h.symm,
      ← (BfzVertex.successor_eq_some_iff.mp hv').1]
  simp only [hlt, hlt.trans hvv', hspu, hspv, WithTop.coe_lt_coe, true_and]
  rcases lt_or_gt_of_ne hu'ne1 with hlt1 | hgt1
  · have hni : ¬u.IsInclinedPair v.val := by
      rw [BfzVertex.isInclinedPair_iff]
      rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2, _⟩⟩ <;>
        [rw [hspu, WithTop.coe_lt_coe] at h1; rw [hspv, hspu, WithTop.coe_lt_coe] at h2] <;> omega
    have hlt2 : ¬v'.wordPrefix.length < u'.wordPrefix.length := by omega
    simp [hni, not_lt.mpr hlt1.le, hlt2]
  · rcases lt_or_gt_of_ne hu'ne2 with hlt2 | hgt2
    · simp only [hgt1, lt_asymm hlt2, hlt2, and_self, ↓reduceIte, sub_zero]
      by_cases hus : u'.sign = v.val.sign
      · have hi : u.IsInclinedPair v.val := (BfzVertex.isInclinedPair_iff _ _).mpr
          ⟨hlt, Or.inl ⟨by rw [hspu]; exact WithTop.coe_lt_coe.mpr hgt1,
            by rw [hspu, hspv]; exact WithTop.coe_lt_coe.mpr hlt2, by simp [hu, hus]⟩⟩
        simp only [hi, ↓reduceIte, hus]; ring
      · have hi : ¬u.IsInclinedPair v.val := by
          rw [BfzVertex.isInclinedPair_iff]
          rintro ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
          · simp only [hu, Option.map_some, Option.some.injEq] at h3; exact hus h3
          · rw [hspu, hspv, WithTop.coe_lt_coe] at h2; omega
        simp only [hi, ↓reduceIte, sign_eq_neg_of_ne hus]; ring
    · simp only [hgt1, hgt2, lt_asymm hgt2, and_false, ↓reduceIte, add_zero]
      exact bfzHalfContrib_sub_lt_some_after hv' hlt hu hgt2

private theorem bfzHalfContrib_sub_of_isExchangeable_lt {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} (huv : u.color ≠ v.val.color)
    (hlt : u.wordPrefix.length < v.val.wordPrefix.length) :
    bfzHalfContrib w u v.val - bfzHalfContrib w v.val u =
      if u.IsInclinedPair v.val then (v.val.sign : ℚ) else 0 := by
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp
    ((BfzVertex.isExchangeable_iff_successor_ne_none v.val).mp v.property).2
  have h3 : (if 0 < u.level ∧ v.val.wordPrefix.length < u.wordPrefix.length ∧
        WithTop.some u.wordPrefix.length < v.val.successorPrefixLength
      then (1 / 2 : ℚ) * (u.sign : ℚ) else 0) = 0 := by
    rw [ite_eq_right]; rintro ⟨_, h, _⟩; omega
  simp only [bfzHalfContrib, v.property.level_pos, true_and, hv', h3, zero_sub, sub_neg_eq_add]
  cases hu : u.successor with
  | none =>
    simpa [hu] using bfzHalfContrib_sub_lt_none hv' hlt hu
  | some u' =>
    exact bfzHalfContrib_sub_lt_some huv hv' hlt hu

private theorem bfzHalfContrib_sub_gt_lt_none {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} {v' : w.BfzVertex} (hv' : v.val.successor = some v')
    (hgt : v.val.wordPrefix.length < u.wordPrefix.length)
    (hlt1 : u.wordPrefix.length < v'.wordPrefix.length) (hu : u.successor = none) :
    -((1 / 2 : ℚ) * (v'.sign : ℚ) + (1 / 2 : ℚ) * (u.sign : ℚ)) =
      if v.val.IsInclinedPair u then -(u.sign : ℚ) else 0 := by
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have htop := (BfzVertex.successorPrefixLength_eq_top_iff u).mpr
    ((BfzVertex.successor_eq_none_iff u).mp hu)
  by_cases hv's : v'.sign = u.sign
  · have hi : v.val.IsInclinedPair u := (BfzVertex.isInclinedPair_iff _ _).mpr
      ⟨hgt, Or.inl ⟨by rw [hspv, WithTop.coe_lt_coe]; exact hlt1,
        by rw [hspv, htop]; exact WithTop.coe_lt_top _, by simp [hv', hv's]⟩⟩
    simp only [hi, ↓reduceIte, hv's]; ring
  · have hi : ¬v.val.IsInclinedPair u := by
      rw [BfzVertex.isInclinedPair_iff]
      rintro ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
      · simp only [hv', Option.map_some, Option.some.injEq] at h3; exact hv's h3
      · rw [htop] at h2; exact not_lt_of_ge le_top h2
    simp only [hi, ↓reduceIte, sign_eq_neg_of_ne hv's]; ring

private theorem bfzHalfContrib_sub_gt_lt_some {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} {v' u' : w.BfzVertex} (huv : u.color ≠ v.val.color)
    (hv' : v.val.successor = some v') (hgt : v.val.wordPrefix.length < u.wordPrefix.length)
    (hlt1 : u.wordPrefix.length < v'.wordPrefix.length) (hu : u.successor = some u') :
    -(if v'.wordPrefix.length < u'.wordPrefix.length
        then (1 / 2 : ℚ) * (v'.sign : ℚ) else 0) -
      ((1 / 2 : ℚ) * (u.sign : ℚ) -
        if u'.wordPrefix.length < v'.wordPrefix.length
          then (1 / 2 : ℚ) * (u'.sign : ℚ) else 0) =
      if v.val.IsInclinedPair u then -(u.sign : ℚ) else 0 := by
  have hv'pos : 0 < v'.level := by
    obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hv'; omega
  have huu' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hu
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have hspu := BfzVertex.successorPrefixLength_of_successor_eq_some hu
  have hu'ne : u'.wordPrefix.length ≠ v'.wordPrefix.length := fun h ↦ huv <| by
    rw [(BfzVertex.successor_eq_some_iff.mp hu).1,
      ← BfzVertex.eq_of_wordPrefix_length_eq hv'pos h.symm,
      ← (BfzVertex.successor_eq_some_iff.mp hv').1]
  rcases lt_or_gt_of_ne hu'ne with hlt2 | hgt2
  · simp only [lt_asymm hlt2, hlt2, ↓reduceIte, neg_zero, zero_sub]
    by_cases hus : u'.sign = -u.sign
    · have hi : v.val.IsInclinedPair u := (BfzVertex.isInclinedPair_iff _ _).mpr
        ⟨hgt, Or.inr ⟨by rw [hspu, WithTop.coe_lt_coe]; exact huu',
          by rw [hspu, hspv, WithTop.coe_lt_coe]; exact hlt2, by simp [hu, hus]⟩⟩
      simp only [hi, ↓reduceIte, hus, Int.cast_neg]; ring
    · have hi : ¬v.val.IsInclinedPair u := by
        rw [BfzVertex.isInclinedPair_iff]
        rintro ⟨_, ⟨_, h2, _⟩ | ⟨_, _, h3⟩⟩
        · rw [hspu, hspv, WithTop.coe_lt_coe] at h2; omega
        · simp only [hu, Option.map_some, Option.some.injEq] at h3; exact hus h3
      simp only [hi, ↓reduceIte, sign_eq_of_ne_neg hus]; ring
  · simp only [hgt2, lt_asymm hgt2, ↓reduceIte, sub_zero]
    by_cases hv's : v'.sign = u.sign
    · have hi : v.val.IsInclinedPair u := (BfzVertex.isInclinedPair_iff _ _).mpr
        ⟨hgt, Or.inl ⟨by rw [hspv, WithTop.coe_lt_coe]; exact hlt1,
          by rw [hspu, hspv, WithTop.coe_lt_coe]; exact hgt2, by simp [hv', hv's]⟩⟩
      simp only [hi, ↓reduceIte, hv's]; ring
    · have hi : ¬v.val.IsInclinedPair u := by
        rw [BfzVertex.isInclinedPair_iff]
        rintro ⟨_, ⟨_, _, h3⟩ | ⟨_, h2, _⟩⟩
        · simp only [hv', Option.map_some, Option.some.injEq] at h3; exact hv's h3
        · rw [hspu, hspv, WithTop.coe_lt_coe] at h2; omega
      simp only [hi, ↓reduceIte, sign_eq_neg_of_ne hv's]; ring

private theorem bfzHalfContrib_sub_of_isExchangeable_gt {w : List (I ⊕ I)} {u : w.BfzVertex}
    {v : w.BfzExchangeable} (huv : u.color ≠ v.val.color)
    (hgt : v.val.wordPrefix.length < u.wordPrefix.length) :
    bfzHalfContrib w u v.val - bfzHalfContrib w v.val u =
      if v.val.IsInclinedPair u then -(u.sign : ℚ) else 0 := by
  obtain ⟨v', hv'⟩ := Option.ne_none_iff_exists'.mp
    ((BfzVertex.isExchangeable_iff_successor_ne_none v.val).mp v.property).2
  have hv'pos : 0 < v'.level := by
    obtain ⟨_, hl⟩ := BfzVertex.successor_eq_some_iff.mp hv'; omega
  have hupos : 0 < u.level := by
    by_contra hz
    have h0 := (u.wordPrefix_eq_nil_iff).mpr (Nat.eq_zero_of_le_zero (not_lt.mp hz))
    simp [h0] at hgt
  have hspv := BfzVertex.successorPrefixLength_of_successor_eq_some hv'
  have hneq1 : u.wordPrefix.length ≠ v'.wordPrefix.length := fun h ↦ huv <| by
    rw [← BfzVertex.eq_of_wordPrefix_length_eq hv'pos h.symm,
      ← (BfzVertex.successor_eq_some_iff.mp hv').1]
  have h1 : (if 0 < v.val.level ∧ u.wordPrefix.length < v.val.wordPrefix.length ∧
        WithTop.some v.val.wordPrefix.length < u.successorPrefixLength
      then (1 / 2 : ℚ) * (v.val.sign : ℚ) else 0) = 0 := by
    rw [ite_eq_right]; rintro ⟨_, h, _⟩; omega
  simp only [bfzHalfContrib, h1, zero_sub, hv', hupos, true_and, hgt, hspv, WithTop.coe_lt_coe]
  rcases lt_or_gt_of_ne hneq1 with hlt1 | hgt1
  · cases hu : u.successor with
    | none =>
      have htop := (BfzVertex.successorPrefixLength_eq_top_iff u).mpr
        ((BfzVertex.successor_eq_none_iff u).mp hu)
      simp only [hlt1, htop, WithTop.coe_lt_top, and_self, ↓reduceIte, sub_zero]
      rw [← bfzHalfContrib_sub_gt_lt_none hv' hgt hlt1 hu]; ring
    | some u' =>
      have hspu := BfzVertex.successorPrefixLength_of_successor_eq_some hu
      have huu' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hu
      simp only [hlt1, hspu, WithTop.coe_lt_coe, hgt.trans huu', true_and]
      exact bfzHalfContrib_sub_gt_lt_some huv hv' hgt hlt1 hu
  · have hni : ¬v.val.IsInclinedPair u := by
      rw [BfzVertex.isInclinedPair_iff]
      rintro ⟨_, ⟨h1', _⟩ | ⟨_, h2, _⟩⟩ <;> [rw [hspv, WithTop.coe_lt_coe] at h1'; rw [hspv] at h2]
      · omega
      · exact not_lt_of_gt h2 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hgt1.le)
          (BfzVertex.wordPrefix_length_lt_successorPrefixLength u))
    simp only [hni, ↓reduceIte, not_lt.mpr hgt1.le, false_and, ↓reduceIte]
    cases hu : u.successor with
    | none => simp
    | some u' =>
      have huu' := BfzVertex.wordPrefix_length_lt_of_successor_eq_some hu
      simp [show ¬(v.val.wordPrefix.length < u'.wordPrefix.length ∧
        u'.wordPrefix.length < v'.wordPrefix.length) from fun ⟨_, _⟩ ↦ by omega]

private theorem fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable_ne_color
    (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i)
    (hAs : ∀ i j, s i * A j i = s j * A i j) {u : w.BfzVertex} {v : w.BfzExchangeable}
    (huv : u.color ≠ v.val.color) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix u v.val = (w.bfzExchangeMatrix A u v : ℚ) := by
  rw [fullMatrix_bfzFrozenQuiver_apply_ne_color w A s hs hAs huv]
  have hne : u.wordPrefix.length ≠ v.val.wordPrefix.length := fun h ↦
    huv (by
      have heq := BfzVertex.eq_of_wordPrefix_length_eq v.property.level_pos h.symm
      rw [heq])
  have hns1 : u.successor ≠ some v.val := fun h ↦
    huv (BfzVertex.successor_eq_some_iff.mp h).1
  have hns2 : v.val.successor ≠ some u := fun h ↦
    huv (BfzVertex.successor_eq_some_iff.mp h).1.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [bfzHalfContrib_sub_of_isExchangeable_lt huv hlt,
      bfzExchangeMatrix_apply_of_lt w A u v hlt, ite_eq_right hns1]
    split_ifs <;> simp
  · rw [bfzHalfContrib_sub_of_isExchangeable_gt huv hgt,
      bfzExchangeMatrix_apply_of_gt w A u v hgt, ite_eq_right hns2]
    split_ifs <;> simp

/-- Every exchangeable column of `bfzFrozenQuiver` agrees with `w.bfzExchangeMatrix A`. -/
theorem fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable (w : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (u : w.BfzVertex) (v : w.BfzExchangeable) :
    (w.bfzFrozenQuiver A s hs hAs).fullMatrix u v.val = (w.bfzExchangeMatrix A u v : ℚ) := by
  by_cases huv : u.color = v.val.color
  · exact fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable_same_color w A s hs hAs huv
  · exact fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable_ne_color w A s hs hAs huv

/-- Every exchangeable vertex has integral row and column entries in `bfzFrozenQuiver`. -/
theorem isIntegralAt_bfzFrozenQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (v : w.BfzExchangeable) :
    (w.bfzFrozenQuiver A s hs hAs).IsIntegralAt v.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff]
  intro u
  refine ⟨?_, ⟨w.bfzExchangeMatrix A u v,
    (fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable w A s hs hAs u v).symm⟩⟩
  have hskew := (w.bfzFrozenQuiver A s hs hAs).weight_mul_fullMatrix v.val u
  simp only [weight_bfzFrozenQuiver] at hskew
  have hcol := fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable w A s hs hAs u v
  have hspos : (s v.val.color : ℚ) ≠ 0 := by exact_mod_cast (hs v.val.color).ne'
  by_cases huv : u.color = v.val.color
  · refine ⟨-w.bfzExchangeMatrix A u v, ?_⟩
    rw [huv, hcol] at hskew
    exact mul_left_cancel₀ hspos (by push_cast; linarith)
  · have hns1 : u.successor ≠ some v.val :=
      fun h ↦ huv (BfzVertex.successor_eq_some_iff.mp h).1
    have hns2 : v.val.successor ≠ some u :=
      fun h ↦ huv (BfzVertex.successor_eq_some_iff.mp h).1.symm
    obtain ⟨c, hc⟩ : ∃ c : ℤ, w.bfzExchangeMatrix A u v = c * A v.val.color u.color := by
      rcases lt_trichotomy u.wordPrefix.length v.val.wordPrefix.length with hlt | heq | hgt
      · rw [bfzExchangeMatrix_apply_of_lt w A u v hlt, ite_eq_right hns1]
        split_ifs
        · exact ⟨v.val.sign, rfl⟩
        · exact ⟨0, by simp⟩
      · exact (huv (by
          rw [← BfzVertex.eq_of_wordPrefix_length_eq v.property.level_pos heq.symm])).elim
      · rw [bfzExchangeMatrix_apply_of_gt w A u v hgt, ite_eq_right hns2]
        split_ifs
        · exact ⟨-u.sign, by ring⟩
        · exact ⟨0, by simp⟩
    refine ⟨-c * A u.color v.val.color, ?_⟩
    rw [hcol, hc] at hskew
    have hAsq : (s u.color : ℚ) * (A v.val.color u.color : ℚ) =
        (s v.val.color : ℚ) * (A u.color v.val.color : ℚ) := by
      exact_mod_cast hAs u.color v.val.color
    apply mul_left_cancel₀ hspos
    calc
      (s v.val.color : ℚ) * ((-c * A u.color v.val.color : ℤ) : ℚ)
        = -(c : ℚ) * ((s v.val.color : ℚ) * (A u.color v.val.color : ℚ)) := by push_cast; ring
      _ = -(c : ℚ) * ((s u.color : ℚ) * (A v.val.color u.color : ℚ)) := by rw [← hAsq]
      _ = (s v.val.color : ℚ) * (w.bfzFrozenQuiver A s hs hAs).fullMatrix v.val u := by
          rw [hskew]; push_cast; ring

/-- The BFZ weighted ice quiver `Q(w)` of a double word `w : List (I ⊕ I)`, obtained by
amalgamating the elementary quivers `J_∘(w[a])` and defrosting all internal vertices. -/
noncomputable def bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver w.bfzExchangeableEmb :=
  (w.bfzFrozenQuiver A s hs hAs).defrost
    Function.Embedding.ofIsEmpty w.bfzExchangeableEmb
    (fun k ↦ k.2.elim)
    (fun v _ ↦ by
      rw [bfzExchangeableEmb_apply]
      exact w.isIntegralAt_bfzFrozenQuiver A s hs hAs v)

@[simp]
theorem weight_bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hAs).weight = fun v ↦ s v.color := by
  rw [bfzQuiver, WeightedIceQuiver.weight_defrost, weight_bfzFrozenQuiver]

theorem fullMatrix_bfzQuiver (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hAs).fullMatrix = (w.bfzFrozenQuiver A s hs hAs).fullMatrix :=
  WeightedIceQuiver.fullMatrix_defrost _ _ _ _ _

theorem fullMatrix_bfzQuiver_eq_sum (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hAs).fullMatrix =
      ∑ a : Fin w.length,
        (bfzElementaryFullMatrix A w[a]).extendByZero
          (w.bfzLetterVertexEmb a) (w.bfzLetterVertexEmb a) := by
  rw [fullMatrix_bfzQuiver, fullMatrix_bfzFrozenQuiver]

/-- The extended exchange matrix of `Q(w)` equals `w.bfzExchangeMatrix A`. -/
@[simp]
theorem bfzQuiver_matrix (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hAs).matrix = w.bfzExchangeMatrix A := by
  ext u v
  apply Int.cast_injective (α := ℚ)
  rw [← WeightedIceQuiver.fullMatrix_apply_col, fullMatrix_bfzQuiver, bfzExchangeableEmb_apply]
  exact fullMatrix_bfzFrozenQuiver_apply_of_isExchangeable w A s hs hAs u v

@[simp]
theorem bfzQuiver_symmetrizer (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (v : w.BfzExchangeable) :
    (w.bfzQuiver A s hs hAs).symmetrizer v = s v.val.color := by
  rw [← WeightedIceQuiver.weight_row, weight_bfzQuiver, bfzExchangeableEmb_apply]

/-- The exchange matrix of `Q(w)` has full column rank over every nontrivial commutative ring. -/
theorem rank_map_bfzQuiver_matrix (w : List (I ⊕ I)) (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    {R : Type*} [CommRing R] [Nontrivial R] :
    ((w.bfzQuiver A s hs hAs).matrix.map (Int.castRingHom R)).rank =
      Fintype.card w.BfzExchangeable := by
  rw [bfzQuiver_matrix]
  exact rank_map_bfzExchangeMatrix w A

theorem fullMatrix_bfzQuiver_nil (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (([] : List (I ⊕ I)).bfzQuiver A s hs hAs).fullMatrix = 0 := by
  simp [fullMatrix_bfzQuiver_eq_sum]

theorem fullMatrix_bfzQuiver_singleton (A : Matrix I I ℤ) (s : I → ℤ)
    (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) (l : I ⊕ I) :
    (([l] : List (I ⊕ I)).bfzQuiver A s hs hAs).fullMatrix = bfzElementaryFullMatrix A l := by
  ext u v
  rw [fullMatrix_bfzQuiver_eq_sum, Matrix.sum_apply]
  let a₀ : Fin ([l] : List (I ⊕ I)).length := 0
  have h0 : ∀ b : Fin ([l] : List (I ⊕ I)).length, b = a₀ := fun b ↦
    Fin.ext (Nat.lt_one_iff.mp (by have hb := b.isLt; simp only [length_singleton] at hb; omega))
  rw [Finset.sum_eq_single a₀ (fun b _ hb ↦ (hb (h0 b)).elim)
    (fun h ↦ (h (Finset.mem_univ _)).elim)]
  have hl : ([l] : List (I ⊕ I))[a₀] = l := rfl
  let x : [([l] : List (I ⊕ I))[a₀]].BfzVertex :=
    ⟨u.color, u.level, by simpa [hl] using u.level_le⟩
  let y : [([l] : List (I ⊕ I))[a₀]].BfzVertex :=
    ⟨v.color, v.level, by simpa [hl] using v.level_le⟩
  have hx : ([l] : List (I ⊕ I)).bfzLetterVertexEmb a₀ x = u := by
    rw [bfzLetterVertexEmb_eq_iff]
    exact ⟨rfl, by simp [x, a₀, bfzColorCount_nil]⟩
  have hy : ([l] : List (I ⊕ I)).bfzLetterVertexEmb a₀ y = v := by
    rw [bfzLetterVertexEmb_eq_iff]
    exact ⟨rfl, by simp [y, a₀, bfzColorCount_nil]⟩
  conv_lhs => rw [← hx, ← hy, Matrix.extendByZero_apply]
  by_cases hu : u.color = Sum.elim id id l <;> by_cases hv : v.color = Sum.elim id id l
  · exact (bfzElementaryFullMatrix_apply_of_color_eq A ([l] : List (I ⊕ I))[a₀] hu hv).trans
      (bfzElementaryFullMatrix_apply_of_color_eq A l hu hv).symm
  · exact (bfzElementaryFullMatrix_apply_of_color_eq_ne A ([l] : List (I ⊕ I))[a₀] hu hv).trans
      (bfzElementaryFullMatrix_apply_of_color_eq_ne A l hu hv).symm
  · exact (bfzElementaryFullMatrix_apply_of_color_ne_eq A ([l] : List (I ⊕ I))[a₀] hu hv).trans
      (bfzElementaryFullMatrix_apply_of_color_ne_eq A l hu hv).symm
  · exact (bfzElementaryFullMatrix_apply_of_color_ne A ([l] : List (I ⊕ I))[a₀] hu hv).trans
      (bfzElementaryFullMatrix_apply_of_color_ne A l hu hv).symm

end List
