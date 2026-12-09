/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Occurrences
public import TauCeti.Algebra.Cluster.BFZ.Quiver.Elementary

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Field
import Mathlib.Tactic.Ring

/-!
# The BFZ double-word weighted ice quiver `Q(w)`

This module constructs the BFZ weighted ice quiver `List.bfzQuiver` (`Q(w)`) for a signed word
`w : List (Fin r × Bool)` by amalgamating the elementary all-frozen quivers
`TauCeti.bfzElementaryQuiver` along `List.bfzFactorEmb`, proving integrality at every
exchangeable vertex (`List.isIntegralAt_bfzFrozenQuiver`), and defrosting
`{k : Fin (r + w.length) // List.IsBfzExchangeable w k}`.

It also proves closed-form formulas for the matrix entries of `Q(w)`
(`List.matrix_bfzQuiver_same_color`, `List.two_mul_matrix_bfzQuiver_diff_color`, and
`List.matrix_bfzQuiver_diff_color`) and functoriality under simple-index permutations
(`List.reindex_bfzQuiver`). Its row and mutable-column index types match `List.bfzExchangeMatrix`
(`TauCeti.Algebra.Cluster.BFZ.ExchangeMatrix`), and its mutable columns are designed to agree
with `bfzExchangeMatrix`, though this module does not prove that identification.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §2.2
  (arXiv:math/0305434).
* V. V. Fock and A. B. Goncharov, *Cluster X-varieties, amalgamation, and Poisson–Lie groups*,
  in *Algebraic Geometry and Number Theory*, Progr. Math. 253, Birkhäuser (2006), §3.2
  (arXiv:math/0508408).
* A. Goncharov and L. Shen, *Quantum geometry of moduli spaces of local systems and
  representation theory*, §11.2.1 (arXiv:1904.10491).
* L. Shen and D. Weng, *Cluster structures on double Bott–Samelson cells*, Remark 3.6
  (arXiv:1904.07992).
-/

public section

namespace List

open TauCeti

section WordAmalgamation

variable {r : ℕ}

/-- The canonical embedding of exchangeable positions of `w` into `Fin (r + w.length)`. -/
abbrev bfzExchangeableEmb (w : List (Fin r × Bool)) :
    {k : Fin (r + w.length) // IsBfzExchangeable w k} ↪ Fin (r + w.length) :=
  Function.Embedding.subtype _

@[simp]
theorem bfzExchangeableEmb_apply (w : List (Fin r × Bool))
    (k : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    w.bfzExchangeableEmb k = k.val :=
  rfl

/-- Embedding of the `m`-th elementary quiver `Fin r ⊕ Unit` into `Fin (r + w.length)`.
Each colour `i` maps to its latest occurrence strictly before `m.natAdd r`, and `()` maps
to `m.natAdd r`. -/
@[expose] def bfzFactorEmb (w : List (Fin r × Bool)) (m : Fin w.length) :
    (Fin r ⊕ Unit) ↪ Fin (r + w.length) where
  toFun
    | .inl i => bfzLastOccurrenceBefore w i m
    | .inr () => m.natAdd r
  inj' := by
    rintro (a | ⟨⟩) (b | ⟨⟩) h
    · exact congrArg Sum.inl ((bfzLetter_bfzLastOccurrenceBefore_fst w a m).symm.trans
        ((congrArg (fun p ↦ (bfzLetter w p).1) h).trans
          (bfzLetter_bfzLastOccurrenceBefore_fst w b m)))
    · exact ((bfzLastOccurrenceBefore_lt w a m).ne h).elim
    · exact ((bfzLastOccurrenceBefore_lt w b m).ne h.symm).elim
    · rfl

@[simp]
theorem bfzFactorEmb_inl (w : List (Fin r × Bool)) (m : Fin w.length) (i : Fin r) :
    w.bfzFactorEmb m (.inl i) = bfzLastOccurrenceBefore w i m :=
  rfl

@[simp]
theorem bfzFactorEmb_inr (w : List (Fin r × Bool)) (m : Fin w.length) :
    w.bfzFactorEmb m (.inr ()) = m.natAdd r :=
  rfl

theorem bfzLetter_bfzFactorEmb_inl_fst (w : List (Fin r × Bool)) (m : Fin w.length) (i : Fin r) :
    (bfzLetter w (w.bfzFactorEmb m (.inl i))).1 = i :=
  bfzLetter_bfzLastOccurrenceBefore_fst w i m

theorem bfzLetter_bfzFactorEmb_inr (w : List (Fin r × Bool)) (m : Fin w.length) :
    bfzLetter w (w.bfzFactorEmb m (.inr ())) = w[(m : ℕ)] := by
  simp [List.get_eq_getElem]

theorem bfzFactorEmb_inl_ne_inr (w : List (Fin r × Bool)) (m : Fin w.length) (i : Fin r) :
    w.bfzFactorEmb m (.inl i) ≠ w.bfzFactorEmb m (.inr ()) :=
  (w.bfzFactorEmb m).injective.ne Sum.inl_ne_inr

theorem bfzFactorEmb_inl_eq_iff (w : List (Fin r × Bool)) (m : Fin w.length) (i : Fin r)
    (u : Fin (r + w.length)) :
    w.bfzFactorEmb m (.inl i) = u ↔
      (bfzLetter w u).1 = i ∧ u < m.natAdd r ∧
        (m.natAdd r : WithTop (Fin (r + w.length))) ≤ bfzSuccessor w u :=
  bfzLastOccurrenceBefore_eq_iff w i m u

theorem bfzFactorEmb_inr_eq_iff (w : List (Fin r × Bool)) (m : Fin w.length)
    (u : Fin (r + w.length)) :
    w.bfzFactorEmb m (.inr ()) = u ↔ u = m.natAdd r := by
  simp [eq_comm]

/-- The all-frozen amalgamated weighted ice quiver of a double word `w`. -/
noncomputable def bfzFrozenQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver (Function.Embedding.ofIsEmpty : Empty ↪ Fin (r + w.length)) :=
  WeightedIceQuiver.reindex
    (Equiv.refl (Fin (r + w.length))) (Equiv.equivEmpty (Σ _ : Fin w.length, Empty))
    (fun k ↦ k.2.elim)
    (WeightedIceQuiver.amalgamate (fun _ ↦ Function.Embedding.ofIsEmpty) w.bfzFactorEmb
      (fun _ _ _ k ↦ k.elim) (fun m ↦ bfzElementaryQuiver A s hs hA w[(m : ℕ)])
      (fun u ↦ s (bfzLetter w u).1) (fun u ↦ hs (bfzLetter w u).1) (fun m x ↦ by
        rcases x with i | ⟨⟨⟩⟩ <;> simp))

@[simp]
theorem weight_bfzFrozenQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (u : Fin (r + w.length)) :
    (w.bfzFrozenQuiver A s hs hA).weight u = s (bfzLetter w u).1 := by
  simp [bfzFrozenQuiver]

theorem fullMatrix_bfzFrozenQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix =
      ∑ m : Fin w.length,
        (bfzElementaryMatrix A w[(m : ℕ)]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) := by
  simp [bfzFrozenQuiver, WeightedIceQuiver.fullMatrix_amalgamate]

end WordAmalgamation

section ClosedFormAndDefrost

variable {r : ℕ}

private theorem two_dvd_add_of_pm_one {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (2 : ℤ) ∣ a + b := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem two_dvd_bfzCross_aux {α : Type*} [LinearOrder α] {L H x y : α}
    (hLH : L < H) (hxy : x < y) (hLx : L ≠ x) (hHy : H ≠ y)
    {s₁ s₂ s₃ s₄ : ℤ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (hs₃ : s₃ = 1 ∨ s₃ = -1) (hs₄ : s₄ = 1 ∨ s₄ = -1) :
    (2 : ℤ) ∣ (if L < x ∧ x < H then s₁ else 0) + (if L < y ∧ y < H then s₂ else 0) +
      (if x < L ∧ L < y then s₃ else 0) + (if x < H ∧ H < y then s₄ else 0) := by
  by_cases h1 : L < x ∧ x < H <;> by_cases h2 : L < y ∧ y < H <;>
    by_cases h3 : x < L ∧ L < y <;> by_cases h4 : x < H ∧ H < y
  · exact (lt_asymm h1.1 h3.1).elim
  · exact (lt_asymm h1.1 h3.1).elim
  · exact (lt_asymm h2.2 h4.2).elim
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right h3, ite_eq_right h4, add_zero, add_zero]
    exact two_dvd_add_of_pm_one hs₁ hs₂
  · exact (lt_asymm h1.1 h3.1).elim
  · exact (lt_asymm h1.1 h3.1).elim
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4, add_zero, add_zero]
    exact two_dvd_add_of_pm_one hs₁ hs₄
  · have hhy : H ≤ y := not_lt.mp fun h ↦ h2 ⟨h1.1.trans hxy, h⟩
    exact (h4 ⟨h1.2, lt_of_le_of_ne hhy hHy⟩).elim
  · exact (lt_asymm h2.2 h4.2).elim
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4, zero_add, add_zero]
    exact two_dvd_add_of_pm_one hs₂ hs₃
  · exact (lt_asymm h2.2 h4.2).elim
  · exact (h3 ⟨lt_of_le_of_ne (not_lt.mp fun h ↦ h1 ⟨h, hxy.trans h2.2⟩) hLx.symm, h2.1⟩).elim
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left h4, zero_add, zero_add]
    exact two_dvd_add_of_pm_one hs₃ hs₄
  · have hhy : H ≤ y := not_lt.mp fun h ↦ h2 ⟨h3.2, h⟩
    exact (h4 ⟨h3.1.trans hLH, lt_of_le_of_ne hhy hHy⟩).elim
  · have hxL : x ≤ L := not_lt.mp fun h ↦ h1 ⟨h, h4.1⟩
    exact (h3 ⟨lt_of_le_of_ne hxL hLx.symm, hLH.trans h4.2⟩).elim
  · simp [h1, h2, h3, h4]

/-- The signed crossing count between vertex `u` and exchangeable vertex `v` of distinct
colours in the BFZ double word `w`. It counts, with signs, which interval endpoints of `v`
lie in the open successor interval of `u` and which endpoints of `u` lie in that of `v`. -/
def bfzCrossNum (w : List (Fin r × Bool)) (u : Fin (r + w.length))
    (v : {k : Fin (r + w.length) // IsBfzExchangeable w k}) : ℤ :=
  let vNext : Fin (r + w.length) :=
    (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
  let s₁ : ℤ := if (bfzLetter w v.val).2 then 1 else -1
  let s₂ : ℤ := -(if (bfzLetter w vNext).2 then 1 else -1)
  let t₁ : ℤ := if (u : WithTop (Fin (r + w.length))) < v.val ∧
      (v.val : WithTop (Fin (r + w.length))) < bfzSuccessor w u then s₁ else 0
  let t₂ : ℤ := if (u : WithTop (Fin (r + w.length))) < vNext ∧
      (vNext : WithTop (Fin (r + w.length))) < bfzSuccessor w u then s₂ else 0
  let t₃ : ℤ := if v.val < u ∧ u < vNext then
      -(if (bfzLetter w u).2 then 1 else -1) else 0
  let t₄ : ℤ := if h : bfzSuccessor w u = ⊤ then 0 else
      let uNext : Fin (r + w.length) := (bfzSuccessor w u).untop h
      if v.val < uNext ∧ uNext < vNext then
        (if (bfzLetter w uNext).2 then 1 else -1)
      else 0
  t₁ + t₂ + t₃ + t₄

/-- Explicit defining formula for `List.bfzCrossNum`. -/
theorem bfzCrossNum_def (w : List (Fin r × Bool)) (u : Fin (r + w.length))
    (v : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    bfzCrossNum w u v =
      let vNext : Fin (r + w.length) :=
        (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
      let s₁ : ℤ := if (bfzLetter w v.val).2 then 1 else -1
      let s₂ : ℤ := -(if (bfzLetter w vNext).2 then 1 else -1)
      let t₁ : ℤ := if (u : WithTop (Fin (r + w.length))) < v.val ∧
          (v.val : WithTop (Fin (r + w.length))) < bfzSuccessor w u then s₁ else 0
      let t₂ : ℤ := if (u : WithTop (Fin (r + w.length))) < vNext ∧
          (vNext : WithTop (Fin (r + w.length))) < bfzSuccessor w u then s₂ else 0
      let t₃ : ℤ := if v.val < u ∧ u < vNext then
          -(if (bfzLetter w u).2 then 1 else -1) else 0
      let t₄ : ℤ := if h : bfzSuccessor w u = ⊤ then 0 else
          let uNext : Fin (r + w.length) := (bfzSuccessor w u).untop h
          if v.val < uNext ∧ uNext < vNext then
            (if (bfzLetter w uNext).2 then 1 else -1)
          else 0
      t₁ + t₂ + t₃ + t₄ := by
  unfold bfzCrossNum
  dsimp only

private theorem bfzSuccessor_ne_of_color_ne (w : List (Fin r × Bool))
    {a b : Fin (r + w.length)} (hcol : (bfzLetter w a).1 ≠ (bfzLetter w b).1)
    {c : Fin (r + w.length)} (hc : bfzSuccessor w a = c) : c ≠ b := by
  intro heq
  subst heq
  exact hcol (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hc).2.symm

private theorem bfzSuccessor_ne_bfzSuccessor_of_color_ne (w : List (Fin r × Bool))
    {u v : Fin (r + w.length)} (huv : (bfzLetter w u).1 ≠ (bfzLetter w v).1)
    {vNext : Fin (r + w.length)} (hv : bfzSuccessor w v = vNext) :
    bfzSuccessor w u ≠ vNext := by
  intro h
  have h1 := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w h).2
  have h2 := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hv).2
  exact huv (h1.symm.trans h2)

/-- For vertices of distinct colours, `bfzCrossNum w u v` is always even. -/
theorem two_dvd_bfzCrossNum (w : List (Fin r × Bool)) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (2 : ℤ) ∣ bfzCrossNum w u v := by
  rw [bfzCrossNum_def]
  dsimp only
  set vNext : Fin (r + w.length) :=
    (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
  have hvSucc : bfzSuccessor w v.val = vNext :=
    (WithTop.coe_untop _ (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)).symm
  have hxy : (v.val : WithTop (Fin (r + w.length))) < vNext :=
    WithTop.coe_lt_coe.mpr (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hvSucc).1
  have hLH : (u : WithTop (Fin (r + w.length))) < bfzSuccessor w u := by
    cases hsu : bfzSuccessor w u with
    | top => exact WithTop.coe_lt_top u
    | coe uNext =>
      exact WithTop.coe_lt_coe.mpr (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu).1
  have hLx : (u : WithTop (Fin (r + w.length))) ≠ v.val :=
    fun h ↦ huv (congrArg (fun p ↦ (bfzLetter w p).1) (WithTop.coe_injective h))
  have hHy : bfzSuccessor w u ≠ vNext := bfzSuccessor_ne_bfzSuccessor_of_color_ne w huv hvSucc
  set s₁ : ℤ := if (bfzLetter w v.val).2 then 1 else -1
  set s₂ : ℤ := -(if (bfzLetter w vNext).2 then 1 else -1)
  set s₃ : ℤ := -(if (bfzLetter w u).2 then 1 else -1)
  set s₄ : ℤ := if h : bfzSuccessor w u = ⊤ then 1 else
      if (bfzLetter w ((bfzSuccessor w u).untop h)).2 then 1 else -1
  have hs : (s₁ = 1 ∨ s₁ = -1) ∧ (s₂ = 1 ∨ s₂ = -1) ∧ (s₃ = 1 ∨ s₃ = -1) ∧
      (s₄ = 1 ∨ s₄ = -1) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [s₁, s₂, s₃, s₄] <;> split_ifs <;> simp
  have hdvd := two_dvd_bfzCross_aux hLH hxy hLx hHy hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have ht₃ : (if v.val < u ∧ u < vNext then s₃ else 0) =
      if (v.val : WithTop (Fin (r + w.length))) < u ∧
          (u : WithTop (Fin (r + w.length))) < vNext then s₃ else 0 := by
    simp only [WithTop.coe_lt_coe]
  have ht₄ : (if h : bfzSuccessor w u = ⊤ then (0 : ℤ) else
        if v.val < (bfzSuccessor w u).untop h ∧ (bfzSuccessor w u).untop h < vNext then
          (if (bfzLetter w ((bfzSuccessor w u).untop h)).2 then 1 else -1) else 0) =
      if (v.val : WithTop (Fin (r + w.length))) < bfzSuccessor w u ∧
          bfzSuccessor w u < vNext then s₄ else 0 := by
    by_cases hsu : bfzSuccessor w u = ⊤
    · simp [hsu, not_lt_of_gt (WithTop.coe_lt_top vNext)]
    · have hcoe : bfzSuccessor w u = (bfzSuccessor w u).untop hsu :=
        (WithTop.coe_untop _ hsu).symm
      rw [dite_eq_right hsu]
      conv_rhs => rw [hcoe]
      simp [s₄, hsu]
  rw [ht₃, ht₄]
  exact hdvd

private theorem fullMatrix_bfzFrozenQuiver_summand_same_color (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) {u v : Fin (r + w.length)}
    (hc : (bfzLetter w u).1 = (bfzLetter w v).1) (m : Fin w.length) :
    (bfzElementaryMatrix A w[(m : ℕ)]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) u v =
      if w[(m : ℕ)].1 = (bfzLetter w v).1 ∧ w.bfzFactorEmb m (.inr ()) = v ∧
          w.bfzFactorEmb m (.inl (bfzLetter w v).1) = u then
        (if w[(m : ℕ)].2 then 1 else -1 : ℚ)
      else if w[(m : ℕ)].1 = (bfzLetter w v).1 ∧ w.bfzFactorEmb m (.inl (bfzLetter w v).1) = v ∧
          w.bfzFactorEmb m (.inr ()) = u then
        -(if w[(m : ℕ)].2 then 1 else -1 : ℚ)
      else 0 := by
  by_cases hu : u ∈ Set.range (w.bfzFactorEmb m)
  · obtain ⟨u₀, hu₀⟩ := hu
    by_cases hv : v ∈ Set.range (w.bfzFactorEmb m)
    · obtain ⟨v₀, hv₀⟩ := hv
      rw [← hu₀, ← hv₀, Matrix.extendByZero_apply]
      rcases u₀ with a | ⟨⟨⟩⟩ <;> rcases v₀ with b | ⟨⟨⟩⟩
      · have ha : a = (bfzLetter w v).1 := by
          rw [← hu₀, bfzLetter_bfzFactorEmb_inl_fst] at hc; exact hc
        have hb : b = (bfzLetter w v).1 := by
          rw [← hv₀, bfzLetter_bfzFactorEmb_inl_fst]
        subst ha hb
        by_cases hm : w[(m : ℕ)].1 = (bfzLetter w v).1
        · rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w v).1)
              (.inl (bfzLetter w v).1) = 0 by
              rw [← hm, bfzElementaryMatrix_inl_self_inl_self]]
          simp only [(w.bfzFactorEmb_inl_ne_inr m _).symm, and_false, false_and, ↓reduceIte]
        · rw [bfzElementaryMatrix_inl_inl_of_ne A w[(m : ℕ)] (Ne.symm hm) (Ne.symm hm)]
          simp only [(w.bfzFactorEmb_inl_ne_inr m _).symm, and_false, false_and, ↓reduceIte]
      · have ha : a = (bfzLetter w v).1 := by
          rw [← hu₀, bfzLetter_bfzFactorEmb_inl_fst] at hc; exact hc
        have hm : w[(m : ℕ)].1 = (bfzLetter w v).1 := by
          have := congrArg (fun p ↦ (bfzLetter w p).1) hv₀
          simpa using this
        subst ha
        rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w v).1) (.inr ()) =
              if w[(m : ℕ)].2 then 1 else -1 by
            rw [← hm, bfzElementaryMatrix_inl_self_inr]]
        simp only [hm, hu₀, hv₀, and_self, ↓reduceIte]
      · have hb : b = (bfzLetter w v).1 := by
          rw [← hv₀, bfzLetter_bfzFactorEmb_inl_fst]
        have hm : w[(m : ℕ)].1 = (bfzLetter w v).1 := by
          have := congrArg (fun p ↦ (bfzLetter w p).1) hu₀
          simpa [hc] using this
        subst hb
        rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inr ()) (.inl (bfzLetter w v).1) =
              -(if w[(m : ℕ)].2 then 1 else -1 : ℚ) by
            rw [← hm, bfzElementaryMatrix_inr_inl_self]]
        have huv_ne : u ≠ v := hu₀ ▸ hv₀ ▸ (w.bfzFactorEmb_inl_ne_inr m _).symm
        simp only [hm, hv₀, hu₀, huv_ne, and_self, false_and, and_false, ↓reduceIte]
      · rw [bfzElementaryMatrix_inr_inr]
        simp only [w.bfzFactorEmb_inl_ne_inr, false_and, and_false, ↓reduceIte]
    · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv]
      have h1 : w.bfzFactorEmb m (.inr ()) ≠ v := fun h ↦ hv ⟨.inr (), h⟩
      have h2 : w.bfzFactorEmb m (.inl (bfzLetter w v).1) ≠ v := fun h ↦ hv ⟨.inl _, h⟩
      simp only [h1, h2, and_false, false_and, ↓reduceIte]
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu]
    have h1 : w.bfzFactorEmb m (.inl (bfzLetter w v).1) ≠ u := fun h ↦ hu ⟨.inl _, h⟩
    have h2 : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ hu ⟨.inr (), h⟩
    simp only [h1, h2, and_false, ↓reduceIte]

private theorem fullMatrix_bfzFrozenQuiver_same_color_succ (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (hc : (bfzLetter w u).1 = (bfzLetter w v.val).1)
    (hsucc : bfzSuccessor w u = v.val) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      (if (bfzLetter w v.val).2 then 1 else -1 : ℚ) := by
  have hv_ge : r ≤ (v.val : ℕ) := ((isBfzExchangeable_iff w v.val).mp v.property).1
  let m₀ : Fin w.length := ⟨(v.val : ℕ) - r, by omega⟩
  have hm₀_eq : m₀.natAdd r = v.val := Fin.ext (by dsimp [m₀]; omega)
  have hm₀_get : w[(m₀ : ℕ)] = bfzLetter w v.val := by
    have h := bfzLetter_natAdd w m₀
    rw [hm₀_eq, List.get_eq_getElem] at h
    exact h.symm
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  rw [Finset.sum_eq_single m₀]
  · have hu_eq : w.bfzFactorEmb m₀ (.inl (bfzLetter w v.val).1) = u := by
      rw [bfzFactorEmb_inl_eq_iff, hm₀_eq]
      exact ⟨hc, (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsucc).1, by rw [hsucc]⟩
    have hv_eq : w.bfzFactorEmb m₀ (.inr ()) = v.val := hm₀_eq
    simp only [hv_eq, hu_eq, and_self, ↓reduceIte, hm₀_get]
  · intro m _ hm
    have hne1 : w.bfzFactorEmb m (.inr ()) ≠ v.val := fun h ↦ by
      rw [bfzFactorEmb_inr, ← hm₀_eq] at h
      exact hm (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hne2 : ¬ (w[(m : ℕ)].1 = (bfzLetter w v.val).1 ∧
        w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) = v.val ∧
        w.bfzFactorEmb m (.inr ()) = u) := by
      rintro ⟨_, hv_in, hu_in⟩
      rw [bfzFactorEmb_inl_eq_iff] at hv_in
      rw [bfzFactorEmb_inr_eq_iff] at hu_in
      have hlt := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsucc).1
      omega
    simp only [hne1, hne2, false_and, and_false, ↓reduceIte]
  · simp

private theorem fullMatrix_bfzFrozenQuiver_same_color_pred (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (hc : (bfzLetter w u).1 = (bfzLetter w v.val).1)
    (hpred : bfzSuccessor w v.val = u) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      -(if (bfzLetter w u).2 then 1 else -1 : ℚ) := by
  have hlt := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hpred).1
  have hu_ge : r ≤ (u : ℕ) :=
    le_trans ((isBfzExchangeable_iff w v.val).mp v.property).1 (le_of_lt hlt)
  let m₀ : Fin w.length := ⟨(u : ℕ) - r, by omega⟩
  have hm₀_eq : m₀.natAdd r = u := Fin.ext (by dsimp [m₀]; omega)
  have hm₀_get : w[(m₀ : ℕ)] = bfzLetter w u := by
    have h := bfzLetter_natAdd w m₀
    rw [hm₀_eq, List.get_eq_getElem] at h
    exact h.symm
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  rw [Finset.sum_eq_single m₀]
  · have hv_eq : w.bfzFactorEmb m₀ (.inl (bfzLetter w v.val).1) = v.val := by
      rw [bfzFactorEmb_inl_eq_iff, hm₀_eq]
      exact ⟨rfl, hlt, by rw [hpred]⟩
    have hu_eq : w.bfzFactorEmb m₀ (.inr ()) = u := hm₀_eq
    have huv_ne : u ≠ v.val := hlt.ne'
    simp only [hv_eq, hu_eq, huv_ne, hc, and_false, false_and, ↓reduceIte, and_self, hm₀_get]
  · intro m _ hm
    have hne1 : ¬ (w[(m : ℕ)].1 = (bfzLetter w v.val).1 ∧
        w.bfzFactorEmb m (.inr ()) = v.val ∧
        w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) = u) := by
      rintro ⟨_, hv_in, hu_in⟩
      rw [bfzFactorEmb_inr_eq_iff] at hv_in
      rw [bfzFactorEmb_inl_eq_iff] at hu_in
      omega
    have hne2 : ¬ (w[(m : ℕ)].1 = (bfzLetter w v.val).1 ∧
        w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) = v.val ∧
        w.bfzFactorEmb m (.inr ()) = u) := by
      rintro ⟨_, _, hu_in⟩
      rw [bfzFactorEmb_inr, ← hm₀_eq] at hu_in
      exact hm (Fin.ext (by have := congrArg Fin.val hu_in; dsimp at this; omega))
    simp only [hne1, hne2, ↓reduceIte]
  · simp

private theorem fullMatrix_bfzFrozenQuiver_same_color_other (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (hc : (bfzLetter w u).1 = (bfzLetter w v.val).1)
    (h1 : bfzSuccessor w u ≠ v.val) (h2 : bfzSuccessor w v.val ≠ u) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val = 0 := by
  rw [fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_same_color w A hc]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne1 : ¬ (w[(m : ℕ)].1 = (bfzLetter w v.val).1 ∧ w.bfzFactorEmb m (.inr ()) = v.val ∧
      w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) = u) := by
    rintro ⟨hmc, hv_in, hu_in⟩
    rw [bfzFactorEmb_inr_eq_iff] at hv_in
    rw [bfzFactorEmb_inl] at hu_in
    have hsucc : bfzSuccessor w u = m.natAdd r :=
      bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq w m
        (by rw [List.get_eq_getElem]; exact hmc.trans hc.symm) (hc.symm ▸ hu_in)
    exact h1 (hsucc.trans (congrArg WithTop.some hv_in.symm))
  have hne2 : ¬ (w[(m : ℕ)].1 = (bfzLetter w v.val).1 ∧
      w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) = v.val ∧
      w.bfzFactorEmb m (.inr ()) = u) := by
    rintro ⟨hmc, hv_in, hu_in⟩
    rw [bfzFactorEmb_inr_eq_iff] at hu_in
    rw [bfzFactorEmb_inl] at hv_in
    have hsucc : bfzSuccessor w v.val = m.natAdd r :=
      bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq w m
        (by rw [List.get_eq_getElem]; exact hmc) hv_in
    exact h2 (hsucc.trans (congrArg WithTop.some hu_in.symm))
  simp only [hne1, hne2, ↓reduceIte]

private theorem fullMatrix_bfzFrozenQuiver_same_color (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (hc : (bfzLetter w u).1 = (bfzLetter w v.val).1) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      if bfzSuccessor w u = v.val then
        (if (bfzLetter w v.val).2 then 1 else -1 : ℚ)
      else if bfzSuccessor w v.val = u then
        -(if (bfzLetter w u).2 then 1 else -1 : ℚ)
      else 0 := by
  by_cases h1 : bfzSuccessor w u = v.val
  · rw [ite_eq_left h1]
    exact fullMatrix_bfzFrozenQuiver_same_color_succ w A s hs hA hc h1
  · by_cases h2 : bfzSuccessor w v.val = u
    · rw [ite_eq_right h1, ite_eq_left h2]
      exact fullMatrix_bfzFrozenQuiver_same_color_pred w A s hs hA hc h2
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact fullMatrix_bfzFrozenQuiver_same_color_other w A s hs hA hc h1 h2

private noncomputable def bfzDiffSummandV (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin (r + w.length)) (m : Fin w.length) : ℚ :=
  if w[(m : ℕ)].1 = (bfzLetter w v).1 then
    if w.bfzFactorEmb m (.inl (bfzLetter w u).1) = u ∧ w.bfzFactorEmb m (.inr ()) = v then
      ((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1
    else if w.bfzFactorEmb m (.inl (bfzLetter w u).1) = u ∧
        w.bfzFactorEmb m (.inl (bfzLetter w v).1) = v then
      -((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1
    else 0
  else 0

private noncomputable def bfzDiffSummandULo (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin (r + w.length)) (m : Fin w.length) : ℚ :=
  if w[(m : ℕ)].1 = (bfzLetter w u).1 then
    if w.bfzFactorEmb m (.inr ()) = u ∧ w.bfzFactorEmb m (.inl (bfzLetter w v).1) = v then
      -((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1
    else 0
  else 0

private noncomputable def bfzDiffSummandUHi (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (u v : Fin (r + w.length)) (m : Fin w.length) : ℚ :=
  if w[(m : ℕ)].1 = (bfzLetter w u).1 then
    if w.bfzFactorEmb m (.inl (bfzLetter w u).1) = u ∧
        w.bfzFactorEmb m (.inl (bfzLetter w v).1) = v then
      ((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1
    else 0
  else 0

private theorem bfzDiffSummand_inl_inl (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {u v : Fin (r + w.length)} (huv : (bfzLetter w u).1 ≠ (bfzLetter w v).1)
    (m : Fin w.length) (hu₀ : w.bfzFactorEmb m (.inl (bfzLetter w u).1) = u)
    (hv₀ : w.bfzFactorEmb m (.inl (bfzLetter w v).1) = v) :
    bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w u).1) (.inl (bfzLetter w v).1) =
      bfzDiffSummandV w A u v m + bfzDiffSummandULo w A u v m + bfzDiffSummandUHi w A u v m := by
  have hv_inr : w.bfzFactorEmb m (.inr ()) ≠ v := hv₀ ▸ (w.bfzFactorEmb_inl_ne_inr m _).symm
  have hu_inr : w.bfzFactorEmb m (.inr ()) ≠ u := hu₀ ▸ (w.bfzFactorEmb_inl_ne_inr m _).symm
  by_cases hmv : w[(m : ℕ)].1 = (bfzLetter w v).1
  · rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w u).1) (.inl (bfzLetter w v).1) =
          -((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1 by
        rw [← hmv, bfzElementaryMatrix_inl_inl_self_of_ne A w[(m : ℕ)] (hmv.symm ▸ huv)]]
    simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, hmv, huv.symm, hu₀, hv₀,
      hv_inr, and_false, ↓reduceIte, and_self, add_zero]
  · by_cases hmu : w[(m : ℕ)].1 = (bfzLetter w u).1
    · rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w u).1)
            (.inl (bfzLetter w v).1) =
            ((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1 by
          rw [← hmu, bfzElementaryMatrix_inl_self_inl_of_ne A w[(m : ℕ)] (hmu.symm ▸ huv.symm)]]
      simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, hmu, huv, hu₀, hv₀,
        hu_inr, false_and, ↓reduceIte, and_self, zero_add]
    · rw [bfzElementaryMatrix_inl_inl_of_ne A w[(m : ℕ)] (Ne.symm hmu) (Ne.symm hmv)]
      simp [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, hmv, hmu]

private theorem fullMatrix_bfzFrozenQuiver_summand_diff_color (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) {u v : Fin (r + w.length)}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v).1) (m : Fin w.length) :
    (bfzElementaryMatrix A w[(m : ℕ)]).extendByZero (w.bfzFactorEmb m) (w.bfzFactorEmb m) u v =
      bfzDiffSummandV w A u v m + bfzDiffSummandULo w A u v m + bfzDiffSummandUHi w A u v m := by
  by_cases hu : u ∈ Set.range (w.bfzFactorEmb m)
  · obtain ⟨u₀, hu₀⟩ := hu
    by_cases hv : v ∈ Set.range (w.bfzFactorEmb m)
    · obtain ⟨v₀, hv₀⟩ := hv
      rw [← hu₀, ← hv₀, Matrix.extendByZero_apply]
      rcases u₀ with a | ⟨⟨⟩⟩ <;> rcases v₀ with b | ⟨⟨⟩⟩
      · have ha : a = (bfzLetter w u).1 := by rw [← hu₀, bfzLetter_bfzFactorEmb_inl_fst]
        have hb : b = (bfzLetter w v).1 := by rw [← hv₀, bfzLetter_bfzFactorEmb_inl_fst]
        subst ha hb
        rw [hu₀, hv₀]
        exact bfzDiffSummand_inl_inl w A huv m hu₀ hv₀
      · have ha : a = (bfzLetter w u).1 := by rw [← hu₀, bfzLetter_bfzFactorEmb_inl_fst]
        have hmv : w[(m : ℕ)].1 = (bfzLetter w v).1 := by
          have := congrArg (fun p ↦ (bfzLetter w p).1) hv₀; simpa using this
        subst ha
        rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inl (bfzLetter w u).1) (.inr ()) =
              ((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) * A (bfzLetter w v).1 (bfzLetter w u).1 by
            rw [← hmv, bfzElementaryMatrix_inl_inr_of_ne A w[(m : ℕ)] (hmv.symm ▸ huv)]]
        simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, hmv, huv.symm, hu₀, hv₀,
          and_self, ↓reduceIte, add_zero]
      · have hb : b = (bfzLetter w v).1 := by rw [← hv₀, bfzLetter_bfzFactorEmb_inl_fst]
        have hmu : w[(m : ℕ)].1 = (bfzLetter w u).1 := by
          have := congrArg (fun p ↦ (bfzLetter w p).1) hu₀; simpa using this
        subst hb
        rw [show bfzElementaryMatrix A w[(m : ℕ)] (.inr ()) (.inl (bfzLetter w v).1) =
              -((if w[(m : ℕ)].2 then 1 else -1 : ℚ) / 2) *
                A (bfzLetter w v).1 (bfzLetter w u).1 by
            rw [← hmu, bfzElementaryMatrix_inr_inl_of_ne A w[(m : ℕ)] (hmu.symm ▸ huv.symm)]]
        have hu_nl : w.bfzFactorEmb m (.inl (bfzLetter w u).1) ≠ u :=
          (hu₀ ▸ (w.bfzFactorEmb_inl_ne_inr m _).symm).symm
        simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, hmu, huv, hu₀, hv₀,
          hu_nl, and_self, false_and, ↓reduceIte, zero_add, add_zero]
      · exact (huv (by rw [← hu₀, ← hv₀])).elim
    · rw [Matrix.extendByZero_apply_of_notMem_range_right _ _ _ _ hv]
      have h1 : w.bfzFactorEmb m (.inr ()) ≠ v := fun h ↦ hv ⟨.inr (), h⟩
      have h2 : w.bfzFactorEmb m (.inl (bfzLetter w v).1) ≠ v := fun h ↦ hv ⟨.inl _, h⟩
      simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, h1, h2, and_false,
        ↓reduceIte, ite_self, add_zero]
  · rw [Matrix.extendByZero_apply_of_notMem_range_left _ _ _ hu]
    have h1 : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ hu ⟨.inr (), h⟩
    have h2 : w.bfzFactorEmb m (.inl (bfzLetter w u).1) ≠ u := fun h ↦ hu ⟨.inl _, h⟩
    simp only [bfzDiffSummandV, bfzDiffSummandULo, bfzDiffSummandUHi, h1, h2, false_and,
      ↓reduceIte, ite_self, add_zero]

private theorem bfzFactorEmb_inl_eq_u_iff_of_color_ne (w : List (Fin r × Bool))
    {u : Fin (r + w.length)} {m : Fin w.length}
    (hmc : (bfzLetter w u).1 ≠ w[(m : ℕ)].1) :
    w.bfzFactorEmb m (.inl (bfzLetter w u).1) = u ↔
      (u : WithTop (Fin (r + w.length))) < m.natAdd r ∧
        (m.natAdd r : WithTop (Fin (r + w.length))) < bfzSuccessor w u := by
  rw [bfzFactorEmb_inl_eq_iff]
  refine ⟨fun ⟨_, hum, hms⟩ ↦ ⟨WithTop.coe_lt_coe.mpr hum, ?_⟩, fun ⟨hum, hms⟩ ↦
    ⟨rfl, WithTop.coe_lt_coe.mp hum, hms.le⟩⟩
  refine lt_of_le_of_ne hms fun h ↦ hmc ?_
  have hcol := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w h.symm).2
  simpa [bfzLetter_natAdd, List.get_eq_getElem] using hcol.symm

private theorem sum_bfzDiffSummandV_rest (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (u : Fin (r + w.length)) (v : {k : Fin (r + w.length) // IsBfzExchangeable w k})
    (mLo mHi : Fin w.length) (hmLo : mLo.natAdd r = v.val)
    (hmHi : mHi.natAdd r = (bfzSuccessor w v.val).untop
      (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)) :
    (∑ m ∈ (Finset.univ.erase mLo).erase mHi, bfzDiffSummandV w A u v.val m) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm1 : m ≠ mLo := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
  have hm2 : m ≠ mHi := (Finset.mem_erase.mp hm).1
  by_cases hmc : w[(m : ℕ)].1 = (bfzLetter w v.val).1
  · have hv1 : w.bfzFactorEmb m (.inr ()) ≠ v.val := fun h ↦ by
      rw [bfzFactorEmb_inr, ← hmLo] at h
      exact hm1 (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hv2 : w.bfzFactorEmb m (.inl (bfzLetter w v.val).1) ≠ v.val := fun h ↦ by
      rw [bfzFactorEmb_inl] at h
      have hsucc := bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq w m
        (by rw [List.get_eq_getElem]; exact hmc) h
      have hsucc' : bfzSuccessor w v.val = mHi.natAdd r :=
        (WithTop.coe_untop _ (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)).symm.trans
          (congrArg WithTop.some hmHi.symm)
      have heq : m.natAdd r = mHi.natAdd r := WithTop.coe_injective (hsucc.symm.trans hsucc')
      exact hm2 (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
    simp only [bfzDiffSummandV, hv1, hv2, and_false, ↓reduceIte, ite_self]
  · simp [bfzDiffSummandV, hmc]

private theorem sum_bfzDiffSummandV (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {u : Fin (r + w.length)} {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (∑ m : Fin w.length, bfzDiffSummandV w A u v.val m) =
      ((let vNext : Fin (r + w.length) :=
          (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
        (if (u : WithTop (Fin (r + w.length))) < v.val ∧
            (v.val : WithTop (Fin (r + w.length))) < bfzSuccessor w u then
          (if (bfzLetter w v.val).2 then 1 else -1 : ℤ) else 0) +
        (if (u : WithTop (Fin (r + w.length))) < vNext ∧
            (vNext : WithTop (Fin (r + w.length))) < bfzSuccessor w u then
          -(if (bfzLetter w vNext).2 then 1 else -1 : ℤ) else 0) : ℤ) / 2 : ℚ) *
          A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  set vNext : Fin (r + w.length) :=
    (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
  have hvSucc : bfzSuccessor w v.val = vNext :=
    (WithTop.coe_untop _ (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)).symm
  have hv_ge : r ≤ (v.val : ℕ) := ((isBfzExchangeable_iff w v.val).mp v.property).1
  have hlt_vv : v.val < vNext := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hvSucc).1
  let mLo : Fin w.length := ⟨(v.val : ℕ) - r, by omega⟩
  let mHi : Fin w.length := ⟨(vNext : ℕ) - r, by omega⟩
  have hmLo : mLo.natAdd r = v.val := Fin.ext (by dsimp [mLo]; omega)
  have hmHi : mHi.natAdd r = vNext := Fin.ext (by dsimp [mHi]; omega)
  have hne : mLo ≠ mHi := fun h ↦
    hlt_vv.ne (hmLo.symm.trans ((congrArg (Fin.natAdd r) h).trans hmHi))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mLo),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ mHi⟩),
    sum_bfzDiffSummandV_rest w A u v mLo mHi hmLo hmHi, add_zero]
  · have hmLo_get : w[(mLo : ℕ)] = bfzLetter w v.val := by
      have h := bfzLetter_natAdd w mLo
      rw [hmLo, List.get_eq_getElem] at h
      exact h.symm
    have hmHi_get : w[(mHi : ℕ)] = bfzLetter w vNext := by
      have h := bfzLetter_natAdd w mHi
      rw [hmHi, List.get_eq_getElem] at h
      exact h.symm
    have hmLo_c : w[(mLo : ℕ)].1 = (bfzLetter w v.val).1 := congrArg Prod.fst hmLo_get
    have hmHi_c : w[(mHi : ℕ)].1 = (bfzLetter w v.val).1 :=
      (congrArg Prod.fst hmHi_get).trans (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hvSucc).2
    have hmLo_v1 : w.bfzFactorEmb mLo (.inr ()) = v.val := hmLo
    have hmLo_v2 : w.bfzFactorEmb mLo (.inl (bfzLetter w v.val).1) ≠ v.val := fun h ↦ by
      rw [bfzFactorEmb_inl_eq_iff, hmLo] at h; exact h.2.1.ne rfl
    have hmHi_v1 : w.bfzFactorEmb mHi (.inr ()) ≠ v.val := fun h ↦ by
      rw [bfzFactorEmb_inr, hmHi] at h; exact hlt_vv.ne' h
    have hmHi_v2 : w.bfzFactorEmb mHi (.inl (bfzLetter w v.val).1) = v.val := by
      rw [bfzFactorEmb_inl_eq_iff, hmHi]; exact ⟨rfl, hlt_vv, by rw [hvSucc]⟩
    have huLo : w.bfzFactorEmb mLo (.inl (bfzLetter w u).1) = u ↔
        (u : WithTop (Fin (r + w.length))) < v.val ∧
          (v.val : WithTop (Fin (r + w.length))) < bfzSuccessor w u := by
      have h := bfzFactorEmb_inl_eq_u_iff_of_color_ne w (hmLo_c.symm ▸ huv)
      rw [hmLo] at h; exact h
    have huHi : w.bfzFactorEmb mHi (.inl (bfzLetter w u).1) = u ↔
        (u : WithTop (Fin (r + w.length))) < vNext ∧
          (vNext : WithTop (Fin (r + w.length))) < bfzSuccessor w u := by
      have h := bfzFactorEmb_inl_eq_u_iff_of_color_ne w (hmHi_c.symm ▸ huv)
      rw [hmHi] at h; exact h
    have hvSucc_fst : (bfzLetter w vNext).1 = (bfzLetter w v.val).1 :=
      (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hvSucc).2
    simp only [bfzDiffSummandV, hmLo_v1, hmLo_v2, hmHi_v1, hmHi_v2,
      and_true, and_false, huLo, huHi, hmLo_get, hmHi_get, hvSucc_fst, ↓reduceIte]
    split_ifs <;> push_cast <;> ring

private theorem sum_bfzDiffSummandULo (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {u : Fin (r + w.length)} {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (∑ m : Fin w.length, bfzDiffSummandULo w A u v.val m) =
      ((let vNext : Fin (r + w.length) :=
          (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
        (if v.val < u ∧ u < vNext then -(if (bfzLetter w u).2 then 1 else -1 : ℤ) else 0) : ℤ) /
          2 : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  set vNext : Fin (r + w.length) :=
    (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
  have hvSucc : bfzSuccessor w v.val = vNext :=
    (WithTop.coe_untop _ (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)).symm
  by_cases hu : r ≤ (u : ℕ)
  · let m₀ : Fin w.length := ⟨(u : ℕ) - r, by omega⟩
    have hm₀ : m₀.natAdd r = u := Fin.ext (by dsimp [m₀]; omega)
    have hm₀_get : w[(m₀ : ℕ)] = bfzLetter w u := by
      have h := bfzLetter_natAdd w m₀
      rw [hm₀, List.get_eq_getElem] at h
      exact h.symm
    have hv_iff : w.bfzFactorEmb m₀ (.inl (bfzLetter w v.val).1) = v.val ↔
        v.val < u ∧ u < vNext := by
      rw [bfzFactorEmb_inl_eq_iff, hm₀]
      refine ⟨fun ⟨_, hvu, hus⟩ ↦ ⟨hvu, ?_⟩, fun ⟨hvu, huvN⟩ ↦ ⟨rfl, hvu, ?_⟩⟩
      · have hle : (u : WithTop (Fin (r + w.length))) ≤ vNext := hvSucc ▸ hus
        exact lt_of_le_of_ne (WithTop.coe_le_coe.mp hle)
          (bfzSuccessor_ne_of_color_ne w huv.symm hvSucc).symm
      · exact hvSucc ▸ WithTop.coe_le_coe.mpr huvN.le
    rw [Finset.sum_eq_single m₀]
    · simp only [bfzDiffSummandULo, ↓reduceIte, bfzFactorEmb_inr, hm₀, true_and, hv_iff,
        hm₀_get]
      split_ifs <;> push_cast <;> ring
    · intro m _ hm
      have hne : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ by
        rw [bfzFactorEmb_inr, ← hm₀] at h
        exact hm (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp only [bfzDiffSummandULo, hne, false_and, ↓reduceIte, ite_self]
    · simp
  · have hvu_not : ¬ (v.val < u ∧ u < vNext) := fun ⟨hvu, _⟩ ↦ by
      have := ((isBfzExchangeable_iff w v.val).mp v.property).1
      exact hu (le_trans this (le_of_lt hvu))
    rw [Finset.sum_eq_zero]
    · simp [hvu_not]
    · intro m _
      have hne : w.bfzFactorEmb m (.inr ()) ≠ u := fun h ↦ by
        rw [bfzFactorEmb_inr] at h
        exact hu (by have := congrArg Fin.val h; dsimp at this; omega)
      simp only [bfzDiffSummandULo, hne, false_and, ↓reduceIte, ite_self]

private theorem le_of_bfzSuccessor_eq_coe {w : List (Fin r × Bool)}
    {u uNext : Fin (r + w.length)} (hsu : bfzSuccessor w u = uNext) :
    r ≤ (uNext : ℕ) := by
  by_contra hlt
  have hlt' : (uNext : ℕ) < r := not_le.mp hlt
  have hu_lt : (u : ℕ) < r :=
    lt_of_lt_of_le (Fin.lt_def.mp (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu).1) hlt'.le
  have hcol := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu).2
  have h1 := (bfzLetter_fst_eq_iff_of_lt w (bfzLetter w u).1 hu_lt).mp rfl
  have h2 := (bfzLetter_fst_eq_iff_of_lt w (bfzLetter w u).1 hlt').mp hcol
  exact (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu).1.ne (h1.trans h2.symm)

private theorem sum_bfzDiffSummandUHi_top (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {u : Fin (r + w.length)} (v : Fin (r + w.length)) (hsu : bfzSuccessor w u = ⊤) :
    (∑ m : Fin w.length, bfzDiffSummandUHi w A u v m) = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  by_cases hmc : w[(m : ℕ)].1 = (bfzLetter w u).1
  · have hne : w.bfzFactorEmb m (.inl (bfzLetter w u).1) ≠ u := fun h ↦ by
      rw [bfzFactorEmb_inl] at h
      have h' := bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq w m
        (by rw [List.get_eq_getElem]; exact hmc) h
      rw [hsu] at h'
      exact WithTop.top_ne_coe h'
    simp only [bfzDiffSummandUHi, hmc, hne, false_and, ↓reduceIte]
  · simp only [bfzDiffSummandUHi, hmc, ↓reduceIte]

private theorem sum_bfzDiffSummandUHi (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    {u : Fin (r + w.length)} {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (∑ m : Fin w.length, bfzDiffSummandUHi w A u v.val m) =
      ((let vNext : Fin (r + w.length) :=
          (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
        (if h : bfzSuccessor w u = ⊤ then 0 else
          let uNext : Fin (r + w.length) := (bfzSuccessor w u).untop h
          if v.val < uNext ∧ uNext < vNext then
            (if (bfzLetter w uNext).2 then 1 else -1 : ℤ)
          else 0) : ℤ) / 2 : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  set vNext : Fin (r + w.length) :=
    (bfzSuccessor w v.val).untop (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)
  have hvSucc : bfzSuccessor w v.val = vNext :=
    (WithTop.coe_untop _ (bfzSuccessor_ne_top_of_isBfzExchangeable v.property)).symm
  by_cases hsu : bfzSuccessor w u = ⊤
  · rw [sum_bfzDiffSummandUHi_top w A v.val hsu]
    simp [hsu]
  · set uNext : Fin (r + w.length) := (bfzSuccessor w u).untop hsu
    have hsu_coe : bfzSuccessor w u = uNext := (WithTop.coe_untop _ hsu).symm
    have hlt_uu : u < uNext := (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu_coe).1
    have hu_ge : r ≤ (uNext : ℕ) := le_of_bfzSuccessor_eq_coe hsu_coe
    let m₀ : Fin w.length := ⟨(uNext : ℕ) - r, by omega⟩
    have hm₀ : m₀.natAdd r = uNext := Fin.ext (by dsimp [m₀]; omega)
    have hm₀_get : w[(m₀ : ℕ)] = bfzLetter w uNext := by
      have h := bfzLetter_natAdd w m₀
      rw [hm₀, List.get_eq_getElem] at h
      exact h.symm
    have huNext_fst : (bfzLetter w uNext).1 = (bfzLetter w u).1 :=
      (lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq w hsu_coe).2
    have hm₀_u : w.bfzFactorEmb m₀ (.inl (bfzLetter w u).1) = u := by
      rw [bfzFactorEmb_inl_eq_iff, hm₀]; exact ⟨rfl, hlt_uu, by rw [hsu_coe]⟩
    have hv_iff : w.bfzFactorEmb m₀ (.inl (bfzLetter w v.val).1) = v.val ↔
        v.val < uNext ∧ uNext < vNext := by
      rw [bfzFactorEmb_inl_eq_iff, hm₀]
      refine ⟨fun ⟨_, hvu, hus⟩ ↦ ⟨hvu, ?_⟩, fun ⟨hvu, huvN⟩ ↦ ⟨rfl, hvu, ?_⟩⟩
      · have hle : (uNext : WithTop (Fin (r + w.length))) ≤ vNext := hvSucc ▸ hus
        exact lt_of_le_of_ne (WithTop.coe_le_coe.mp hle)
          (bfzSuccessor_ne_of_color_ne w (huNext_fst.symm ▸ huv.symm) hvSucc).symm
      · exact hvSucc ▸ WithTop.coe_le_coe.mpr huvN.le
    rw [Finset.sum_eq_single m₀]
    · simp only [bfzDiffSummandUHi, hm₀_u, true_and, hv_iff, hm₀_get, huNext_fst, ↓reduceIte,
        hsu, ↓reduceDIte]
      split_ifs <;> push_cast <;> ring
    · intro m _ hm
      by_cases hmc : w[(m : ℕ)].1 = (bfzLetter w u).1
      · have hne : w.bfzFactorEmb m (.inl (bfzLetter w u).1) ≠ u := fun h ↦ by
          rw [bfzFactorEmb_inl] at h
          have h' := bfzSuccessor_eq_of_bfzLastOccurrenceBefore_eq w m
            (by rw [List.get_eq_getElem]; exact hmc) h
          rw [hsu_coe, ← hm₀] at h'
          have heq : m.natAdd r = m₀.natAdd r := WithTop.coe_injective h'.symm
          exact hm (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
        simp only [bfzDiffSummandUHi, hmc, hne, false_and, ↓reduceIte]
      · simp only [bfzDiffSummandUHi, hmc, ↓reduceIte]
    · simp

private theorem fullMatrix_bfzFrozenQuiver_diff_color (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val =
      ((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  have hdvd := two_dvd_bfzCrossNum w huv
  rw [Int.cast_div hdvd (by norm_num), fullMatrix_bfzFrozenQuiver, Matrix.sum_apply]
  simp_rw [fullMatrix_bfzFrozenQuiver_summand_diff_color w A huv, Finset.sum_add_distrib]
  rw [sum_bfzDiffSummandV w A huv, sum_bfzDiffSummandULo w A huv,
    sum_bfzDiffSummandUHi w A huv, bfzCrossNum_def]
  dsimp only
  push_cast
  ring

/-- Every exchangeable position of `bfzFrozenQuiver` has integral full-matrix row and column. -/
theorem isIntegralAt_bfzFrozenQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (v : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    (w.bfzFrozenQuiver A s hs hA).IsIntegralAt v.val := by
  rw [WeightedIceQuiver.isIntegralAt_iff]
  intro u
  have hs_ne (i : Fin r) : (s i : ℚ) ≠ 0 := by exact_mod_cast (hs i).ne'
  have hcol_int : ∃ n : ℤ, (n : ℚ) = (w.bfzFrozenQuiver A s hs hA).fullMatrix u v.val := by
    by_cases hc : (bfzLetter w u).1 = (bfzLetter w v.val).1
    · rw [fullMatrix_bfzFrozenQuiver_same_color w A s hs hA hc]
      split_ifs
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨-1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA hc]
      exact ⟨(bfzCrossNum w u v / 2) * A (bfzLetter w v.val).1 (bfzLetter w u).1, by
        push_cast; rfl⟩
  refine ⟨?_, hcol_int⟩
  have hskew := (w.bfzFrozenQuiver A s hs hA).weight_mul_fullMatrix v.val u
  simp only [weight_bfzFrozenQuiver] at hskew
  by_cases hc : (bfzLetter w u).1 = (bfzLetter w v.val).1
  · obtain ⟨n, hn⟩ := hcol_int
    refine ⟨-n, ?_⟩
    rw [Int.cast_neg, hn]
    apply mul_left_cancel₀ (hs_ne (bfzLetter w v.val).1)
    rw [hskew, hc, mul_neg]
  · rw [fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA hc] at hskew
    refine ⟨-(bfzCrossNum w u v / 2) * A (bfzLetter w u).1 (bfzLetter w v.val).1, ?_⟩
    apply mul_left_cancel₀ (hs_ne (bfzLetter w v.val).1)
    rw [hskew]
    have hq : (s (bfzLetter w u).1 : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1 =
        (s (bfzLetter w v.val).1 : ℚ) * A (bfzLetter w u).1 (bfzLetter w v.val).1 := by
      exact_mod_cast hA (bfzLetter w u).1 (bfzLetter w v.val).1
    symm
    calc -((s (bfzLetter w u).1 : ℚ) *
            (((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1))
        = -(((bfzCrossNum w u v / 2 : ℤ) : ℚ) *
            ((s (bfzLetter w u).1 : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1)) := by ring
      _ = -(((bfzCrossNum w u v / 2 : ℤ) : ℚ) *
            ((s (bfzLetter w v.val).1 : ℚ) * A (bfzLetter w u).1 (bfzLetter w v.val).1)) := by
          rw [hq]
      _ = (s (bfzLetter w v.val).1 : ℚ) *
            ((-(bfzCrossNum w u v / 2) * A (bfzLetter w u).1 (bfzLetter w v.val).1 : ℤ) : ℚ) := by
          push_cast; ring

/-- The weighted ice quiver `Q(w)` of a double word `w`, obtained by amalgamating the
elementary quivers `J_∘(i)` and `J_∘(ī)` and defrosting the exchangeable positions
`{k // IsBfzExchangeable w k}`. -/
noncomputable def bfzQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver w.bfzExchangeableEmb :=
  (w.bfzFrozenQuiver A s hs hA).defrost Function.Embedding.ofIsEmpty w.bfzExchangeableEmb
    (fun k ↦ k.elim)
    (fun k _ ↦ (w.bfzExchangeableEmb_apply k).symm ▸ w.isIntegralAt_bfzFrozenQuiver A s hs hA k)

@[simp]
theorem weight_bfzQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) (u : Fin (r + w.length)) :
    (w.bfzQuiver A s hs hA).weight u = s (bfzLetter w u).1 := by
  rw [bfzQuiver, WeightedIceQuiver.weight_defrost, weight_bfzFrozenQuiver]

@[simp]
theorem symmetrizer_bfzQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    (k : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    (w.bfzQuiver A s hs hA).symmetrizer k = s (bfzLetter w k.val).1 := by
  rw [← (w.bfzQuiver A s hs hA).weight_row, weight_bfzQuiver, bfzExchangeableEmb_apply]

theorem fullMatrix_bfzQuiver (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (w.bfzQuiver A s hs hA).fullMatrix = (w.bfzFrozenQuiver A s hs hA).fullMatrix := by
  rw [bfzQuiver, WeightedIceQuiver.fullMatrix_defrost]

@[simp]
theorem fullMatrix_bfzQuiver_nil (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ)
    (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j) :
    (([] : List (Fin r × Bool)).bfzQuiver A s hs hA).fullMatrix = 0 := by
  rw [fullMatrix_bfzQuiver, fullMatrix_bfzFrozenQuiver]
  simp

/-- Closed-form matrix entry of `Q(w)` between vertices of the same colour. -/
theorem matrix_bfzQuiver_same_color (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : Fin (r + w.length)} {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (hc : (bfzLetter w u).1 = (bfzLetter w v.val).1) :
    (w.bfzQuiver A s hs hA).matrix u v =
      if bfzSuccessor w u = v.val then
        if (bfzLetter w v.val).2 then 1 else -1
      else if bfzSuccessor w v.val = u then
        -(if (bfzLetter w u).2 then 1 else -1)
      else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [← WeightedIceQuiver.fullMatrix_apply_col, bfzExchangeableEmb_apply, fullMatrix_bfzQuiver,
    fullMatrix_bfzFrozenQuiver_same_color w A s hs hA hc]
  split_ifs <;> simp

/-- Closed-form equation for twice an entry of `Q(w)` between vertices of distinct colours. -/
theorem two_mul_matrix_bfzQuiver_diff_color (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) {u : Fin (r + w.length)}
    {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    2 * (w.bfzQuiver A s hs hA).matrix u v =
      bfzCrossNum w u v * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  have hq : ((w.bfzQuiver A s hs hA).matrix u v : ℚ) =
      ((bfzCrossNum w u v / 2 : ℤ) : ℚ) * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
    rw [← WeightedIceQuiver.fullMatrix_apply_col, bfzExchangeableEmb_apply, fullMatrix_bfzQuiver,
      fullMatrix_bfzFrozenQuiver_diff_color w A s hs hA huv]
  have hz : (w.bfzQuiver A s hs hA).matrix u v =
      (bfzCrossNum w u v / 2) * A (bfzLetter w v.val).1 (bfzLetter w u).1 :=
    Int.cast_injective (α := ℚ) (by simpa using hq)
  rw [hz, ← mul_assoc, Int.mul_ediv_cancel' (two_dvd_bfzCrossNum w huv)]

/-- Closed-form matrix entry of `Q(w)` between vertices of distinct colours. -/
theorem matrix_bfzQuiver_diff_color (w : List (Fin r × Bool)) (A : Matrix (Fin r) (Fin r) ℤ)
    (s : Fin r → ℤ) (hs : ∀ i, 0 < s i) (hA : ∀ i j, s i * A j i = s j * A i j)
    {u : Fin (r + w.length)} {v : {k : Fin (r + w.length) // IsBfzExchangeable w k}}
    (huv : (bfzLetter w u).1 ≠ (bfzLetter w v.val).1) :
    (w.bfzQuiver A s hs hA).matrix u v =
      (bfzCrossNum w u v / 2) * A (bfzLetter w v.val).1 (bfzLetter w u).1 := by
  have h := two_mul_matrix_bfzQuiver_diff_color w A s hs hA huv
  rw [← Int.mul_ediv_cancel' (two_dvd_bfzCrossNum w huv), mul_assoc] at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

end ClosedFormAndDefrost

section Reindex

variable {r : ℕ}

/-- Relabelling vertex positions `Fin (r + w.length)` along a colour permutation `e`, permuting
negative-prefix positions by `rev ∘ e ∘ rev` and keeping word positions fixed. -/
@[expose] def bfzVertexCongr (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool)) :
    Fin (r + w.length) ≃ Fin (r + (w.map (Prod.map e id)).length) where
  toFun k :=
    if h : (k : ℕ) < r then (e (⟨k, h⟩ : Fin r).rev).rev.castAdd (w.map (Prod.map e id)).length
    else (⟨(k : ℕ) - r, by simp only [List.length_map]; omega⟩ :
      Fin (w.map (Prod.map e id)).length).natAdd r
  invFun k :=
    if h : (k : ℕ) < r then (e.symm (⟨k, h⟩ : Fin r).rev).rev.castAdd w.length
    else (⟨(k : ℕ) - r, by
      have hk : (k : ℕ) < r + (w.map (Prod.map e id)).length := k.isLt
      simp only [List.length_map] at hk
      omega⟩ : Fin w.length).natAdd r
  left_inv k := by
    by_cases h : (k : ℕ) < r
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, Fin.isLt, Fin.eta, Fin.rev_rev,
        Equiv.symm_apply_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
      have h' : ¬ r + ((k : ℕ) - r) < r := by omega
      simp only [Fin.val_natAdd, h', ↓reduceDIte]
      exact Fin.ext (by simp; omega)
  right_inv k := by
    by_cases h : (k : ℕ) < r
    · simp only [h, ↓reduceDIte, Fin.val_castAdd, Fin.isLt, Fin.eta, Fin.rev_rev,
        Equiv.apply_symm_apply]
      exact Fin.ext rfl
    · simp only [h, ↓reduceDIte]
      have h' : ¬ r + ((k : ℕ) - r) < r := by omega
      simp only [Fin.val_natAdd, h', ↓reduceDIte]
      exact Fin.ext (by simp; omega)

@[simp]
theorem bfzVertexCongr_castAdd (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool)) (i : Fin r) :
    bfzVertexCongr e w (i.castAdd w.length) =
      (e i.rev).rev.castAdd (w.map (Prod.map e id)).length := by
  simp [bfzVertexCongr, i.isLt]

@[simp]
theorem bfzVertexCongr_natAdd (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    (m : Fin w.length) :
    bfzVertexCongr e w (m.natAdd r) =
      (m.cast (List.length_map _).symm).natAdd r := by
  have h : ¬ r + (m : ℕ) < r := by omega
  exact Fin.ext (by simp [bfzVertexCongr, h])

@[simp]
theorem bfzLetter_bfzVertexCongr (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    (k : Fin (r + w.length)) :
    bfzLetter (w.map (Prod.map e id)) (bfzVertexCongr e w k) =
      Prod.map e id (bfzLetter w k) := by
  by_cases h : (k : ℕ) < r
  · have hk : k = (⟨k, h⟩ : Fin r).castAdd w.length := Fin.ext rfl
    rw [hk, bfzVertexCongr_castAdd, bfzLetter_castAdd, bfzLetter_castAdd, Fin.rev_rev]
    rfl
  · have hk : k = (⟨(k : ℕ) - r, by omega⟩ : Fin w.length).natAdd r := Fin.ext (by dsimp; omega)
    rw [hk, bfzVertexCongr_natAdd, bfzLetter_natAdd, bfzLetter_natAdd]
    simp [List.get_eq_getElem]

private theorem bfzVertexCongr_lt_of_word (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    {k l : Fin (r + w.length)} (hl : r ≤ (l : ℕ)) :
    bfzVertexCongr e w k < bfzVertexCongr e w l ↔ k < l := by
  have hnl : ¬ (l : ℕ) < r := not_lt.mpr hl
  by_cases hk : (k : ℕ) < r
  · have hkl : k < l := Fin.lt_def.mpr (lt_of_lt_of_le hk hl)
    have hlt : bfzVertexCongr e w k < bfzVertexCongr e w l := by
      rw [Fin.lt_def]
      dsimp only [bfzVertexCongr, Equiv.coe_fn_mk]
      split_ifs
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      exact lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right r _)
    exact iff_of_true hlt hkl
  · rw [Fin.lt_def, Fin.lt_def]
    dsimp only [bfzVertexCongr, Equiv.coe_fn_mk]
    split_ifs
    simp only [Fin.val_natAdd]
    omega

private theorem bfzVertexCongr_le_word_iff (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    {k : Fin (r + w.length)} :
    r ≤ (bfzVertexCongr e w k : ℕ) ↔ r ≤ (k : ℕ) := by
  by_cases hk : (k : ℕ) < r
  · have hlt : (bfzVertexCongr e w k : ℕ) < r := by
      dsimp only [bfzVertexCongr, Equiv.coe_fn_mk]
      split_ifs
      rw [Fin.val_castAdd]
      exact Fin.isLt _
    omega
  · dsimp only [bfzVertexCongr, Equiv.coe_fn_mk]
    split_ifs
    rw [Fin.val_natAdd]
    omega

private theorem bfzVertexCongr_symm_ge_word (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    {k : Fin (r + (w.map (Prod.map e id)).length)} (hk : r ≤ (k : ℕ)) :
    r ≤ ((bfzVertexCongr e w).symm k : ℕ) := by
  rw [← bfzVertexCongr_le_word_iff e w, Equiv.apply_symm_apply]
  exact hk

/-- Relabelling exchangeable positions of `w` along a colour permutation `e`. -/
@[expose] def bfzExchangeableCongr (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool)) :
    {k : Fin (r + w.length) // IsBfzExchangeable w k} ≃
      {k : Fin (r + (w.map (Prod.map e id)).length) //
        IsBfzExchangeable (w.map (Prod.map e id)) k} where
  toFun k := ⟨bfzVertexCongr e w k.val, by
    obtain ⟨hk1, l, hkl, hcol⟩ := (isBfzExchangeable_iff w k.val).mp k.property
    rw [isBfzExchangeable_iff]
    refine ⟨(bfzVertexCongr_le_word_iff e w).mpr hk1, bfzVertexCongr e w l, ?_, ?_⟩
    · exact (bfzVertexCongr_lt_of_word e w (le_trans hk1 (le_of_lt hkl))).mpr hkl
    · simp [hcol]⟩
  invFun k := ⟨(bfzVertexCongr e w).symm k.val, by
    obtain ⟨hk1, l', hl', hcol'⟩ := (isBfzExchangeable_iff (w.map (Prod.map e id)) k.val).mp
      k.property
    rw [isBfzExchangeable_iff]
    refine ⟨bfzVertexCongr_symm_ge_word e w hk1, (bfzVertexCongr e w).symm l', ?_, ?_⟩
    · have hl_ge : r ≤ ((bfzVertexCongr e w).symm l' : ℕ) :=
        bfzVertexCongr_symm_ge_word e w (le_trans hk1 (le_of_lt hl'))
      exact (bfzVertexCongr_lt_of_word e w hl_ge).mp (by simpa using hl')
    · apply e.injective
      have hk_l := congrArg Prod.fst
        (bfzLetter_bfzVertexCongr e w ((bfzVertexCongr e w).symm k.val))
      have hl_l := congrArg Prod.fst (bfzLetter_bfzVertexCongr e w ((bfzVertexCongr e w).symm l'))
      rw [Equiv.apply_symm_apply] at hk_l hl_l
      exact hl_l.symm.trans (hcol'.trans hk_l)⟩
  left_inv k := Subtype.ext ((bfzVertexCongr e w).left_inv k.val)
  right_inv k := Subtype.ext ((bfzVertexCongr e w).right_inv k.val)

private theorem bfzFactorEmb_bfzVertexCongr_aux (e : Equiv.Perm (Fin r))
    (w : List (Fin r × Bool)) (m : Fin w.length) (i : Fin r)
    {l : Fin (r + w.length)}
    (hl_lt : bfzVertexCongr e w (bfzLastOccurrenceBefore w i m) < bfzVertexCongr e w l)
    (hlm : l < m.natAdd r) (hlcol : (bfzLetter w l).1 = i) : False := by
  have hul : bfzLastOccurrenceBefore w i m < l := by
    by_contra hge
    have hle := not_lt.mp hge
    by_cases hur : (bfzLastOccurrenceBefore w i m : ℕ) < r
    · have hlr : (l : ℕ) < r := lt_of_le_of_lt (Fin.le_def.mp hle) hur
      have hl_eq : l = i.rev.castAdd w.length := (bfzLetter_fst_eq_iff_of_lt w i hlr).mp hlcol
      have hu_eq : bfzLastOccurrenceBefore w i m = i.rev.castAdd w.length :=
        (bfzLetter_fst_eq_iff_of_lt w i hur).mp (bfzLetter_bfzLastOccurrenceBefore_fst w i m)
      exact hl_lt.ne (congrArg (bfzVertexCongr e w) (hu_eq.trans hl_eq.symm))
    · rcases eq_or_lt_of_le hle with hEq | hLt
      · exact hl_lt.ne (congrArg (bfzVertexCongr e w) hEq.symm)
      · exact not_lt_of_gt ((bfzVertexCongr_lt_of_word e w (not_lt.mp hur)).mpr hLt) hl_lt
  have hs := bfzSuccessor_le w hul (hlcol.trans (bfzLetter_bfzLastOccurrenceBefore_fst w i m).symm)
  have hsucc := ((bfzFactorEmb_inl_eq_iff w m i _).mp rfl).2.2
  exact not_lt_of_ge (WithTop.coe_le_coe.mp (le_trans hsucc hs)) hlm

private theorem bfzFactorEmb_bfzVertexCongr (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    (m : Fin w.length) (x : Fin r ⊕ Unit) :
    bfzVertexCongr e w (w.bfzFactorEmb m x) =
      (w.map (Prod.map e id)).bfzFactorEmb (m.cast (List.length_map _).symm)
        (Equiv.sumCongr e (Equiv.refl Unit) x) := by
  rcases x with i | ⟨⟨⟩⟩
  · symm
    rw [Equiv.sumCongr_apply, Sum.map_inl, bfzFactorEmb_inl_eq_iff]
    have hmn : ((m.cast (List.length_map _).symm).natAdd r) =
        bfzVertexCongr e w (m.natAdd r) := (bfzVertexCongr_natAdd e w m).symm
    refine ⟨by simp, ?_, ?_⟩
    · rw [hmn]
      exact (bfzVertexCongr_lt_of_word e w (by simp)).mpr (bfzLastOccurrenceBefore_lt w i m)
    · rw [hmn]
      by_contra hlt2
      obtain ⟨l', hl', hlm'⟩ := WithTop.lt_iff_exists_coe.mp (not_le.mp hlt2)
      obtain ⟨l, rfl⟩ := (bfzVertexCongr e w).surjective l'
      obtain ⟨hul, hcol'⟩ := lt_and_bfzLetter_fst_eq_of_bfzSuccessor_eq _ hl'
      have hlm : l < m.natAdd r := (bfzVertexCongr_lt_of_word e w (by simp)).mp
        (WithTop.coe_lt_coe.mp hlm')
      have hlcol : (bfzLetter w l).1 = i := e.injective (by simpa using hcol')
      exact bfzFactorEmb_bfzVertexCongr_aux e w m i hul hlm hlcol
  · simp

private theorem bfzElementaryMatrix_map_letter (A : Matrix (Fin r) (Fin r) ℤ)
    (e : Equiv.Perm (Fin r)) (l : Fin r × Bool) :
    (bfzElementaryMatrix (A.submatrix e.symm e.symm) (Prod.map e id l)).submatrix
        (Equiv.sumCongr e (Equiv.refl Unit)) (Equiv.sumCongr e (Equiv.refl Unit)) =
      bfzElementaryMatrix A l := by
  ext u v
  rcases l with ⟨i, b⟩
  rcases u with a | ⟨⟩ <;> rcases v with c | ⟨⟩ <;>
    simp [bfzElementaryMatrix, e.apply_eq_iff_eq]

/-- Compatibility of `bfzVertexCongr` and `bfzExchangeableCongr` with `bfzExchangeableEmb`. -/
theorem bfzVertexCongr_bfzExchangeableEmb (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    (k : {k : Fin (r + w.length) // IsBfzExchangeable w k}) :
    bfzVertexCongr e w (w.bfzExchangeableEmb k) =
      (w.map (Prod.map e id)).bfzExchangeableEmb (bfzExchangeableCongr e w k) :=
  rfl

/-- Reindexing `Q(w)` along a simple-index permutation `e` identifies it with the BFZ quiver of
the mapped word `w.map (Prod.map e id)`. -/
theorem reindex_bfzQuiver (e : Equiv.Perm (Fin r)) (w : List (Fin r × Bool))
    (A : Matrix (Fin r) (Fin r) ℤ) (s : Fin r → ℤ) (hs : ∀ i, 0 < s i)
    (hA : ∀ i j, s i * A j i = s j * A i j) :
    WeightedIceQuiver.reindex (bfzVertexCongr e w) (bfzExchangeableCongr e w)
        (bfzVertexCongr_bfzExchangeableEmb e w) (w.bfzQuiver A s hs hA) =
      (w.map (Prod.map e id)).bfzQuiver (A.submatrix e.symm e.symm) (s ∘ e.symm)
        (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j)) := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · ext v
    obtain ⟨u, rfl⟩ := (bfzVertexCongr e w).surjective v
    simp [Function.comp_def]
  · have hL := fullMatrix_bfzQuiver w A s hs hA
    have hR := fullMatrix_bfzQuiver (w.map (Prod.map e id)) (A.submatrix e.symm e.symm)
      (s ∘ e.symm) (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j))
    have hR2 := fullMatrix_bfzFrozenQuiver (w.map (Prod.map e id)) (A.submatrix e.symm e.symm)
      (s ∘ e.symm) (fun j ↦ hs (e.symm j)) (fun i j ↦ hA (e.symm i) (e.symm j))
    rw [WeightedIceQuiver.fullMatrix_reindex, hL, hR, fullMatrix_bfzFrozenQuiver, hR2]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.sum_apply]
    refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun m ↦ ?_
    let eU := Equiv.sumCongr e (Equiv.refl Unit)
    have hcomp : (w.bfzFactorEmb m).trans (bfzVertexCongr e w).toEmbedding =
        eU.toEmbedding.trans ((w.map (Prod.map e id)).bfzFactorEmb
          (m.cast (List.length_map _).symm)) :=
      Function.Embedding.ext fun z ↦ bfzFactorEmb_bfzVertexCongr e w m z
    have hM : ((bfzElementaryMatrix A w[(m : ℕ)]).extendByZero
          (w.bfzFactorEmb m) (w.bfzFactorEmb m)).submatrix
          (bfzVertexCongr e w).symm (bfzVertexCongr e w).symm =
        (bfzElementaryMatrix (A.submatrix e.symm e.symm)
          (w.map (Prod.map e id))[((m.cast (List.length_map _).symm : Fin _) : ℕ)]).extendByZero
          ((w.map (Prod.map e id)).bfzFactorEmb (m.cast (List.length_map _).symm))
          ((w.map (Prod.map e id)).bfzFactorEmb (m.cast (List.length_map _).symm)) := by
      rw [Matrix.submatrix_extendByZero_equiv, hcomp, ← Matrix.extendByZero_submatrix_equiv,
        ← bfzElementaryMatrix_map_letter A e w[(m : ℕ)], Matrix.submatrix_submatrix,
        Equiv.self_comp_symm, Matrix.submatrix_id_id, List.getElem_map]
      rfl
    exact congrFun (congrFun hM x) y

end Reindex

end List
