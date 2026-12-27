/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.LinearExtension.Promotion.Basic
public import TauCeti.Order.Minimal
import Mathlib.Data.Fintype.EquivFin

/-!
# Promotion of linear extensions by sliding

Let `w` be a linear extension of a finite nonempty poset `P` with `n` elements. Its sliding chain
starts at the first element of `w`; each element of the chain is followed by the one of its covers
that comes first in `w`; and the chain stops at a maximal element. This file shows that promotion of
`w`, defined in `TauCeti.LinExt.promotion` as a word in the operators `τ_i`, slides the elements
along this chain: each element of the chain takes the position of the next one, lowered by one, the
last element of the chain goes to the last position, and every element off the chain moves down by
one position.

As for the `τ_i`, everything is stated for a preorder `P`.

## Main definitions

* `TauCeti.LinExt.IsPromotionChain w c`: the list `c` is the sliding chain of `w`.

## Main results

* `TauCeti.LinExt.existsUnique_isPromotionChain`: a linear extension of a nonempty poset has exactly
  one sliding chain.
* `TauCeti.LinExt.IsPromotionChain.symm_val_promotion_getElem`,
  `TauCeti.LinExt.IsPromotionChain.symm_val_promotion_of_mem_getLast?`,
  `TauCeti.LinExt.IsPromotionChain.symm_val_promotion_of_notMem`: the positions in the promotion of
  `w` of the elements on the sliding chain, of its last element, and of the elements off the chain.

## References

* M.-P. Schützenberger, *Promotion des morphismes d'ensembles ordonnés*, Discrete Math. 2 (1972),
  73–94.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press, 2012,
  §3.20, where promotion is defined by sliding.
* R. P. Stanley, *Promotion and evacuation*, Electron. J. Combin. 16(2) (2009), #R9, §2.
* The proof, which follows the element being slid through the operators `τ_0, τ_1, …`, is adapted
  from AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0),
  `EnumerativeCombinatorics/Poset/Promotion/PromotionWord.lean` at commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  `EnumerativeCombinatorics.exists_cover_le` (generalized by
  `StrictMono.minimalFor_covBy_iff`),
  `EnumerativeCombinatorics.tauSwap_promoteUpTo_of_incomparable`,
  `EnumerativeCombinatorics.tauSwap_promoteUpTo_of_lt` and
  `EnumerativeCombinatorics.promoteOn_eq_tauAct_deltaWord`. There promotion is defined by sliding
  labels `P → ℕ` along a chain computed by recursion.
-/

public section

namespace TauCeti

namespace LinExt

variable {P : Type*} [Preorder P] {n : ℕ} {w : LinExt P n}

/-- The list `c` is the sliding chain of the linear extension `w`: it starts at the element in
position `0`, each element is followed by the cover of it in the least position, and it ends at a
maximal element. -/
structure IsPromotionChain (w : LinExt P n) (c : List P) : Prop where
  /-- The sliding chain is not empty. -/
  ne_nil : c ≠ []
  /-- The sliding chain starts at the element in position `0`. -/
  head : ∀ t ∈ c.head?, (w.val.symm t : ℕ) = 0
  /-- Each element is followed by the cover of it in the least position. By
  `StrictMono.minimalFor_covBy_iff` this is also the greater element in the least position. -/
  step : c.IsChain fun s t => MinimalFor (s ⋖ ·) w.val.symm t
  /-- The sliding chain ends at a maximal element. -/
  last : ∀ t ∈ c.getLast?, IsMax t

/-- From every element there is a list of slides to a maximal element. -/
private theorem exists_isChain_cons (w : LinExt P n) (s : P) :
    ∃ c, (s :: c).IsChain (fun s t => MinimalFor (s ⋖ ·) w.val.symm t) ∧
      ∀ t ∈ (s :: c).getLast?, IsMax t := by
  have : WellFoundedLT P := w.property.wellFoundedLT
  have : WellFoundedGT P := w.property.wellFoundedGT
  induction s using WellFoundedGT.induction with
  | ind s ih =>
    by_cases hs : IsMax s
    · exact ⟨[], .singleton s, by simpa using hs⟩
    · obtain ⟨t, ht⟩ :=
        exists_minimalFor_of_wellFoundedLT (s < ·) w.val.symm (not_isMax_iff.1 hs)
      obtain ⟨c, hc, hlast⟩ := ih t ht.prop
      exact ⟨t :: c, .cons_cons (w.property.minimalFor_covBy_iff.2 ht) hc, by simpa using hlast⟩

/-- Two lists of slides from the same element to maximal elements are equal. -/
private theorem isChain_cons_unique {s : P} {c d : List P}
    (hc : (s :: c).IsChain fun s t => MinimalFor (s ⋖ ·) w.val.symm t)
    (hc' : ∀ t ∈ (s :: c).getLast?, IsMax t)
    (hd : (s :: d).IsChain fun s t => MinimalFor (s ⋖ ·) w.val.symm t)
    (hd' : ∀ t ∈ (s :: d).getLast?, IsMax t) : c = d := by
  induction c generalizing s d with
  | nil =>
    cases d with
    | nil => rfl
    | cons u d =>
      exact absurd (hc' s (by simp)) (not_isMax_of_lt (List.isChain_cons_cons.1 hd).1.prop.lt)
  | cons t c ih =>
    cases d with
    | nil =>
      exact absurd (hd' s (by simp)) (not_isMax_of_lt (List.isChain_cons_cons.1 hc).1.prop.lt)
    | cons u d =>
      obtain ⟨ht, hc⟩ := List.isChain_cons_cons.1 hc
      obtain ⟨hu, hd⟩ := List.isChain_cons_cons.1 hd
      obtain rfl : t = u := w.val.symm.injective ((ht.le hu.prop).antisymm (hu.le ht.prop))
      rw [ih hc (by simpa using hc') hd (by simpa using hd')]

/-- A linear extension has at most one sliding chain. -/
theorem IsPromotionChain.unique {c d : List P} (hc : w.IsPromotionChain c)
    (hd : w.IsPromotionChain d) : c = d := by
  obtain _ | ⟨s, c⟩ := c
  · exact absurd rfl hc.ne_nil
  obtain _ | ⟨t, d⟩ := d
  · exact absurd rfl hd.ne_nil
  obtain rfl : s = t := w.val.symm.injective <|
    Fin.ext ((hc.head s (by simp)).trans (hd.head t (by simp)).symm)
  rw [isChain_cons_unique hc.step hc.last hd.step hd.last]

/-- Every linear extension of a nonempty poset has exactly one sliding chain. -/
theorem existsUnique_isPromotionChain [Nonempty P] (w : LinExt P n) :
    ∃! c, w.IsPromotionChain c := by
  have hn : 0 < n := (w.val.symm (Classical.arbitrary P)).pos
  obtain ⟨c, hc, hlast⟩ := w.exists_isChain_cons (w.val ⟨0, hn⟩)
  exact existsUnique_of_exists_of_unique ⟨_, List.cons_ne_nil _ _, by simp, hc, hlast⟩
    fun _ _ => IsPromotionChain.unique

/-- Suppose that `s` is in position `i` after `τ_0, …, τ_(i-1)` and that no element in the positions
`i + 1, …, m` is greater than `s`. Then `τ_i, …, τ_(m-1)` carry `s` to position `m` and move the
elements that it passes down by one position. -/
private theorem val_foldl_tau_range_of_not_lt {s : P} {i m : ℕ} (him : i ≤ m) (hm : m < n)
    (hi : ((List.range i).foldl tau w).val ⟨i, by omega⟩ = s)
    (hs : ∀ j (hj : j < n), i < j → j ≤ m → ¬ s < w.val ⟨j, hj⟩) :
    ((List.range m).foldl tau w).val ⟨m, hm⟩ = s ∧
      ∀ j (hj : j < m), i ≤ j →
        ((List.range m).foldl tau w).val ⟨j, by omega⟩ = w.val ⟨j + 1, by omega⟩ := by
  induction m, him using Nat.le_induction with
  | base => exact ⟨hi, fun j hj hij => absurd hj (by omega)⟩
  | succ m him ih =>
    obtain ⟨ihm, ihj⟩ := ih (by omega) hi fun j hj hij hjm => hs j hj hij (by omega)
    have hnext : ((List.range m).foldl tau w).val ⟨m + 1, hm⟩ = w.val ⟨m + 1, hm⟩ :=
      w.val_foldl_tau_apply_of_forall_ne (by simp; omega)
    have htau := val_tau_of_not_lt ((List.range m).foldl tau w) hm
      (by rw [ihm, hnext]; exact hs _ hm (by omega) le_rfl)
    simp only [List.range_succ, List.foldl_concat]
    refine ⟨by simp [htau, ihm], fun j hj hij => ?_⟩
    obtain rfl | hjm := Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hj)
    · simp [htau, hnext]
    · rw [val_tau_apply_of_ne _ (by simp; omega) (by simp; omega), ihj j hjm hij]

/-- The operators `τ_m, τ_(m+1), …` do not change the letters before position `m`, so these letters
are those of the promotion already after `τ_0, …, τ_(m-1)`. -/
private theorem val_promotion_apply_of_lt {m : ℕ} (hm : m ≤ n) {a : Fin n} (ha : (a : ℕ) < m) :
    (promotion P n w).val a = ((List.range m).foldl tau w).val a := by
  have hw : promotion P n w = (List.range n).foldl tau w := by
    obtain _ | n := n
    · exact a.elim0
    · simp [promotion_apply, List.range_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [hw, List.range_add, List.foldl_append, val_foldl_tau_apply_of_forall_ne _ (by simp; omega)]

/-- Suppose that `s` is in its own position after the operators `τ_i` before it, that the first
element greater than `s` is in position `m + 1`, and that there is none if `m + 1 = n`. Then
promotion moves `s` to position `m`, it moves the elements between `s` and position `m + 1` down by
one position, and `τ_0, …, τ_m` leave the element in position `m + 1` where it is. -/
private theorem promotion_segment {s : P} {m : ℕ} (hm : m < n)
    (hs : ((List.range (w.val.symm s)).foldl tau w).val (w.val.symm s) = s)
    (hsm : (w.val.symm s : ℕ) ≤ m) (hlt : ∀ u, s < u → m < (w.val.symm u : ℕ))
    (hnext : ∀ h : m + 1 < n, s < w.val ⟨m + 1, h⟩) :
    ((promotion P n w).val.symm s : ℕ) = m ∧
      (∀ x, w.val.symm s < w.val.symm x → (w.val.symm x : ℕ) ≤ m →
        ((promotion P n w).val.symm x : ℕ) + 1 = w.val.symm x) ∧
      ∀ h : m + 1 < n, ((List.range (m + 1)).foldl tau w).val ⟨m + 1, h⟩ = w.val ⟨m + 1, h⟩ := by
  obtain ⟨h₁, h₂⟩ := val_foldl_tau_range_of_not_lt hsm hm hs fun j hj _ hjm hsj => by
    simpa [hjm.not_gt] using hlt _ hsj
  have h₃ (h : m + 1 < n) : ((List.range m).foldl tau w).val ⟨m + 1, h⟩ = w.val ⟨m + 1, h⟩ :=
    w.val_foldl_tau_apply_of_forall_ne (by simp; omega)
  -- `τ_m` does nothing
  have htau : (List.range (m + 1)).foldl tau w = (List.range m).foldl tau w := by
    rw [List.range_succ, List.foldl_concat]
    obtain h | h := Nat.lt_or_ge (m + 1) n
    · exact tau_of_lt _ h (by rw [h₁, h₃ h]; exact hnext h)
    · exact tau_of_le _ h
  have hp {a : Fin n} {x : P} (ha : (a : ℕ) ≤ m) (hx : ((List.range m).foldl tau w).val a = x) :
      (promotion P n w).val.symm x = a := by
    rw [Equiv.symm_apply_eq, val_promotion_apply_of_lt hm (Nat.lt_succ_of_le ha), htau, hx]
  refine ⟨congrArg Fin.val (hp le_rfl h₁), fun x hsx hxm => ?_, fun h => htau ▸ h₃ h⟩
  have hsx' : (w.val.symm s : ℕ) < w.val.symm x := hsx
  have hx := h₂ (w.val.symm x - 1) (by omega) (by omega)
  simp only [Nat.sub_add_cancel (Nat.one_le_of_lt hsx'), Fin.eta, Equiv.apply_symm_apply] at hx
  rw [hp (by simp; omega) hx]
  exact Nat.sub_add_cancel (Nat.one_le_of_lt hsx')

/-- The positions in the promotion of `w` of the elements on a list of slides from `s` to a maximal
element and of the elements after `s`, if `s` is in its own position after the operators `τ_i`
before it. -/
private theorem symm_val_promotion_of_isChain {s : P} {c : List P}
    (hs : ((List.range (w.val.symm s)).foldl tau w).val (w.val.symm s) = s)
    (hc : (s :: c).IsChain fun s t => MinimalFor (s ⋖ ·) w.val.symm t)
    (hlast : ∀ t ∈ (s :: c).getLast?, IsMax t) :
    ((s :: c).IsChain fun s t => ((promotion P n w).val.symm s : ℕ) + 1 = w.val.symm t) ∧
      (∀ t ∈ (s :: c).getLast?, ((promotion P n w).val.symm t : ℕ) + 1 = n) ∧
      ∀ t ∉ s :: c, w.val.symm s < w.val.symm t →
        ((promotion P n w).val.symm t : ℕ) + 1 = w.val.symm t := by
  induction c generalizing s with
  | nil =>
    have hn := (w.val.symm s).isLt
    have hmax : IsMax s := hlast s (by simp)
    obtain ⟨h₁, h₂, -⟩ := promotion_segment (m := n - 1) (by omega) hs (by omega)
      (fun u hu => absurd hu hmax.not_lt) (fun h => absurd h (by omega))
    refine ⟨.singleton s, ?_, fun t _ hst => h₂ t hst (by omega)⟩
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq, forall_eq', h₁]
    omega
  | cons t c ih =>
    obtain ⟨hst, hc⟩ := List.isChain_cons_cons.1 hc
    have : WellFoundedLT P := w.property.wellFoundedLT
    have ht := w.property.minimalFor_covBy_iff.1 hst
    have hpos : (w.val.symm s : ℕ) < w.val.symm t := w.property ht.prop
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hpos)
    have hmn : m + 1 < n := hm ▸ (w.val.symm t).isLt
    have htm : w.val.symm t = ⟨m + 1, hmn⟩ := Fin.ext hm
    have hwt : w.val ⟨m + 1, hmn⟩ = t := by rw [← htm, Equiv.apply_symm_apply]
    obtain ⟨h₁, h₂, h₃⟩ := promotion_segment (m := m) (by omega) hs (by omega)
      (fun u hu => by have : (w.val.symm t : ℕ) ≤ w.val.symm u := ht.le hu; omega)
      fun _ => hwt.symm ▸ ht.prop
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih (by rw [htm]; exact (h₃ hmn).trans hwt) hc (by simpa using hlast)
    refine ⟨.cons_cons (by omega) ih₁, by simpa using ih₂, fun x hx hsx => ?_⟩
    obtain hxt | hxt := lt_or_ge (w.val.symm t) (w.val.symm x)
    · exact ih₃ x (fun h => hx (List.mem_cons_of_mem _ h)) hxt
    · have hne : w.val.symm x ≠ w.val.symm t := fun h => hx (by simp [w.val.symm.injective h])
      have : (w.val.symm x : ℕ) < w.val.symm t := hxt.lt_of_ne hne
      exact h₂ x hsx (by omega)

namespace IsPromotionChain

variable {c : List P}

/-- The three descriptions of promotion by sliding, for the whole sliding chain. -/
private theorem symm_val_promotion (hc : w.IsPromotionChain c) :
    (c.IsChain fun s t => ((promotion P n w).val.symm s : ℕ) + 1 = w.val.symm t) ∧
      (∀ t ∈ c.getLast?, ((promotion P n w).val.symm t : ℕ) + 1 = n) ∧
      ∀ t ∉ c, ((promotion P n w).val.symm t : ℕ) + 1 = w.val.symm t := by
  obtain _ | ⟨s, c⟩ := c
  · exact absurd rfl hc.ne_nil
  have hs : (w.val.symm s : ℕ) = 0 := hc.head s (by simp)
  obtain ⟨h₁, h₂, h₃⟩ := symm_val_promotion_of_isChain (by simp [hs]) hc.step hc.last
  refine ⟨h₁, h₂, fun t ht => h₃ t ht ?_⟩
  have : (w.val.symm t : ℕ) ≠ w.val.symm s := fun h => by
    simp [w.val.symm.injective (Fin.ext h)] at ht
  exact Fin.lt_def.2 (by omega)

/-- **Promotion by sliding**: each element of the sliding chain takes the position of the next one,
lowered by one. -/
theorem symm_val_promotion_getElem (hc : w.IsPromotionChain c) {k : ℕ} (hk : k + 1 < c.length) :
    ((promotion P n w).val.symm c[k] : ℕ) + 1 = w.val.symm c[k + 1] :=
  List.isChain_iff_getElem.1 hc.symm_val_promotion.1 k hk

/-- **Promotion by sliding**: the last element of the sliding chain goes to the last position. -/
theorem symm_val_promotion_of_mem_getLast? (hc : w.IsPromotionChain c) {t : P}
    (ht : t ∈ c.getLast?) : ((promotion P n w).val.symm t : ℕ) + 1 = n :=
  hc.symm_val_promotion.2.1 t ht

/-- **Promotion by sliding**: an element off the sliding chain moves down by one position. -/
theorem symm_val_promotion_of_notMem (hc : w.IsPromotionChain c) {t : P} (ht : t ∉ c) :
    ((promotion P n w).val.symm t : ℕ) + 1 = w.val.symm t :=
  hc.symm_val_promotion.2.2 t ht

end IsPromotionChain

end LinExt

end TauCeti
