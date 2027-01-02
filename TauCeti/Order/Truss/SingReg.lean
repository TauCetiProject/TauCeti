/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.OneTruss
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Fin.Parity
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.CardIntervalMod

/-!
# Singular and regular elements of a 1-truss

The singular elements of a 1-truss are its points, of dimension `0`, and the regular elements
are its open intervals, of dimension `1`. Because a strict face relation runs from a regular
element to a singular one, each of these two sets is an antichain for the face order. Both are
chains for the frame order, and the two dimensions alternate along that order
(`OneTruss.dim_ne_of_covBy`).

A finite nonempty 1-truss is *closed* when both frame-endpoints are singular, *open* when both
are regular, and *half-open* otherwise. It is closed with `#sing T − #reg T = 1`, or open
with `−1`, or half-open with `0`.

* `OneTruss.isAntichain_sing`, `OneTruss.isAntichain_reg`: singular and regular elements are
  antichains for the face order.
* `OneTruss.isChain_toFrame_sing`, `OneTruss.isChain_toFrame_reg`: they are chains for the
  frame order.
* `OneTruss.IsClosed`, `OneTruss.IsOpen`, `OneTruss.IsHalfOpen`: the three endpoint types, with
  `OneTruss.isClosed_iff_odd_card_and_endMin_mem_sing` and
  `OneTruss.isOpen_iff_odd_card_and_endMin_mem_reg`.
* `OneTruss.ncard_sing_sub_ncard_reg`: `T` is closed with `#sing T − #reg T = 1`, or open with
  `−1`, or half-open with `0`.
* `OneTruss.openSingEquivFin`: the singular elements of an open 1-truss with `2k + 1` elements,
  numbered in the frame order.
* `OneTruss.card_eq_two_mul_card_sing_add_one`: an open 1-truss with `k` singular elements has
  `2k + 1` elements.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Terminology 2.12 and Remark 2.13.
-/

public section

namespace TauCeti

namespace OneTruss

universe u

variable {T : Type u} [PartialOrder T]

/-! ### Antichains, chains and alternation -/

/-- Singular elements of a 1-truss form an antichain for the face order: a strict face relation
runs from a regular element to a singular one. -/
lemma isAntichain_sing (t : OneTruss T) : IsAntichain (· ≤ ·) t.sing := by
  intro a ha b _hb hne hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact (hne rfl).elim
  · exact notMem_reg_iff.2 ha (t.mem_reg_of_lt hlt)

/-- Regular elements of a 1-truss form an antichain for the face order. -/
lemma isAntichain_reg (t : OneTruss T) : IsAntichain (· ≤ ·) t.reg := by
  intro a _ha b hb hne hle
  rcases hle.eq_or_lt with rfl | hlt
  · exact (hne rfl).elim
  · exact notMem_sing_iff.2 hb (t.mem_sing_of_lt hlt)

/-- Singular elements form a chain for the frame order. -/
lemma isChain_toFrame_sing (t : OneTruss T) :
    IsChain (· ≤ ·) (t.toFrame '' t.sing) :=
  isChain_of_trichotomous _

/-- Regular elements form a chain for the frame order. -/
lemma isChain_toFrame_reg (t : OneTruss T) :
    IsChain (· ≤ ·) (t.toFrame '' t.reg) :=
  isChain_of_trichotomous _

/-! ### Endpoint types -/

section Endpoints

variable [Fintype T] [Nonempty T]

/-- A finite nonempty 1-truss is **closed** when both frame-endpoints are singular. -/
def IsClosed (t : OneTruss T) : Prop :=
  t.endMin ∈ t.sing ∧ t.endMax ∈ t.sing

/-- A finite nonempty 1-truss is **open** when both frame-endpoints are regular. -/
def IsOpen (t : OneTruss T) : Prop :=
  t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg

/-- A finite nonempty 1-truss is **half-open** when its two frame-endpoints have different
dimensions. -/
def IsHalfOpen (t : OneTruss T) : Prop :=
  (t.endMin ∈ t.sing ∧ t.endMax ∈ t.reg) ∨ (t.endMin ∈ t.reg ∧ t.endMax ∈ t.sing)

lemma isClosed_def (t : OneTruss T) :
    t.IsClosed ↔ t.endMin ∈ t.sing ∧ t.endMax ∈ t.sing :=
  Iff.rfl

lemma isOpen_def (t : OneTruss T) :
    t.IsOpen ↔ t.endMin ∈ t.reg ∧ t.endMax ∈ t.reg :=
  Iff.rfl

lemma isHalfOpen_def (t : OneTruss T) :
    t.IsHalfOpen ↔
      (t.endMin ∈ t.sing ∧ t.endMax ∈ t.reg) ∨ (t.endMin ∈ t.reg ∧ t.endMax ∈ t.sing) :=
  Iff.rfl

lemma isClosed_iff (t : OneTruss T) :
    t.IsClosed ↔ t.dim t.endMin = 0 ∧ t.dim t.endMax = 0 := by
  simp [IsClosed, mem_sing_iff]

lemma isOpen_iff (t : OneTruss T) :
    t.IsOpen ↔ t.dim t.endMin = 1 ∧ t.dim t.endMax = 1 := by
  simp [IsOpen, mem_reg_iff]

lemma IsClosed.endMin_mem_sing {t : OneTruss T} (h : t.IsClosed) : t.endMin ∈ t.sing :=
  h.1

lemma IsClosed.endMax_mem_sing {t : OneTruss T} (h : t.IsClosed) : t.endMax ∈ t.sing :=
  h.2

lemma IsOpen.endMin_mem_reg {t : OneTruss T} (h : t.IsOpen) : t.endMin ∈ t.reg :=
  h.1

lemma IsOpen.endMax_mem_reg {t : OneTruss T} (h : t.IsOpen) : t.endMax ∈ t.reg :=
  h.2

/-- The frame-maximum of a finite nonempty 1-truss is singular exactly when the number of
elements is odd and the frame-minimum is singular, or the number of elements is even and the
frame-minimum is regular. -/
lemma endMax_mem_sing_iff (t : OneTruss T) :
    t.endMax ∈ t.sing ↔ (Fintype.card T % 2 = 1 ↔ t.endMin ∈ t.sing) := by
  have hval := t.val_dim_endMax
  have hmin := (t.dim t.endMin).isLt
  have hcard : 0 < Fintype.card T := Fintype.card_pos
  simp only [mem_sing_iff, Fin.ext_iff, Fin.val_zero]
  constructor
  · intro hmax
    rw [hmax] at hval
    omega
  · intro hiff
    omega

/-- The frame-maximum is regular exactly when the number of elements is odd and the
frame-minimum is regular, or the number of elements is even and the frame-minimum is
singular. -/
lemma endMax_mem_reg_iff (t : OneTruss T) :
    t.endMax ∈ t.reg ↔ (Fintype.card T % 2 = 1 ↔ t.endMin ∈ t.reg) := by
  have hval := t.val_dim_endMax
  have hmin := (t.dim t.endMin).isLt
  have hmax := (t.dim t.endMax).isLt
  have hcard : 0 < Fintype.card T := Fintype.card_pos
  simp only [mem_reg_iff, Fin.ext_iff, Fin.val_one]
  constructor
  · intro hreg
    rw [hreg] at hval
    omega
  · intro hiff
    omega

/-- A finite nonempty 1-truss is closed exactly when it has an odd number of elements and a
singular frame-minimum. -/
lemma isClosed_iff_odd_card_and_endMin_mem_sing (t : OneTruss T) :
    t.IsClosed ↔ Odd (Fintype.card T) ∧ t.endMin ∈ t.sing := by
  simp only [IsClosed, t.endMax_mem_sing_iff, Nat.odd_iff]
  tauto

/-- A finite nonempty 1-truss is open exactly when it has an odd number of elements and a
regular frame-minimum. -/
lemma isOpen_iff_odd_card_and_endMin_mem_reg (t : OneTruss T) :
    t.IsOpen ↔ Odd (Fintype.card T) ∧ t.endMin ∈ t.reg := by
  simp only [IsOpen, t.endMax_mem_reg_iff, Nat.odd_iff]
  tauto

/-- A finite nonempty 1-truss is half-open exactly when it has an even number of elements. -/
lemma isHalfOpen_iff_even_card (t : OneTruss T) :
    t.IsHalfOpen ↔ Even (Fintype.card T) := by
  have hmin := (t.dim t.endMin).isLt
  simp only [IsHalfOpen, mem_sing_iff, mem_reg_iff, t.endMax_mem_sing_iff, t.endMax_mem_reg_iff,
    Nat.even_iff]
  omega

/-- Every finite nonempty 1-truss is closed, open, or half-open. -/
lemma isClosed_or_isOpen_or_isHalfOpen (t : OneTruss T) :
    t.IsClosed ∨ t.IsOpen ∨ t.IsHalfOpen := by
  by_cases hodd : Odd (Fintype.card T)
  · by_cases hmin : t.endMin ∈ t.sing
    · exact Or.inl ((t.isClosed_iff_odd_card_and_endMin_mem_sing).2 ⟨hodd, hmin⟩)
    · exact Or.inr <| Or.inl (
      (t.isOpen_iff_odd_card_and_endMin_mem_reg).2 ⟨hodd, notMem_sing_iff.1 hmin⟩)
  · exact Or.inr <| Or.inr <| (t.isHalfOpen_iff_even_card).2 (Nat.not_odd_iff_even.1 hodd)

lemma IsClosed.not_isOpen {t : OneTruss T} (h : t.IsClosed) : ¬ t.IsOpen := by
  intro ho
  exact notMem_reg_iff.2 h.1 ho.1

lemma IsClosed.not_isHalfOpen {t : OneTruss T} (h : t.IsClosed) : ¬ t.IsHalfOpen := by
  intro hh
  exact (Nat.not_even_iff_odd.2 (t.isClosed_iff_odd_card_and_endMin_mem_sing.1 h).1)
    ((t.isHalfOpen_iff_even_card).1 hh)

lemma IsOpen.not_isHalfOpen {t : OneTruss T} (h : t.IsOpen) : ¬ t.IsHalfOpen := by
  intro hh
  exact (Nat.not_even_iff_odd.2 (t.isOpen_iff_odd_card_and_endMin_mem_reg.1 h).1)
    ((t.isHalfOpen_iff_even_card).1 hh)

end Endpoints

/-! ### Counting singular and regular elements -/

/-- The number of singular elements plus the number of regular elements is the number of
elements of a finite 1-truss. -/
lemma ncard_sing_add_ncard_reg [Finite T] (t : OneTruss T) :
    t.sing.ncard + t.reg.ncard = Nat.card T := by
  rw [← Set.ncard_add_ncard_compl t.sing, compl_sing]

/-- The number of singular elements of the coordinate 1-truss `𝕋(n, d)`. -/
lemma ncard_sing_coord (n : ℕ) (d : Fin 2) :
    (coord n d).sing.ncard = if d = 0 then (n + 1) / 2 else n / 2 := by
  classical
  have hcard : (coord n d).sing.ncard =
      ((Finset.range n).filter fun k => ((d : ℕ) + k) % 2 = 0).card := by
    rw [Set.ncard_eq_toFinset_card']
    refine Finset.card_bij (fun x _ => (Coord.toFin x : ℕ)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_toFinset, mem_sing_iff,
        Fin.ext_iff, val_coord_dim, Fin.val_zero] at hx ⊢
      exact ⟨(Coord.toFin x).isLt, hx⟩
    · intro x _ y _ hxy
      exact Coord.toFin.injective (Fin.ext hxy)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨Coord.toFin.symm ⟨k, hk.1⟩, ?_, by simp⟩
      simp only [Set.mem_toFinset, mem_sing_iff, Fin.ext_iff, val_coord_dim, Fin.val_zero,
        Equiv.apply_symm_apply]
      exact hk.2
  have hmod : ((Finset.range n).filter fun k => ((d : ℕ) + k) % 2 = 0) =
      ((Finset.range n).filter fun k => k ≡ (if d = 0 then 0 else 1) [MOD 2]) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    apply and_congr_right
    intro _
    rw [Nat.ModEq]
    have hd := d.isLt
    split_ifs with hd0
    · have hd' : (d : ℕ) = 0 := congrArg Fin.val hd0
      rw [hd']
      omega
    · have hd1 : (d : ℕ) = 1 := by omega
      rw [hd1]
      omega
  rw [hcard, hmod, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card (r := 2) (b := n) (v := if d = 0 then 0 else 1) (by decide)]
  split_ifs <;> omega

/-- An isomorphism of 1-trusses preserves the number of singular elements. -/
lemma Iso.ncard_sing {S : Type*} [PartialOrder S] {t : OneTruss T} {s : OneTruss S}
    (f : t.Iso s) : t.sing.ncard = s.sing.ncard :=
  Set.ncard_congr' <| Equiv.subtypeEquiv f.toOrderIso.toEquiv fun _ => f.apply_mem_sing_iff.symm

/-- An isomorphism of 1-trusses preserves the number of regular elements. -/
lemma Iso.ncard_reg {S : Type*} [PartialOrder S] {t : OneTruss T} {s : OneTruss S}
    (f : t.Iso s) : t.reg.ncard = s.reg.ncard :=
  Set.ncard_congr' <| Equiv.subtypeEquiv f.toOrderIso.toEquiv fun _ => f.apply_mem_reg_iff.symm

variable [Fintype T] [Nonempty T]

/-- The number of singular elements of a finite nonempty 1-truss, from the dimension of the
frame-minimum. -/
lemma ncard_sing (t : OneTruss T) :
    t.sing.ncard = if t.dim t.endMin = 0 then (Fintype.card T + 1) / 2 else Fintype.card T / 2 := by
  rw [t.isoCoord.ncard_sing, ncard_sing_coord]

/-- The number of regular elements of a finite nonempty 1-truss, from the dimension of the
frame-minimum. -/
lemma ncard_reg (t : OneTruss T) :
    t.reg.ncard = if t.dim t.endMin = 1 then (Fintype.card T + 1) / 2 else Fintype.card T / 2 := by
  have hsum := t.ncard_sing_add_ncard_reg
  have hsing := t.ncard_sing
  have hcard : Nat.card T = Fintype.card T := Nat.card_eq_fintype_card
  have hmin := (t.dim t.endMin).isLt
  rw [hcard] at hsum
  split_ifs at hsing ⊢ <;> omega

/-- **Counting singular and regular elements.** A finite nonempty 1-truss is closed with
`#sing T − #reg T = 1`, or open with `#sing T − #reg T = −1`, or half-open with
`#sing T − #reg T = 0`. -/
theorem ncard_sing_sub_ncard_reg (t : OneTruss T) :
    t.IsClosed ∧ (t.sing.ncard : ℤ) - t.reg.ncard = 1 ∨
      t.IsOpen ∧ (t.sing.ncard : ℤ) - t.reg.ncard = -1 ∨
        t.IsHalfOpen ∧ (t.sing.ncard : ℤ) - t.reg.ncard = 0 := by
  have hsing := t.ncard_sing
  have hreg := t.ncard_reg
  have hmin := (t.dim t.endMin).isLt
  rcases t.isClosed_or_isOpen_or_isHalfOpen with hcl | hop | hhalf
  · obtain ⟨k, hk⟩ := (t.isClosed_iff_odd_card_and_endMin_mem_sing.1 hcl).1
    have h0 : t.dim t.endMin = 0 := mem_sing_iff.1
      (t.isClosed_iff_odd_card_and_endMin_mem_sing.1 hcl).2
    rw [ite_eq_left h0] at hsing
    rw [ite_eq_right (by omega : ¬ t.dim t.endMin = 1)] at hreg
    exact Or.inl ⟨hcl, by omega⟩
  · obtain ⟨k, hk⟩ := (t.isOpen_iff_odd_card_and_endMin_mem_reg.1 hop).1
    have h1 : t.dim t.endMin = 1 := mem_reg_iff.1 (t.isOpen_iff_odd_card_and_endMin_mem_reg.1 hop).2
    rw [ite_eq_right (by omega : ¬ t.dim t.endMin = 0)] at hsing
    rw [ite_eq_left h1] at hreg
    exact Or.inr <| Or.inl ⟨hop, by omega⟩
  · obtain ⟨k, hk⟩ := (t.isHalfOpen_iff_even_card.1 hhalf)
    refine Or.inr <| Or.inr ⟨hhalf, ?_⟩
    split_ifs at hsing hreg <;> omega

end OneTruss

namespace OneTruss

variable {T : Type*} [PartialOrder T] {t : OneTruss T}

/-! ### Open 1-trusses -/

/-- An open 1-truss has no singular frame-minimum. -/
lemma endMin_notMem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMin ∉ t.sing :=
  notMem_sing_iff.2 h.1

/-- An open 1-truss has no singular frame-maximum. -/
lemma endMax_notMem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) :
    t.endMax ∉ t.sing :=
  notMem_sing_iff.2 h.2

/-- No singular element of an open 1-truss is the frame-minimum. -/
lemma not_isMin_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMin (t.toFrame (a : T)) := fun ha =>
  endMin_notMem_sing_of_isOpen h <| (t.isMin_toFrame_iff.1 ha) ▸ a.property

/-- No singular element of an open 1-truss is the frame-maximum. -/
lemma not_isMax_toFrame_of_mem_sing_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen)
    {a : t.sing} : ¬ IsMax (t.toFrame (a : T)) := fun ha =>
  endMax_notMem_sing_of_isOpen h <| (t.isMax_toFrame_iff.1 ha) ▸ a.property

/-- An open coordinate 1-truss is `𝕋(n, 1)` with `n` odd. -/
@[simp]
lemma isOpen_coord_iff {n : ℕ} {d : Fin 2} [NeZero n] :
    (coord n d).IsOpen ↔ d = 1 ∧ Odd n := by
  rw [isOpen_iff_odd_card_and_endMin_mem_reg, mem_reg_iff, coord_dim_endMin, Coord.card, and_comm]

/-! ### Singular elements of an open 1-truss -/

/-- In a 1-truss whose frame-minimum is regular, an element is singular exactly when its frame
position is odd. -/
lemma mem_sing_iff_odd_framePos [Fintype T] [Nonempty T] (h : t.endMin ∈ t.reg) {a : T} :
    a ∈ t.sing ↔ Odd (t.framePos (t.toFrame a) : ℕ) := by
  have hdim : t.dim t.endMin = 1 := mem_reg_iff.1 h
  rw [mem_sing_iff, ← Fin.val_eq_zero_iff, t.val_dim_eq_add_framePos_mod_two, hdim]
  simp only [Nat.odd_iff, Fin.val_one]
  omega

/-- In a 1-truss whose frame-minimum is regular, an element is regular exactly when its frame
position is even. -/
lemma mem_reg_iff_even_framePos [Fintype T] [Nonempty T] (h : t.endMin ∈ t.reg) {a : T} :
    a ∈ t.reg ↔ Even (t.framePos (t.toFrame a) : ℕ) := by
  rw [← notMem_sing_iff, t.mem_sing_iff_odd_framePos h, Nat.odd_iff, Nat.even_iff]
  omega

/-- Numbering of the singular elements of an open 1-truss with `2k + 1` elements. -/
noncomputable def openSingEquivFin [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : t.sing ≃ Fin k :=
  Equiv.trans
    ((((t.toFrame.trans t.framePos.toEquiv).trans (finCongr hk)).subtypeEquiv
        fun _ => t.mem_sing_iff_odd_framePos h.1) :
      t.sing ≃ {i : Fin (2 * k + 1) // Odd (i : ℕ)})
    ((Fin.oddFinEquiv (2 * k + 1)).trans
      (finCongr (by omega : (2 * k + 1) / 2 = k)))

/-- An open 1-truss with `2k + 1` elements has `k` singular elements. -/
lemma card_sing_of_card_eq [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) : Nat.card t.sing = k := by
  rw [Nat.card_congr (t.openSingEquivFin h hk), Nat.card_fin]

/-- An open 1-truss has odd cardinality. -/
lemma odd_card_of_isOpen [Fintype T] [Nonempty T] (h : t.IsOpen) : Odd (Fintype.card T) :=
  (t.isOpen_iff_odd_card_and_endMin_mem_reg.1 h).1

/-- An open 1-truss with `k` singular elements has `2k + 1` elements. -/
lemma card_eq_two_mul_card_sing_add_one [Fintype T] [Nonempty T] (h : t.IsOpen) :
    Fintype.card T = 2 * Nat.card t.sing + 1 := by
  obtain ⟨k, hk⟩ := t.odd_card_of_isOpen h
  have hcard : Fintype.card T = 2 * k + 1 := by omega
  rw [hcard, t.card_sing_of_card_eq h hcard]

/-- The numbering of a singular element of an open 1-truss is half its frame position. -/
@[simp]
lemma val_openSingEquivFin [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) (a : t.sing) :
    (t.openSingEquivFin h hk a : ℕ) = (t.framePos (t.toFrame a.val) : ℕ) / 2 := by
  simp only [openSingEquivFin, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    Fin.oddFinEquiv_apply]
  -- The restricted equivalence applies the composed frame equivalences by definition.
  rfl

/-- The `i`-th singular element of an open 1-truss has frame position `2i + 1`. -/
@[simp]
lemma framePos_openSingEquivFin_symm [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) (i : Fin k) :
    (t.framePos (t.toFrame ((t.openSingEquivFin h hk).symm i).val) : ℕ) = 2 * i + 1 := by
  have hodd := (t.mem_sing_iff_odd_framePos h.1).1 ((t.openSingEquivFin h hk).symm i).property
  have hval := t.val_openSingEquivFin h hk ((t.openSingEquivFin h hk).symm i)
  rw [Equiv.apply_symm_apply] at hval
  rw [Nat.odd_iff] at hodd
  omega

/-- The numbering of singular elements of an open 1-truss is monotone for the frame order. -/
lemma openSingEquivFin_le_iff [Fintype T] [Nonempty T] (h : t.IsOpen) {k : ℕ}
    (hk : Fintype.card T = 2 * k + 1) {a b : t.sing} :
    t.openSingEquivFin h hk a ≤ t.openSingEquivFin h hk b ↔
      t.toFrame a.val ≤ t.toFrame b.val := by
  have ha := (t.mem_sing_iff_odd_framePos h.1).1 a.property
  have hb := (t.mem_sing_iff_odd_framePos h.1).1 b.property
  rw [Fin.le_iff_val_le_val, val_openSingEquivFin, val_openSingEquivFin, ← t.framePos.le_iff_le,
    Fin.le_iff_val_le_val]
  rw [Nat.odd_iff] at ha hb
  omega

end OneTruss

end TauCeti
