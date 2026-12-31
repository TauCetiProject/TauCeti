/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.OneTruss
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Order.Atoms.Finite

/-!
# Singular and regular elements of a 1-truss

The singular elements of a 1-truss are its points, of dimension `0`, and the regular elements
are its open intervals, of dimension `1`. Because a strict face relation runs from a regular
element to a singular one, each of these two sets is an antichain for the face order. Both are
chains for the frame order, and the two dimensions alternate along that order.

A finite nonempty 1-truss is *closed* when both frame-endpoints are singular, *open* when both
are regular, and *half-open* otherwise. The difference `#sing T − #reg T` is then `1`, `−1` or
`0` accordingly.

* `OneTruss.isAntichain_sing`, `OneTruss.isAntichain_reg`: singular and regular elements are
  antichains for the face order.
* `OneTruss.isChain_toFrame_sing`, `OneTruss.isChain_toFrame_reg`: they are chains for the
  frame order.
* `OneTruss.exists_reg_between`: any two distinct elements of a finite 1-truss have a regular
  element between them in the frame order, possibly one of the two.
* `OneTruss.IsClosed`, `OneTruss.IsOpen`, `OneTruss.IsHalfOpen`: the three endpoint types, with
  `OneTruss.isClosed_iff_odd_card` and `OneTruss.isOpen_iff_odd_card`.
* `OneTruss.ncard_sing_sub_ncard_reg`: `#sing T − #reg T` is `1`, `−1` or `0` as `T` is closed,
  open or half-open.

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

/-- The image of a set of elements of a 1-truss in the frame order is a chain, because the
frame order is linear. -/
lemma isChain_toFrame (t : OneTruss T) (s : Set T) :
    IsChain (· ≤ ·) (t.toFrame '' s) :=
  isChain_of_trichotomous _

/-- Singular elements form a chain for the frame order. -/
lemma isChain_toFrame_sing (t : OneTruss T) :
    IsChain (· ≤ ·) (t.toFrame '' t.sing) :=
  t.isChain_toFrame _

/-- Regular elements form a chain for the frame order. -/
lemma isChain_toFrame_reg (t : OneTruss T) :
    IsChain (· ≤ ·) (t.toFrame '' t.reg) :=
  t.isChain_toFrame _

/-- Frame-adjacent elements of a 1-truss have opposite types: one is singular and the other
regular. -/
lemma xor_mem_sing_of_covBy (t : OneTruss T) {a b : T} (h : t.toFrame a ⋖ t.toFrame b) :
    Xor (a ∈ t.sing) (b ∈ t.sing) := by
  have hne := t.dim_ne_of_covBy h
  rw [xor_iff_iff_not, mem_sing_iff, mem_sing_iff]
  omega

section Finite

variable [Finite T]

/-- In a finite 1-truss, any two distinct elements have a regular element between them in the
frame order, possibly one of the two. -/
lemma exists_reg_between (t : OneTruss T) {a b : T} (h : t.toFrame a < t.toFrame b) :
    ∃ c : t.reg, t.toFrame a ≤ t.toFrame c ∧ t.toFrame c ≤ t.toFrame b := by
  by_cases ha : a ∈ t.reg
  · exact ⟨⟨a, ha⟩, le_rfl, h.le⟩
  obtain ⟨c, hac, hcb⟩ := exists_covBy_le_of_lt h
  obtain ⟨c, rfl⟩ := t.toFrame.surjective c
  exact ⟨⟨c, t.mem_reg_of_mem_sing_of_covBy (notMem_reg_iff.1 ha) (Or.inl hac)⟩, hac.le, hcb⟩

end Finite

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
lemma mem_sing_endMax_iff (t : OneTruss T) :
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
lemma mem_reg_endMax_iff (t : OneTruss T) :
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
lemma isClosed_iff_odd_card (t : OneTruss T) :
    t.IsClosed ↔ Odd (Fintype.card T) ∧ t.endMin ∈ t.sing := by
  simp only [IsClosed, t.mem_sing_endMax_iff, Nat.odd_iff]
  tauto

/-- A finite nonempty 1-truss is open exactly when it has an odd number of elements and a
regular frame-minimum. -/
lemma isOpen_iff_odd_card (t : OneTruss T) :
    t.IsOpen ↔ Odd (Fintype.card T) ∧ t.endMin ∈ t.reg := by
  simp only [IsOpen, t.mem_reg_endMax_iff, Nat.odd_iff]
  tauto

/-- A finite nonempty 1-truss is half-open exactly when it has an even number of elements. -/
lemma isHalfOpen_iff_even_card (t : OneTruss T) :
    t.IsHalfOpen ↔ Even (Fintype.card T) := by
  have hmin := (t.dim t.endMin).isLt
  simp only [IsHalfOpen, mem_sing_iff, mem_reg_iff, t.mem_sing_endMax_iff, t.mem_reg_endMax_iff,
    Nat.even_iff]
  omega

/-- Every finite nonempty 1-truss is closed, open, or half-open. -/
lemma isClosed_or_isOpen_or_isHalfOpen (t : OneTruss T) :
    t.IsClosed ∨ t.IsOpen ∨ t.IsHalfOpen := by
  by_cases hodd : Odd (Fintype.card T)
  · by_cases hmin : t.endMin ∈ t.sing
    · exact Or.inl ((t.isClosed_iff_odd_card).2 ⟨hodd, hmin⟩)
    · exact Or.inr <| Or.inl ((t.isOpen_iff_odd_card).2 ⟨hodd, notMem_sing_iff.1 hmin⟩)
  · exact Or.inr <| Or.inr <| (t.isHalfOpen_iff_even_card).2 (Nat.not_odd_iff_even.1 hodd)

lemma IsClosed.not_isOpen {t : OneTruss T} (h : t.IsClosed) : ¬ t.IsOpen := by
  intro ho
  exact notMem_reg_iff.2 h.1 ho.1

lemma IsClosed.not_isHalfOpen {t : OneTruss T} (h : t.IsClosed) : ¬ t.IsHalfOpen := by
  intro hh
  exact (Nat.not_even_iff_odd.2 (t.isClosed_iff_odd_card.1 h).1)
    ((t.isHalfOpen_iff_even_card).1 hh)

lemma IsOpen.not_isHalfOpen {t : OneTruss T} (h : t.IsOpen) : ¬ t.IsHalfOpen := by
  intro hh
  exact (Nat.not_even_iff_odd.2 (t.isOpen_iff_odd_card.1 h).1)
    ((t.isHalfOpen_iff_even_card).1 hh)

/-- A singular element of a finite open 1-truss has a regular element strictly below it in the
face order. -/
lemma exists_reg_lt_of_mem_sing_of_isOpen (t : OneTruss T) (hopen : t.IsOpen) {a : T}
    (ha : a ∈ t.sing) : ∃ b, b < a ∧ b ∈ t.reg := by
  have hne : a ≠ t.endMin := by
    intro h
    exact notMem_reg_iff.2 ha (h ▸ hopen.endMin_mem_reg)
  obtain ⟨b, hb⟩ := t.exists_lt_of_mem_sing ha hne
  exact ⟨b, hb, t.mem_reg_of_lt hb⟩

/-- A regular element of a finite closed 1-truss has a singular element strictly above it in
the face order. -/
lemma exists_sing_gt_of_mem_reg_of_isClosed (t : OneTruss T) (hcl : t.IsClosed) {a : T}
    (ha : a ∈ t.reg) : ∃ b, a < b ∧ b ∈ t.sing := by
  have hne : a ≠ t.endMin := by
    intro h
    exact notMem_sing_iff.2 ha (h ▸ hcl.endMin_mem_sing)
  obtain ⟨b, hb⟩ := t.exists_gt_of_mem_reg ha hne
  exact ⟨b, hb, t.mem_sing_of_lt hb⟩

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
    simp only [Finset.mem_filter, Finset.mem_range, Nat.ModEq]
    have hd := d.isLt
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hd1 : (d : ℕ) = 1 := by
        have : d ≠ 0 := hd0
        omega
      simp [hd0, hd1]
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
  by_cases h0 : t.dim t.endMin = 0
  · simp [h0] at hsing ⊢
    omega
  · have h1 : t.dim t.endMin = 1 := by omega
    simp [h1] at hsing ⊢
    omega

/-- **Counting singular and regular elements.** In a finite nonempty 1-truss, `#sing T − #reg T`
is `1` if `T` is closed, `−1` if `T` is open, and `0` if `T` is half-open. -/
theorem ncard_sing_sub_ncard_reg (t : OneTruss T) :
    t.IsClosed ∧ (t.sing.ncard : ℤ) - t.reg.ncard = 1 ∨
      t.IsOpen ∧ (t.sing.ncard : ℤ) - t.reg.ncard = -1 ∨
        t.IsHalfOpen ∧ (t.sing.ncard : ℤ) - t.reg.ncard = 0 := by
  have hsing := t.ncard_sing
  have hreg := t.ncard_reg
  have hmin := (t.dim t.endMin).isLt
  rcases t.isClosed_or_isOpen_or_isHalfOpen with hcl | hop | hhalf
  · obtain ⟨k, hk⟩ := (t.isClosed_iff_odd_card.1 hcl).1
    have h0 : t.dim t.endMin = 0 := mem_sing_iff.1 (t.isClosed_iff_odd_card.1 hcl).2
    have hs : t.sing.ncard = k + 1 := by simp [hsing, h0, hk]; omega
    have hr : t.reg.ncard = k := by simp [hreg, h0, hk]; omega
    exact Or.inl ⟨hcl, by simp [hs, hr]⟩
  · obtain ⟨k, hk⟩ := (t.isOpen_iff_odd_card.1 hop).1
    have h1 : t.dim t.endMin = 1 := mem_reg_iff.1 (t.isOpen_iff_odd_card.1 hop).2
    have hs : t.sing.ncard = k := by simp [hsing, h1, hk]; omega
    have hr : t.reg.ncard = k + 1 := by simp [hreg, h1, hk]; omega
    exact Or.inr <| Or.inl ⟨hop, by simp [hs, hr]⟩
  · obtain ⟨k, hk⟩ := (t.isHalfOpen_iff_even_card.1 hhalf)
    refine Or.inr <| Or.inr ⟨hhalf, ?_⟩
    by_cases h0 : t.dim t.endMin = 0
    · have hs : t.sing.ncard = k := by simp [hsing, h0, hk]; omega
      have hr : t.reg.ncard = k := by simp [hreg, h0, hk]; omega
      simp [hs, hr]
    · have h1 : t.dim t.endMin = 1 := by omega
      have hs : t.sing.ncard = k := by simp [hsing, h1, hk]; omega
      have hr : t.reg.ncard = k := by simp [hreg, h1, hk]; omega
      simp [hs, hr]

end OneTruss

end TauCeti
