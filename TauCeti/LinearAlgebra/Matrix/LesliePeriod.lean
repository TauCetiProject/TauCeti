/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Irreducible.CycleLengths
public import TauCeti.LinearAlgebra.Matrix.Leslie

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Irreducibility, period, and primitivity of Leslie matrices

For a Leslie matrix `leslie n f s` of size `n` with fertilities `f` and survival probabilities `s`,
the positive entries form arrows `0 → j` whenever `0 < f j` and descending arrows `j + 1 → j`
whenever `0 < s j` (`TauCeti.leslie_apply_pos_iff`).

Every simple directed cycle in this graph visits age class `0`, leaves it to some fertile class
`k - 1`, and descends back to `0` through the survival arrows `k - 1 → k - 2 → ⋯ → 0`. Hence the
simple cycle lengths of `leslie n f s` are characterized without any nonnegativity or
irreducibility assumption as the `k` with `1 ≤ k ≤ n`, `0 < f (k - 1)`, and `0 < s m` for all
`m < k - 1` (`TauCeti.mem_cycleLengths_leslie_iff`). Over a linearly ordered commutative semiring
with nonnegative survival probabilities, this set is precisely the support
`{a | 0 < leslieMaternity n f s a}` of the net maternity
(`TauCeti.cycleLengths_leslie_eq_setOf_leslieMaternity_pos`), and when all survival probabilities
are positive it simplifies to `{a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)}`
(`TauCeti.cycleLengths_leslie`).

From this cycle-length description we establish:

* **Irreducibility criterion** (`TauCeti.isIrreducible_leslie_iff`): for `n ≥ 1`, `leslie n f s` is
  irreducible if and only if `f a ≥ 0` for `a < n`, `s a > 0` for `a + 1 < n`, and `f (n - 1) > 0`.
* **Period without irreducibility** (`TauCeti.period_leslie_zero`, `TauCeti.period_leslie_of_le`):
  for any nonnegative Leslie matrix over a strictly ordered semiring, age class `0` — and every
  class at or below a reachable fertile class — has period equal to the gcd of the simple cycle
  lengths, i.e., the gcd of the support of `leslieMaternity n f s`.
* **Period of an irreducible Leslie matrix** (`TauCeti.period_leslie`): with nonnegative
  fertilities, positive survival probabilities, and a fertile last class, every age class has
  period `Nat.setGcd {a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)}`.
* **Primitivity criterion** (`TauCeti.isPrimitive_leslie_iff`,
  `TauCeti.isPrimitive_leslie_iff_setGcd_eq_one`, `TauCeti.isPrimitive_leslie_of_consecutive_pos`):
  for `n ≥ 1`, `leslie n f s` is primitive if and only if it is irreducible and the gcd of its
  fertile ages is `1`; in particular, two consecutive fertile age classes force primitivity.

## Main statements

* `TauCeti.leslie_apply_nonneg_iff`, `TauCeti.leslie_apply_pos_iff`: signs of entries of
  `leslie n f s`.
* `TauCeti.mem_cycleLengths_leslie_iff`, `TauCeti.cycleLengths_leslie`,
  `TauCeti.cycleLengths_leslie_eq_setOf_leslieMaternity_pos`: simple directed cycle lengths of
  `leslie n f s`.
* `TauCeti.isIrreducible_leslie_iff`, `TauCeti.isIrreducible_leslie`: exact characterization of
  irreducibility of Leslie matrices.
* `TauCeti.period_leslie_zero`, `TauCeti.period_leslie_zero_eq_setGcd_leslieMaternity`,
  `TauCeti.period_leslie_of_le`: period of class `0` and of reproductive classes without assuming
  irreducibility.
* `TauCeti.period_leslie`, `TauCeti.period_leslie_eq_setGcd_leslieMaternity`: period of every
  index of an irreducible Leslie matrix.
* `TauCeti.isPrimitive_leslie_iff`, `TauCeti.isPrimitive_leslie_iff_setGcd_eq_one`,
  `TauCeti.isPrimitive_leslie_of_consecutive_pos`: primitivity characterization for Leslie
  matrices.

## References

* B. Boldin, O. Diekmann, J. A. J. Metz, *Population growth in discrete time: a renewal equation
  oriented survey*, J. Difference Equ. Appl. (2023); arXiv:2306.09193v2, Section 3.1.
* C.-K. Li, H. Schneider, *Applications of Perron–Frobenius theory to population dynamics*,
  J. Math. Biol. 44 (2002); arXiv:math/0109008v1, Section 4.
-/

public section

open Finset Matrix

namespace TauCeti

variable {R : Type*}

section Entries

variable [AddZeroClass R] [Preorder R]

/-- A Leslie matrix is entrywise nonnegative whenever its active fertilities `f a` (`a < n`) and
active survival probabilities `s a` (`a + 1 < n`) are nonnegative. -/
theorem leslie_apply_nonneg {n : ℕ} {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a)
    (hs : ∀ a, a + 1 < n → 0 ≤ s a) (i j : Fin n) : 0 ≤ leslie n f s i j := by
  simp only [leslie_apply]
  split_ifs with hi hij
  · omega
  · simpa using hf j j.isLt
  · simpa using hs j (by omega)
  · simp

/-- A Leslie matrix is entrywise nonnegative if and only if its active fertilities and active
survival probabilities are nonnegative. -/
theorem leslie_apply_nonneg_iff (n : ℕ) (f s : ℕ → R) :
    (∀ i j, 0 ≤ leslie n f s i j) ↔ (∀ a < n, 0 ≤ f a) ∧ (∀ a, a + 1 < n → 0 ≤ s a) := by
  refine ⟨fun h => ⟨fun a ha => ?_, fun a ha => ?_⟩,
    fun ⟨hf, hs⟩ => leslie_apply_nonneg hf hs⟩
  · have := h ⟨0, Nat.zero_lt_of_lt ha⟩ ⟨a, ha⟩
    simpa [leslie_apply] using this
  · have := h ⟨a + 1, ha⟩ ⟨a, Nat.lt_of_succ_lt ha⟩
    simpa [leslie_apply] using this

/-- An entry `(i, j)` of `leslie n f s` is positive if and only if either `i = 0` and `0 < f j`,
or `i = j + 1` and `0 < s j`. -/
theorem leslie_apply_pos_iff (n : ℕ) (f s : ℕ → R) (i j : Fin n) :
    0 < leslie n f s i j ↔
      ((i : ℕ) = 0 ∧ 0 < f j) ∨ ((i : ℕ) = (j : ℕ) + 1 ∧ 0 < s j) := by
  simp only [leslie_apply]
  split_ifs with hi h1 h2
  · omega
  · simp [hi]
  · simp [h2]
  · simp [hi, h2]

end Entries

section CycleLengths

/-- Every positive-length closed walk along positive entries of a Leslie matrix visits class `0`:
otherwise every step strictly decreases the age index. -/
private theorem exists_val_eq_zero_of_leslie_cycle [AddZeroClass R] [Preorder R]
    {n k : ℕ} {f s : ℕ → R} (hk : 0 < k) {c : Fin k → Fin n}
    (hstep : ∀ t, 0 < leslie n f s (c t) (c (finRotate k t))) :
    ∃ t, (c t : ℕ) = 0 := by
  by_contra h
  push Not at h
  have hdec (t : Fin k) : (c t : ℕ) = (c (finRotate k t) : ℕ) + 1 := by
    rcases (leslie_apply_pos_iff n f s _ _).mp (hstep t) with ⟨h0, -⟩ | ⟨h1, -⟩
    · exact (h t h0).elim
    · exact h1
  have hsum : ∑ t : Fin k, (c t : ℕ) = ∑ t : Fin k, ((c (finRotate k t) : ℕ) + 1) :=
    sum_congr rfl fun t _ => hdec t
  rw [sum_add_distrib, Equiv.sum_comp (finRotate k) (fun t => (c t : ℕ)), sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega

/-- Canonical index for descending backward around a cycle of length `l + 1`:
`backIdx l 0 = 0`, and `backIdx l m = l + 1 - m` for `1 ≤ m ≤ l`. -/
private def backIdx (l m : ℕ) : Fin (l + 1) :=
  ⟨(l + 1 - m) % (l + 1), Nat.mod_lt _ l.succ_pos⟩

private theorem backIdx_succ_add_one {l m : ℕ} (hm : m + 1 ≤ l) :
    backIdx l (m + 1) + 1 = backIdx l m := by
  ext
  simp only [backIdx, Fin.val_add, Fin.val_one']
  have h1 : (l + 1 - (m + 1)) % (l + 1) = l + 1 - (m + 1) := Nat.mod_eq_of_lt (by omega)
  have h2 : 1 % (l + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]
  congr 1
  omega

/-- Tracing a simple cycle of `leslie n f s` backward from `d 0 = 0` forces `d (backIdx l m) = m`
and positive survival probabilities `s r` for all `r < m`. -/
private theorem leslie_cycle_backward [AddZeroClass R] [Preorder R]
    {n l : ℕ} {f s : ℕ → R} {d : Fin (l + 1) → Fin n} (hd : Function.Injective d)
    (hd0 : (d 0 : ℕ) = 0) (hstep : ∀ t, 0 < leslie n f s (d t) (d (t + 1))) :
    ∀ m ≤ l, (d (backIdx l m) : ℕ) = m ∧ ∀ r < m, 0 < s r := by
  intro m hm
  induction m with
  | zero =>
    refine ⟨?_, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    have h0 : backIdx l 0 = 0 := by
      ext
      simp [backIdx]
    rwa [h0]
  | succ m ih =>
    obtain ⟨ihval, ihs⟩ := ih (Nat.le_of_succ_le hm)
    have hne : backIdx l (m + 1) ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      simp only [backIdx, Fin.val_zero] at hv
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hdne : (d (backIdx l (m + 1)) : ℕ) ≠ 0 := by
      intro h
      exact hne (hd (Fin.ext (h.trans hd0.symm)))
    have hpos := hstep (backIdx l (m + 1))
    rw [backIdx_succ_add_one hm] at hpos
    rcases (leslie_apply_pos_iff n f s _ _).mp hpos with ⟨h0, -⟩ | ⟨hval, hs⟩
    · exact (hdne h0).elim
    · rw [ihval] at hval hs
      refine ⟨hval, fun r hr => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
      · exact ihs r hr
      · exact hs

/-- The explicit cycle `0 → l → l - 1 → ⋯ → 1 → 0` of length `l + 1` in `Fin n`. -/
private def leslieCycle {n l : ℕ} (hln : l + 1 ≤ n) (t : Fin (l + 1)) : Fin n :=
  ⟨(l + 1 - (t : ℕ)) % (l + 1), lt_of_lt_of_le (Nat.mod_lt _ l.succ_pos) hln⟩

private theorem leslieCycle_injective {n l : ℕ} (hln : l + 1 ≤ n) :
    Function.Injective (leslieCycle hln) := by
  intro t₁ t₂ h
  have hv := congrArg Fin.val h
  simp only [leslieCycle] at hv
  rcases Nat.eq_zero_or_pos (t₁ : ℕ) with h₁ | h₁ <;>
    rcases Nat.eq_zero_or_pos (t₂ : ℕ) with h₂ | h₂
  · exact Fin.ext (h₁.trans h₂.symm)
  · rw [h₁, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [h₂, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact Fin.ext (by omega)

private theorem leslieCycle_step [AddZeroClass R] [Preorder R] {n l : ℕ} {f s : ℕ → R}
    (hln : l + 1 ≤ n) (hf : 0 < f l) (hs : ∀ m < l, 0 < s m) (t : Fin (l + 1)) :
    0 < leslie n f s (leslieCycle hln t) (leslieCycle hln (t + 1)) := by
  rw [leslie_apply_pos_iff]
  rcases Nat.eq_zero_or_pos (t : ℕ) with ht | ht
  · left
    have h0 : (leslieCycle hln t : ℕ) = 0 := by simp [leslieCycle, ht]
    have h1 : (leslieCycle hln (t + 1) : ℕ) = l := by
      simp only [leslieCycle, Fin.val_add, ht, zero_add, Fin.val_one']
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp
      · have hmod : 1 % (l + 1) = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (by omega)
    exact ⟨h0, by rwa [h1]⟩
  · right
    have hcur : (leslieCycle hln t : ℕ) = l + 1 - (t : ℕ) := by
      simp only [leslieCycle]
      exact Nat.mod_eq_of_lt (by omega)
    have hnext : (leslieCycle hln (t + 1) : ℕ) = l - (t : ℕ) := by
      simp only [leslieCycle, Fin.val_add, Fin.val_one']
      have h1 : 1 % (l + 1) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t.isLt) with hlt | heq
      · have ht1 : ((t : ℕ) + 1) % (l + 1) = (t : ℕ) + 1 := Nat.mod_eq_of_lt (by omega)
        rw [ht1, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [heq, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.sub_self]
    refine ⟨by omega, ?_⟩
    rw [hnext]
    exact hs _ (by omega)

/-- **Characterization of the simple directed cycle lengths of a Leslie matrix.**
A positive integer `k` is the length of a simple directed cycle in the graph of positive entries
of `leslie n f s` if and only if `1 ≤ k ≤ n`, class `k - 1` has positive fertility `0 < f (k - 1)`,
and every earlier survival probability `s m` (`m < k - 1`) is positive. -/
theorem mem_cycleLengths_leslie_iff [AddZeroClass R] [Preorder R] (n : ℕ) (f s : ℕ → R) (k : ℕ) :
    k ∈ (leslie n f s).cycleLengths ↔
      0 < k ∧ k ≤ n ∧ 0 < f (k - 1) ∧ ∀ m < k - 1, 0 < s m := by
  rw [Matrix.mem_cycleLengths]
  constructor
  · rintro ⟨hk, c, hc, hstep⟩
    obtain ⟨t₀, ht₀⟩ := exists_val_eq_zero_of_leslie_cycle hk hstep
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let d : Fin (l + 1) → Fin n := fun t => c (t + t₀)
    have hd : Function.Injective d := hc.comp (add_left_injective t₀)
    have hd0 : (d 0 : ℕ) = 0 := by simpa [d] using ht₀
    have hdstep (t : Fin (l + 1)) : 0 < leslie n f s (d t) (d (t + 1)) := by
      have h := hstep (t + t₀)
      rw [finRotate_apply, add_right_comm] at h
      exact h
    obtain ⟨hlast, hs⟩ := leslie_cycle_backward hd hd0 hdstep l le_rfl
    have hback : backIdx l l = (0 : Fin (l + 1)) + 1 := by
      ext
      simp [backIdx]
    rw [hback] at hlast
    have hln : l + 1 ≤ n := by have := (d (0 + 1)).isLt; omega
    have hfl : 0 < f l := by
      rcases (leslie_apply_pos_iff n f s _ _).mp (hdstep 0) with ⟨-, hfl⟩ | ⟨hbad, -⟩
      · rwa [hlast] at hfl
      · omega
    exact ⟨l.succ_pos, hln, by simpa using hfl, by simpa using hs⟩
  · rintro ⟨hk, hkn, hf, hs⟩
    rcases k with _ | l
    · exact (lt_irrefl 0 hk).elim
    simp only [Nat.add_sub_cancel] at hf hs
    refine ⟨l.succ_pos, leslieCycle hkn, leslieCycle_injective hkn, fun t => ?_⟩
    rw [finRotate_apply]
    exact leslieCycle_step hkn hf hs t

/-- When all active survival probabilities are positive, the simple directed cycle lengths of
`leslie n f s` are exactly the fertile ages `1 ≤ a ≤ n` with `0 < f (a - 1)`. -/
theorem cycleLengths_leslie [AddZeroClass R] [Preorder R] {n : ℕ} {f s : ℕ → R}
    (hs : ∀ a, a + 1 < n → 0 < s a) :
    (leslie n f s).cycleLengths = {a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)} := by
  ext k
  rw [mem_cycleLengths_leslie_iff]
  exact ⟨fun ⟨hk, hkn, hf, _⟩ => ⟨hk, hkn, hf⟩,
    fun ⟨hk, hkn, hf⟩ => ⟨hk, hkn, hf, fun m hm => hs m (by omega)⟩⟩

/-- For a Leslie matrix with nonnegative active survival probabilities over a linearly ordered
commutative semiring, the simple directed cycle lengths coincide with the support
`{a | 0 < leslieMaternity n f s a}` of its net maternity. -/
theorem cycleLengths_leslie_eq_setOf_leslieMaternity_pos
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {f s : ℕ → R} (hs : ∀ a, a + 1 < n → 0 ≤ s a) :
    (leslie n f s).cycleLengths = {a | 0 < leslieMaternity n f s a} := by
  ext k
  rw [mem_cycleLengths_leslie_iff, Set.mem_ofPred_eq, leslieMaternity_def]
  split_ifs with hk
  · have hsurv : 0 ≤ survivorship s (k - 1) := by
      rw [survivorship_def]
      exact prod_nonneg fun m hm => hs m (by have := mem_range.mp hm; omega)
    constructor
    · rintro ⟨-, -, hfk, hsk⟩
      rw [survivorship_def]
      exact mul_pos hfk (prod_pos fun m hm => hsk m (mem_range.mp hm))
    · intro hpos
      have hfk : 0 < f (k - 1) := pos_of_mul_pos_left hpos hsurv
      have hne : survivorship s (k - 1) ≠ 0 := right_ne_zero_of_mul hpos.ne'
      refine ⟨hk.left, hk.right, hfk, fun m hm => (hs m (by omega)).lt_of_ne' fun h0 => hne ?_⟩
      rw [survivorship_def]
      exact prod_eq_zero (mem_range.mpr hm) h0
  · simp only [lt_self_iff_false, iff_false]
    rintro ⟨h1, h2, -, -⟩
    exact hk ⟨h1, h2⟩

end CycleLengths

section Irreducible

/-- Descending path along positive survival arrows from `i` to `j` (`j ≤ i`) in the quiver of
positive entries of a Leslie matrix. -/
private theorem exists_descending_path [Ring R] [LinearOrder R] {n : ℕ} {f s : ℕ → R}
    (hs : ∀ a, a + 1 < n → 0 < s a) {i j : Fin n} (hji : (j : ℕ) ≤ (i : ℕ)) :
    Nonempty (@Quiver.Path (Fin n) (leslie n f s).toQuiver i j) := by
  let : Quiver (Fin n) := (leslie n f s).toQuiver
  obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = (j : ℕ) + d := ⟨(i : ℕ) - (j : ℕ), by omega⟩
  induction d generalizing i with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact ⟨Quiver.Path.nil⟩
  | succ d ih =>
    let i' : Fin n := ⟨(j : ℕ) + d, by omega⟩
    obtain ⟨p⟩ := ih (i := i') (by simp [i']) (by simp [i'])
    have hi' : (i : ℕ) = (i' : ℕ) + 1 := by simp only [i']; omega
    have hedge : 0 < leslie n f s i i' :=
      (leslie_apply_pos_iff n f s i i').mpr (Or.inr ⟨hi', hs i' (by omega)⟩)
    exact ⟨(Quiver.Hom.toPath (PLift.up hedge : i ⟶ i')).comp p⟩

/-- A positive-length path in a quiver starts with an outgoing arrow from its source. -/
private theorem exists_out_hom_of_path_pos {V : Type*} [Quiver V] {i j : V}
    (p : Quiver.Path i j) (hp : 0 < p.length) : ∃ k, Nonempty (i ⟶ k) := by
  induction p with
  | nil => simp at hp
  | @cons b c q e ih =>
    rcases Nat.eq_zero_or_pos q.length with hq | hq
    · cases Quiver.Path.eq_of_length_zero q hq
      exact ⟨c, ⟨e⟩⟩
    · exact ih hq

/-- **Irreducibility characterization for Leslie matrices.** For `n ≥ 1`, `leslie n f s` is
irreducible if and only if all active fertilities `f a` (`a < n`) are nonnegative, all active
survival probabilities `s a` (`a + 1 < n`) are positive, and the last age class is fertile
(`0 < f (n - 1)`). -/
theorem isIrreducible_leslie_iff [Ring R] [LinearOrder R] {n : ℕ} (hn : 0 < n) (f s : ℕ → R) :
    (leslie n f s).IsIrreducible ↔
      (∀ a < n, 0 ≤ f a) ∧ (∀ a, a + 1 < n → 0 < s a) ∧ 0 < f (n - 1) := by
  constructor
  · intro h
    refine ⟨((leslie_apply_nonneg_iff n f s).mp h.nonneg).left, fun a ha => ?_, ?_⟩
    · let : Quiver (Fin n) := (leslie n f s).toQuiver
      obtain ⟨p, hp⟩ := h.connected ⟨a + 1, ha⟩ ⟨a + 1, ha⟩
      obtain ⟨k, ⟨e⟩⟩ := exists_out_hom_of_path_pos p hp
      rcases (leslie_apply_pos_iff n f s _ k).mp e.down with ⟨h0, -⟩ | ⟨hval, hs⟩
      · simp at h0
      · have hka : (k : ℕ) = a := by simp at hval; omega
        rwa [hka] at hs
    · let : Quiver (Fin n) := (leslie n f s).toQuiver
      let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      obtain ⟨p, hp⟩ := h.connected last last
      cases p with
      | nil => simp at hp
      | @cons k _ _ e =>
        rcases (leslie_apply_pos_iff n f s k last).mp e.down with ⟨-, hf⟩ | ⟨hval, -⟩
        · simpa [last] using hf
        · have := k.isLt; simp only [last] at hval; omega
  · rintro ⟨hf, hs, hlast⟩
    refine ⟨leslie_apply_nonneg hf fun a ha => (hs a ha).le, fun i j => ?_⟩
    let : Quiver (Fin n) := (leslie n f s).toQuiver
    let z : Fin n := ⟨0, hn⟩
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    obtain ⟨p₁⟩ := exists_descending_path (f := f) hs (i := i) (j := z) (Nat.zero_le _)
    obtain ⟨p₂⟩ := exists_descending_path (f := f) hs (i := last) (j := j) (by simp [last]; omega)
    have hedge : 0 < leslie n f s z last :=
      (leslie_apply_pos_iff n f s z last).mpr (Or.inl ⟨rfl, by simpa [last] using hlast⟩)
    refine ⟨(p₁.cons (PLift.up hedge : z ⟶ last)).comp p₂, ?_⟩
    simp [Quiver.Path.length_comp, Quiver.Path.length_cons]

/-- A Leslie matrix with nonnegative active fertilities, positive active survival probabilities,
and a fertile last age class is irreducible. -/
theorem isIrreducible_leslie [Ring R] [LinearOrder R] {n : ℕ} {f s : ℕ → R}
    (hf : ∀ a < n, 0 ≤ f a) (hs : ∀ a, a + 1 < n → 0 < s a) (hlast : 0 < f (n - 1)) :
    (leslie n f s).IsIrreducible := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · exact (isIrreducible_leslie_iff hn f s).mpr ⟨hf, hs, hlast⟩

end Irreducible

section Period

/-- Descending along positive survival probabilities gives a positive entry in the
`(i - j)`-th power of a nonnegative Leslie matrix. -/
private theorem pow_leslie_desc_pos [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a) (hs : ∀ a, a + 1 < n → 0 ≤ s a)
    {i j : Fin n} (hji : (j : ℕ) ≤ (i : ℕ)) (hs' : ∀ m, (j : ℕ) ≤ m → m < (i : ℕ) → 0 < s m) :
    0 < (leslie n f s ^ ((i : ℕ) - (j : ℕ))) i j := by
  obtain ⟨d, hd⟩ : ∃ d, (i : ℕ) = (j : ℕ) + d := ⟨(i : ℕ) - (j : ℕ), by omega⟩
  have hsub : (i : ℕ) - (j : ℕ) = d := by omega
  rw [hsub]
  induction d generalizing i with
  | zero =>
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp
  | succ d ih =>
    let i' : Fin n := ⟨(j : ℕ) + d, by omega⟩
    have hi' : (i : ℕ) = (i' : ℕ) + 1 := by simp only [i']; omega
    have hstep : 0 < (leslie n f s ^ 1) i i' := by
      rw [pow_one, leslie_apply_pos_iff]
      exact Or.inr ⟨hi', hs' i' (by simp [i']) (by omega)⟩
    have hrest : 0 < (leslie n f s ^ d) i' j :=
      ih (by simp [i']) (fun m hm₁ hm₂ => hs' m hm₁ (by simp only [i'] at hm₂; omega))
        (by simp [i']) (by simp [i'])
    rw [show d + 1 = 1 + d by omega]
    exact Matrix.pow_add_apply_pos (leslie_apply_nonneg hf hs) hstep hrest

/-- **Period of age class `0` without irreducibility.** For any nonnegative Leslie matrix of
positive size over a strictly ordered semiring, the period of age class `0` is the gcd of its
simple cycle lengths. -/
theorem period_leslie_zero [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (hn : 0 < n) {f s : ℕ → R}
    (hf : ∀ a < n, 0 ≤ f a) (hs : ∀ a, a + 1 < n → 0 ≤ s a) :
    (leslie n f s).period ⟨0, hn⟩ = Nat.setGcd (leslie n f s).cycleLengths := by
  have hnn := leslie_apply_nonneg hf hs
  refine Nat.dvd_antisymm ?_ (Matrix.setGcd_cycleLengths_dvd_period hnn ⟨0, hn⟩)
  rw [Nat.dvd_setGcd_iff]
  intro k hk
  obtain ⟨hkpos, hkn, hfk, hsk⟩ := (mem_cycleLengths_leslie_iff n f s k).mp hk
  rcases k with _ | l
  · exact (lt_irrefl 0 hkpos).elim
  simp only [Nat.add_sub_cancel] at hfk hsk
  apply Matrix.period_dvd_of_mem_returnLengths
  refine (Matrix.succ_mem_returnLengths_iff hnn).mpr ⟨leslieCycle hkn, ?_, ?_⟩
  · ext; simp [leslieCycle]
  · exact leslieCycle_step hkn hfk hsk

/-- For any nonnegative Leslie matrix of positive size over a linearly ordered commutative
semiring, the period of age class `0` is the gcd of the support of its net maternity. -/
theorem period_leslie_zero_eq_setGcd_leslieMaternity
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (hn : 0 < n) {f s : ℕ → R}
    (hf : ∀ a < n, 0 ≤ f a) (hs : ∀ a, a + 1 < n → 0 ≤ s a) :
    (leslie n f s).period ⟨0, hn⟩ = Nat.setGcd {a | 0 < leslieMaternity n f s a} := by
  rw [period_leslie_zero hn hf hs, cycleLengths_leslie_eq_setOf_leslieMaternity_pos hs]

/-- **Period of reproductive age classes without irreducibility.** In a nonnegative Leslie matrix,
any age class `i` at or below a fertile class `j` reachable by positive survival probabilities
communicates with class `0` and therefore has period equal to the gcd of the simple cycle
lengths. -/
theorem period_leslie_of_le [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {n j : ℕ} {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a) (hs : ∀ a, a + 1 < n → 0 ≤ s a)
    (hj : j < n) (hfj : 0 < f j) (hsj : ∀ m < j, 0 < s m) {i : Fin n} (hij : (i : ℕ) ≤ j) :
    (leslie n f s).period i = Nat.setGcd (leslie n f s).cycleLengths := by
  have hn : 0 < n := Nat.zero_lt_of_lt hj
  let z : Fin n := ⟨0, hn⟩
  let jf : Fin n := ⟨j, hj⟩
  have hiz : 0 < (leslie n f s ^ ((i : ℕ) - (z : ℕ))) i z :=
    pow_leslie_desc_pos hf hs (Nat.zero_le _) fun m _ hm => hsj m (lt_of_lt_of_le hm hij)
  have hzj : 0 < (leslie n f s ^ 1) z jf := by
    rw [pow_one, leslie_apply_pos_iff]
    exact Or.inl ⟨rfl, hfj⟩
  have hji : 0 < (leslie n f s ^ ((jf : ℕ) - (i : ℕ))) jf i :=
    pow_leslie_desc_pos hf hs hij fun m _ hm => hsj m hm
  have hzi : 0 < (leslie n f s ^ (1 + ((jf : ℕ) - (i : ℕ)))) z i :=
    Matrix.pow_add_apply_pos (leslie_apply_nonneg hf hs) hzj hji
  rw [Matrix.period_eq_period_of_pow_pos (leslie_apply_nonneg hf hs) hiz hzi,
    period_leslie_zero hn hf hs]

/-- **The period of an irreducible Leslie matrix.** With nonnegative active fertilities, positive
active survival probabilities, and a fertile last age class, every index has period equal to the
gcd of the fertile ages `{a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)}`. -/
theorem period_leslie [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a)
    (hs : ∀ a, a + 1 < n → 0 < s a) (hlast : 0 < f (n - 1)) (i : Fin n) :
    (leslie n f s).period i = Nat.setGcd {a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)} := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [period_leslie_of_le hf (fun a ha => (hs a ha).le) (Nat.sub_lt hn Nat.one_pos) hlast
    (fun m hm => hs m (by omega)) (by omega), cycleLengths_leslie hs]

/-- Net-maternity form of `TauCeti.period_leslie`: under the same hypotheses over a linearly
ordered commutative semiring, every index has period equal to the gcd of the support of
`leslieMaternity n f s`. -/
theorem period_leslie_eq_setGcd_leslieMaternity
    [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a)
    (hs : ∀ a, a + 1 < n → 0 < s a) (hlast : 0 < f (n - 1)) (i : Fin n) :
    (leslie n f s).period i = Nat.setGcd {a | 0 < leslieMaternity n f s a} := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  rw [period_leslie_of_le hf (fun a ha => (hs a ha).le) (Nat.sub_lt hn Nat.one_pos) hlast
    (fun m hm => hs m (by omega)) (by omega),
    cycleLengths_leslie_eq_setOf_leslieMaternity_pos fun a ha => (hs a ha).le]

/-- **Primitivity characterization for Leslie matrices.** For `n ≥ 1`, `leslie n f s` is primitive
if and only if its active fertilities are nonnegative, its active survival probabilities are
positive, its last age class is fertile, and the gcd of its fertile ages is `1`. -/
theorem isPrimitive_leslie_iff [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (hn : 0 < n) (f s : ℕ → R) :
    (leslie n f s).IsPrimitive ↔
      (∀ a < n, 0 ≤ f a) ∧ (∀ a, a + 1 < n → 0 < s a) ∧ 0 < f (n - 1) ∧
        Nat.setGcd {a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)} = 1 := by
  rw [Matrix.isPrimitive_iff_period_eq_one ⟨0, hn⟩, isIrreducible_leslie_iff hn f s]
  constructor
  · rintro ⟨⟨hf, hs, hlast⟩, hper⟩
    rw [period_leslie hf hs hlast ⟨0, hn⟩] at hper
    exact ⟨hf, hs, hlast, hper⟩
  · rintro ⟨hf, hs, hlast, hgcd⟩
    refine ⟨⟨hf, hs, hlast⟩, ?_⟩
    rw [period_leslie hf hs hlast ⟨0, hn⟩, hgcd]

/-- Under nonnegative active fertilities, positive active survival probabilities, and a fertile
last age class, a Leslie matrix of positive size is primitive if and only if the gcd of its
fertile ages is `1`. -/
theorem isPrimitive_leslie_iff_setGcd_eq_one [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (hn : 0 < n) {f s : ℕ → R} (hf : ∀ a < n, 0 ≤ f a)
    (hs : ∀ a, a + 1 < n → 0 < s a) (hlast : 0 < f (n - 1)) :
    (leslie n f s).IsPrimitive ↔ Nat.setGcd {a | 0 < a ∧ a ≤ n ∧ 0 < f (a - 1)} = 1 := by
  rw [isPrimitive_leslie_iff hn f s]
  exact ⟨fun ⟨_, _, _, h⟩ => h, fun h => ⟨hf, hs, hlast, h⟩⟩

/-- **Consecutive fertile classes imply primitivity.** An irreducible Leslie matrix with two
consecutive fertile age classes `a` and `a + 1` (`a + 1 < n`) is primitive. -/
theorem isPrimitive_leslie_of_consecutive_pos [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {n a : ℕ} {f s : ℕ → R} (hf : ∀ k < n, 0 ≤ f k)
    (hs : ∀ k, k + 1 < n → 0 < s k) (hlast : 0 < f (n - 1))
    (ha : a + 1 < n) (hfa : 0 < f a) (hfa1 : 0 < f (a + 1)) :
    (leslie n f s).IsPrimitive := by
  rw [isPrimitive_leslie_iff_setGcd_eq_one (by omega) hf hs hlast]
  have h1 : Nat.setGcd {k | 0 < k ∧ k ≤ n ∧ 0 < f (k - 1)} ∣ a + 1 :=
    Nat.setGcd_dvd_of_mem ⟨Nat.succ_pos a, by omega, by simpa using hfa⟩
  have h2 : Nat.setGcd {k | 0 < k ∧ k ≤ n ∧ 0 < f (k - 1)} ∣ (a + 1) + 1 :=
    Nat.setGcd_dvd_of_mem ⟨Nat.succ_pos (a + 1), by omega, by simpa using hfa1⟩
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

end Period

section Examples

/-! ### Worked examples and sharpness checks

* `n = 4`, `s = (1, 1, 1)`, `f = (0, 1, 0, 1)`: fertile ages `2` and `4`, irreducible of period `2`,
  not primitive.
* `n = 4`, `s = (1, 1, 1)`, `f = (0, 0, 1, 1)`: consecutive fertile ages `3` and `4`, irreducible of
  period `1`, primitive.
* `n = 2`, `s = (1)`, `f = (1, 0)` (no fertile last class): gcd of fertile ages is `1`, yet the
  matrix is neither irreducible nor primitive, and class `1` has period `0 ≠ 1`.
* `n = 2`, `s = (0)`, `f = (1, 1)` (zero survival probability): gcd of fertile ages is `1` and the
  last class is fertile, yet the matrix is neither irreducible nor primitive, and class `1` has
  period `0 ≠ 1`.
* `n = 3`, `s = (1, 1)`, `f = (-1, 0, 1)` (negative fertility) and `n = 2`, `s = (-1)`,
  `f = (0, 1)` (negative survival): show that nonnegativity is essential for `period_leslie`,
  `period_leslie_zero`, and `period_leslie_zero_eq_setGcd_leslieMaternity`.
* `n = 0`, `s = (1)`, `f = (1)`: empty matrix is vacuously irreducible and primitive while the
  fertile-age set is empty (gcd `0 ≠ 1`), showing `0 < n` is necessary in `isIrreducible_leslie_iff`
  and `isPrimitive_leslie_iff_setGcd_eq_one`.
* `n = 3`, `s = (1, 1)`, `f = (0, 4, 0)` over `ℕ`: reducible Leslie matrix with a post-reproductive
  class; classes `0` and `1` have period `2` by `period_leslie_of_le`, while class `2` has period
  `0`.
-/

example :
    let f : ℕ → ℚ := fun a => if a = 1 ∨ a = 3 then 1 else 0
    let s : ℕ → ℚ := fun _ => 1
    (leslie 4 f s).IsIrreducible ∧
      (∀ i, (leslie 4 f s).period i = 2) ∧
      ¬ (leslie 4 f s).IsPrimitive := by
  intro f s
  have hf : ∀ a < 4, 0 ≤ f a := fun a _ => by simp only [f]; split_ifs <;> norm_num
  have hs : ∀ a, a + 1 < 4 → 0 < s a := fun _ _ => by norm_num [s]
  have hlast : 0 < f (4 - 1) := by norm_num [f]
  have hset : {a | 0 < a ∧ a ≤ 4 ∧ 0 < f (a - 1)} = ({2, 4} : Set ℕ) := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨h1, h2, h3⟩
      split_ifs at h3 with h
      · omega
      · norm_num at h3
    · rintro (rfl | rfl) <;> norm_num
  have hgcd : Nat.setGcd {a | 0 < a ∧ a ≤ 4 ∧ 0 < f (a - 1)} = 2 := by
    rw [hset, Nat.setGcd_pair]
    rfl
  refine ⟨isIrreducible_leslie hf hs hlast, fun i => ?_, ?_⟩
  · rw [period_leslie hf hs hlast i, hgcd]
  · rw [isPrimitive_leslie_iff_setGcd_eq_one (by omega) hf hs hlast, hgcd]
    norm_num

example :
    let f : ℕ → ℚ := fun a => if a = 2 ∨ a = 3 then 1 else 0
    let s : ℕ → ℚ := fun _ => 1
    (leslie 4 f s).IsIrreducible ∧
      (∀ i, (leslie 4 f s).period i = 1) ∧
      (leslie 4 f s).IsPrimitive := by
  intro f s
  have hf : ∀ a < 4, 0 ≤ f a := fun a _ => by simp only [f]; split_ifs <;> norm_num
  have hs : ∀ a, a + 1 < 4 → 0 < s a := fun _ _ => by norm_num [s]
  have hlast : 0 < f (4 - 1) := by norm_num [f]
  have hprim : (leslie 4 f s).IsPrimitive :=
    isPrimitive_leslie_of_consecutive_pos hf hs hlast (a := 2) (by omega)
      (by norm_num [f]) (by norm_num [f])
  refine ⟨isIrreducible_leslie hf hs hlast, fun i => ?_, hprim⟩
  exact ((Matrix.isPrimitive_iff_period_eq_one i).mp hprim).right

example :
    let f : ℕ → ℚ := fun a => if a = 0 then 1 else 0
    let s : ℕ → ℚ := fun _ => 1
    Nat.setGcd {a | 0 < a ∧ a ≤ 2 ∧ 0 < f (a - 1)} = 1 ∧
      ¬ (leslie 2 f s).IsIrreducible ∧
      ¬ (leslie 2 f s).IsPrimitive ∧
      (leslie 2 f s).period 0 = 1 ∧
      (leslie 2 f s).period 1 = 0 := by
  intro f s
  have hset : {a | 0 < a ∧ a ≤ 2 ∧ 0 < f (a - 1)} = {1} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨h1, h2, h3⟩
      split_ifs at h3 with h
      · omega
      · norm_num at h3
    · rintro rfl; norm_num
  have hgcd : Nat.setGcd {a | 0 < a ∧ a ≤ 2 ∧ 0 < f (a - 1)} = 1 := by
    rw [hset, ← Set.pair_eq_singleton, Nat.setGcd_pair, Nat.gcd_self]
  have hnotirr : ¬ (leslie 2 f s).IsIrreducible := by
    rw [isIrreducible_leslie_iff (by omega)]
    norm_num [f]
  have hnotprim : ¬ (leslie 2 f s).IsPrimitive := fun h => hnotirr h.isIrreducible
  have hper0 : (leslie 2 f s).period 0 = 1 :=
    Matrix.period_eq_one_of_pos (by norm_num [leslie_apply, f])
  have hper1 : (leslie 2 f s).period 1 = 0 := by
    rw [Matrix.period_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hkpos, hpos⟩ := Matrix.mem_returnLengths.mp hk
    rcases k with _ | m
    · exact (lt_irrefl 0 hkpos).elim
    have hpow : ∀ t : ℕ, (leslie 2 f s ^ (t + 1)) 1 1 = 0 := by
      intro t
      induction t with
      | zero => simp [leslie_apply, f, s]
      | succ t _ =>
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
        simp [leslie_apply, f, s]
    rw [hpow m] at hpos
    exact lt_irrefl _ hpos
  exact ⟨hgcd, hnotirr, hnotprim, hper0, hper1⟩

example :
    let f : ℕ → ℚ := fun _ => 1
    let s : ℕ → ℚ := fun _ => 0
    ¬ (leslie 2 f s).IsIrreducible ∧
      ¬ (leslie 2 f s).IsPrimitive ∧
      (leslie 2 f s).period 0 = 1 ∧
      (leslie 2 f s).period 1 = 0 := by
  intro f s
  have hnotirr : ¬ (leslie 2 f s).IsIrreducible := by
    rw [isIrreducible_leslie_iff (by omega)]
    rintro ⟨-, hs, -⟩
    have := hs 0 (by omega)
    norm_num [s] at this
  have hper1 : (leslie 2 f s).period 1 = 0 := by
    rw [Matrix.period_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hkpos, hpos⟩ := Matrix.mem_returnLengths.mp hk
    rcases k with _ | m
    · exact (lt_irrefl 0 hkpos).elim
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two] at hpos
    simp [leslie_apply, s] at hpos
  exact ⟨hnotirr, fun h => hnotirr h.isIrreducible,
    Matrix.period_eq_one_of_pos (by norm_num [leslie_apply, f]), hper1⟩

example :
    let f : ℕ → ℚ := fun a => if a = 0 then -1 else if a = 2 then 1 else 0
    let s : ℕ → ℚ := fun _ => 1
    (leslie 3 f s).period 0 ≠ Nat.setGcd {a | 0 < a ∧ a ≤ 3 ∧ 0 < f (a - 1)} := by
  intro f s
  have hpos2 : 0 < (leslie 3 f s ^ 2) 0 0 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [leslie_apply, f, s]
  have hdvd : (leslie 3 f s).period 0 ∣ 2 :=
    Matrix.period_dvd_of_pow_apply_pos hpos2
  have hset : {a | 0 < a ∧ a ≤ 3 ∧ 0 < f (a - 1)} = {3} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨h1, h2, h3⟩
      split_ifs at h3 with h h'
      · norm_num at h3
      · omega
      · norm_num at h3
    · rintro rfl; norm_num
  rw [hset, ← Set.pair_eq_singleton, Nat.setGcd_pair, Nat.gcd_self]
  intro heq
  rw [heq] at hdvd
  omega

example :
    let f : ℕ → ℚ := fun a => if a = 1 then 1 else 0
    let s : ℕ → ℚ := fun _ => -1
    (leslie 2 f s).period 0 ≠ Nat.setGcd {a | 0 < leslieMaternity 2 f s a} := by
  intro f s
  have hpos4 : 0 < (leslie 2 f s ^ 4) 0 0 := by
    have hsq : leslie 2 f s ^ 2 = -(1 : Matrix (Fin 2) (Fin 2) ℚ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two, leslie_apply, f, s]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]
    simp
  have hne0 : (leslie 2 f s).period 0 ≠ 0 :=
    (Matrix.period_pos_iff.mpr ⟨4, Matrix.mem_returnLengths.mpr ⟨by omega, hpos4⟩⟩).ne'
  have hzero : Nat.setGcd {a | 0 < leslieMaternity 2 f s a} = 0 := by
    rw [Nat.setGcd_eq_zero_iff]
    intro a ha
    simp only [Set.mem_ofPred_eq, leslieMaternity_def, survivorship_def] at ha
    split_ifs at ha with h
    · rcases show a = 1 ∨ a = 2 by omega with rfl | rfl <;>
        norm_num [f, s, prod_range_succ] at ha
    · exact (lt_irrefl 0 ha).elim
  rwa [hzero]

example :
    let f : ℕ → ℚ := fun _ => 1
    let s : ℕ → ℚ := fun _ => 1
    (leslie 0 f s).IsPrimitive ∧
      Nat.setGcd {a | 0 < a ∧ a ≤ 0 ∧ 0 < f (a - 1)} ≠ 1 ∧
      (leslie 0 (fun _ => (0 : ℚ)) (fun _ => 0)).IsIrreducible := by
  intro f s
  refine ⟨⟨fun i => Fin.elim0 i, 1, Nat.one_pos, fun i => Fin.elim0 i⟩, ?_,
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  have hzero : Nat.setGcd {a | 0 < a ∧ a ≤ 0 ∧ 0 < f (a - 1)} = 0 := by
    rw [Nat.setGcd_eq_zero_iff]
    rintro a ⟨h1, h2, -⟩
    omega
  rw [hzero]
  norm_num

example :
    let f : ℕ → ℕ := fun a => if a = 1 then 4 else 0
    let s : ℕ → ℕ := fun _ => 1
    (leslie 3 f s).period 0 = 2 ∧
      (leslie 3 f s).period 1 = 2 ∧
      (leslie 3 f s).period 2 = 0 := by
  intro f s
  have hf : ∀ a < 3, 0 ≤ f a := fun _ _ => Nat.zero_le _
  have hs : ∀ a, a + 1 < 3 → 0 ≤ s a := fun _ _ => Nat.zero_le _
  have hset : (leslie 3 f s).cycleLengths = {2} := by
    rw [cycleLengths_leslie (fun _ _ => by simp [s])]
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨h1, h2, h3⟩
      split_ifs at h3 with h <;> omega
    · rintro rfl; simp
  have hper0 : (leslie 3 f s).period 0 = 2 := by
    rw [period_leslie_of_le hf hs (j := 1) (by omega) (by simp [f]) (fun _ _ => by simp [s])
      (by simp), hset, ← Set.pair_eq_singleton, Nat.setGcd_pair, Nat.gcd_self]
  have hper1 : (leslie 3 f s).period 1 = 2 := by
    rw [period_leslie_of_le hf hs (j := 1) (by omega) (by simp [f]) (fun _ _ => by simp [s])
      (by simp), hset, ← Set.pair_eq_singleton, Nat.setGcd_pair, Nat.gcd_self]
  have hper2 : (leslie 3 f s).period 2 = 0 := by
    rw [Matrix.period_eq_zero_iff, Set.eq_empty_iff_forall_notMem]
    intro k hk
    obtain ⟨hkpos, hpos⟩ := Matrix.mem_returnLengths.mp hk
    rcases k with _ | m
    · exact (lt_irrefl 0 hkpos).elim
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] at hpos
    simp [leslie_apply, f, s] at hpos
  exact ⟨hper0, hper1, hper2⟩

example :
    let f : ℕ → ℚ := fun a => if a = 2 then 1 else 0
    let s : ℕ → ℚ := fun _ => -1
    (3 : ℕ) ∈ {a | 0 < leslieMaternity 3 f s a} ∧
      (3 : ℕ) ∉ (leslie 3 f s).cycleLengths := by
  intro f s
  constructor
  · simp [leslieMaternity_def, survivorship_def, f, s]
  · rw [mem_cycleLengths_leslie_iff]
    rintro ⟨-, -, -, hs⟩
    have := hs 0 (by omega)
    norm_num [s] at this

end Examples

end TauCeti
