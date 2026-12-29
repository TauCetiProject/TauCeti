/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Operators
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Gotzmann representations and maximal growth

A Gotzmann representation expresses the eventual values of a function as a sum of shifted
binomial coefficients indexed by a weakly decreasing list of natural numbers. For Hilbert
functions, the numerical condition that gives such a representation is eventual equality in
Macaulay's growth bound.

Once the degree is at least the length of the list, binomial symmetry turns the sum into a
Macaulay expansion. The list records the differences between its top and bottom entries.
In particular a single value in such a degree determines the list, and applying the upper
Macaulay operator preserves the differences. This gives both directions of
`TauCeti.existsUnique_gotzmannRepresentation_iff`.

## References

* C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*, Corollary 3.7(i)
  and Definition 3.10.
* R. Dellaca, *Hilbert polynomials and module generating degrees*, Definition 2.3 and Theorem 2.5.
-/

public section

open Filter Nat

namespace List

/-- The Gotzmann sum with entries `a₀, a₁, …`, evaluated in degree `d`. The intended range is
`a.length ≤ d`. In smaller degrees subtraction in the upper binomial entries is truncated. -/
def gotzmannSum (a : List ℕ) (d : ℕ) : ℕ :=
  ∑ i : Fin a.length, (d + a[i] - i).choose a[i]

theorem gotzmannSum_def (a : List ℕ) (d : ℕ) :
    a.gotzmannSum d = ∑ i : Fin a.length, (d + a[i] - i).choose a[i] := (rfl)

@[simp] theorem gotzmannSum_nil (d : ℕ) : gotzmannSum [] d = 0 := by
  simp [gotzmannSum_def]

@[simp] theorem gotzmannSum_cons_succ (x : ℕ) (a : List ℕ) (d : ℕ) :
    (x :: a).gotzmannSum (d + 1) = (d + 1 + x).choose x + a.gotzmannSum d := by
  simp [gotzmannSum_def, Fin.sum_univ_succ, Nat.succ_add]

/-- The Gotzmann sum of the list with `e` entries `a`, in degree `e + s`, is the difference between
the numbers of monomials of degrees `e + s` and `s` in `a + 2` variables. -/
theorem gotzmannSum_replicate_add (e a s : ℕ) :
    (replicate e a).gotzmannSum (e + s) + (a + 2).multichoose s =
      (a + 2).multichoose (e + s) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hc : (a + 1).multichoose (e + s + 1) = (e + s + 1 + a).choose a := by
      rw [multichoose_eq, ← choose_symm_add (a := e + s + 1)]
      congr 1
      omega
    have hm : (a + 2).multichoose (e + s + 1) =
        (a + 1).multichoose (e + s + 1) + (a + 2).multichoose (e + s) :=
      multichoose_succ_succ (a + 1) (e + s)
    rw [Nat.add_right_comm e 1 s, replicate_succ, gotzmannSum_cons_succ]
    omega

variable {a b : List ℕ} {d : ℕ}

/-- The Macaulay expansion of a Gotzmann sum has top entries `d - i + aᵢ`. -/
theorem Pairwise.isMacaulayExpansion_gotzmannSum (ha : a.Pairwise (· ≥ ·))
    (hd : a.length ≤ d) :
    IsMacaulayExpansion d (a.gotzmannSum d) (a.mapIdx fun i x ↦ d - i + x) := by
  induction a generalizing d with
  | nil => simp
  | cons x a ih =>
    cases d with
    | zero => simp at hd
    | succ d =>
      obtain ⟨hx, ha⟩ := pairwise_cons.mp ha
      rw [gotzmannSum_cons_succ, ← choose_symm_add, mapIdx_cons]
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
      refine .cons (Nat.le_add_right _ _) (ih ha (by simpa using hd)) ?_
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_mapIdx.mp hy
      have := hx _ (getElem_mem hi)
      omega

/-- In degrees at least the list length, a Gotzmann sum grows by the upper Macaulay operator. -/
theorem Pairwise.macaulayUpper_gotzmannSum (ha : a.Pairwise (· ≥ ·)) (hd : a.length ≤ d) :
    macaulayUpper d (a.gotzmannSum d) = a.gotzmannSum (d + 1) := by
  have h := (ha.isMacaulayExpansion_gotzmannSum hd).macaulayUpper_map
  have he : (a.mapIdx fun i x ↦ d - i + x).map (· + 1) =
      a.mapIdx fun i x ↦ d + 1 - i + x := by
    apply ext_getElem (by simp)
    intro i hi _
    simp only [length_map, length_mapIdx] at hi
    simp only [getElem_map, getElem_mapIdx]
    omega
  rw [he] at h
  exact h.sum_choose.trans
    (ha.isMacaulayExpansion_gotzmannSum (Nat.le_succ_of_le hd)).sum_choose.symm

/-- A weakly decreasing list is determined by one Gotzmann sum in a degree at least as
large as both candidate lengths. -/
theorem Pairwise.eq_of_gotzmannSum_eq (ha : a.Pairwise (· ≥ ·)) (hb : b.Pairwise (· ≥ ·))
    (hda : a.length ≤ d) (hdb : b.length ≤ d) (h : a.gotzmannSum d = b.gotzmannSum d) :
    a = b := by
  have he := (ha.isMacaulayExpansion_gotzmannSum hda).eq_macaulayCoeffs
  rw [h, ← (hb.isMacaulayExpansion_gotzmannSum hdb).eq_macaulayCoeffs] at he
  apply ext_getElem (by simpa using congrArg length he)
  intro i hi hj
  simpa [hi, hj] using congrArg (fun s ↦ s[i]?) he

end List

namespace Nat.IsMacaulayExpansion

/-- Taking the difference of the two entries of each binomial in a Macaulay expansion gives
a weakly decreasing list representing the same value as a Gotzmann sum. -/
theorem exists_gotzmannSum {d n : ℕ} {s : List ℕ} (hs : IsMacaulayExpansion d n s) :
    ∃ a : List ℕ, a.Pairwise (· ≥ ·) ∧ a.length ≤ d ∧ n = a.gotzmannSum d ∧
      s = a.mapIdx fun i x ↦ d - i + x := by
  induction hs with
  | nil => exact ⟨[], by simp⟩
  | @cons d n m s hm _ hlt ih =>
    obtain ⟨a, ha, hlen, rfl, rfl⟩ := ih
    refine ⟨(m - (d + 1)) :: a, ?_, by simpa using hlen, ?_, ?_⟩
    · cases a with
      | nil => simp
      | cons x a =>
        refine List.Pairwise.cons_cons_of_trans ?_ ha
        have := hlt (d + x) (by simp [List.mapIdx_cons])
        omega
    · rw [List.gotzmannSum_cons_succ, Nat.add_sub_of_le hm, choose_symm hm]
    · simp [List.mapIdx_cons, Nat.add_sub_of_le hm]

end Nat.IsMacaulayExpansion

namespace TauCeti

/-- A function has a unique Gotzmann representation exactly when it eventually grows by
the upper Macaulay operator. The empty list represents an eventually zero function. -/
theorem existsUnique_gotzmannRepresentation_iff {h : ℕ → ℕ} :
    (∃! a : List ℕ, a.Pairwise (· ≥ ·) ∧ ∀ᶠ d in atTop, h d = a.gotzmannSum d) ↔
      ∀ᶠ d in atTop, h (d + 1) = macaulayUpper d (h d) := by
  constructor
  · rintro ⟨a, ⟨ha, hsum⟩, -⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsum
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop a.length] with d hd hlen
    rw [hN _ hd, hN _ (Nat.le_succ_of_le hd), ha.macaulayUpper_gotzmannSum hlen]
  intro hg
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and (eventually_gt_atTop 0))
  obtain ⟨a, ha, hlen, hbase, -⟩ :=
    (isMacaulayExpansion_macaulayCoeffs (hN N le_rfl).2 (h N)).exists_gotzmannSum
  have hsum : ∀ᶠ d in atTop, h d = a.gotzmannSum d := by
    filter_upwards [eventually_ge_atTop N] with d hd
    induction d, hd using Nat.le_induction with
    | base => exact hbase
    | succ d hd ih => rw [(hN d hd).1, ih, ha.macaulayUpper_gotzmannSum (hlen.trans hd)]
  refine ⟨a, ⟨ha, hsum⟩, ?_⟩
  rintro b ⟨hb, hsum'⟩
  obtain ⟨d, ⟨h₁, h₂⟩, hda, hdb⟩ := ((hsum.and hsum').and
    ((eventually_ge_atTop a.length).and (eventually_ge_atTop b.length))).exists
  exact hb.eq_of_gotzmannSum_eq ha hdb hda (h₂.symm.trans h₁)

end TauCeti
