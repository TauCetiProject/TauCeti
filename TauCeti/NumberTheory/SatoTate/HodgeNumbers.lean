/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Rev

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Hodge numbers for Sato–Tate groups

`HodgeNumbers` records the multiplicities indexed by `Fin (w + 1)` and uses `Fin.rev` to
express the required symmetry in odd weight. The standard families are `HodgeNumbers.weightOne`,
`HodgeNumbers.newform` and `HodgeNumbers.artin`. The theorem `HodgeNumbers.even_of_odd_weight`
pairs the multiplicities to show that odd weight forces even degree.
-/

public section

open scoped BigOperators

namespace TauCeti.SatoTate

/-- Hodge numbers of weight `w` and degree `d` for the Sato–Tate axioms.
The multiplicities sum to `d` and are symmetric under reversal when `w` is odd. -/
structure HodgeNumbers (w d : ℕ) where
  /-- The multiplicity `h^{p,w-p}` at index `p`. -/
  h : Fin (w + 1) → ℕ
  /-- The total multiplicity is the degree `d`. -/
  sum_eq : ∑ p, h p = d
  /-- For odd weight, exchanging the two Hodge indices preserves the multiplicity. -/
  symm : Odd w → ∀ p, h p = h p.rev

namespace HodgeNumbers

/-- Hodge numbers with the same multiplicities at every index are equal. -/
@[ext] theorem ext {w d : ℕ} (H K : HodgeNumbers w d) (h : ∀ p, H.h p = K.h p) : H = K := by
  cases H with
  | mk hH sumH symmH =>
    cases K with
    | mk hK sumK symmK =>
      simp only [HodgeNumbers.mk.injEq]
      exact funext h


/-- The weight-one Hodge numbers of an abelian variety of dimension `g`: both entries are `g`. -/
def weightOne (g : ℕ) : HodgeNumbers 1 (2 * g) where
  h _ := g
  sum_eq := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact nsmul_eq_mul 2 g
  symm _ _ := rfl

/-- For a newform of weight `k ≥ 2`, the Hodge weight is `k - 1` and only the two endpoints
have multiplicity one. -/
def newform (k : ℕ) (hk : 2 ≤ k) : HodgeNumbers (k - 1) 2 where
  h p := if p = 0 ∨ p = Fin.last (k - 1) then 1 else 0
  sum_eq := by
    have hend : (0 : Fin ((k - 1) + 1)) ≠ Fin.last (k - 1) := by
      intro heq
      have hval : 0 = k - 1 := congrArg Fin.val heq
      omega
    rw [Finset.sum_boole, Finset.filter_or, Finset.filter_eq', Finset.filter_eq']
    simp only [Finset.mem_univ, ite_true, Finset.singleton_union, Nat.cast_id,
      Finset.card_pair_eq_two_iff]
    exact hend
  symm := by
    intro _ p
    have hzero : p.rev = 0 ↔ p = Fin.last (k - 1) := by
      rw [Fin.rev_eq_iff, Fin.rev_zero]
    have hlast : p.rev = Fin.last (k - 1) ↔ p = 0 := by
      rw [Fin.rev_eq_iff, Fin.rev_last]
    simp only [hzero, hlast, or_comm]

/-- The weight-zero Hodge numbers of an Artin representation of degree `d`: the sole entry is
`d`. -/
def artin (d : ℕ) : HodgeNumbers 0 d where
  h _ := d
  sum_eq := Fin.sum_univ_one _
  symm hw := (Nat.not_odd_zero hw).elim

/-- In odd weight, no index of `Fin (w + 1)` is fixed by reversal. -/
theorem ne_rev_of_odd {w : ℕ} (hw : Odd w) (p : Fin (w + 1)) : p ≠ p.rev := by
  intro heq
  have hsum : p.val + p.rev.val = w := Fin.add_rev_cast p
  have hmod : w % 2 = 1 := Nat.odd_iff.mp hw
  omega

theorem even_of_odd_weight {w d : ℕ} (H : HodgeNumbers w d) (hw : Odd w) : Even d := by
  let lower (p : Fin (w + 1)) : ℕ := if p < p.rev then H.h p else 0
  refine ⟨∑ p, lower p, ?_⟩
  calc
    d = ∑ p, H.h p := H.sum_eq.symm
    _ = ∑ p, (lower p + lower p.rev) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases lt_or_gt_of_ne (ne_rev_of_odd hw p) with hp | hp
      · have hn : ¬p.rev < p := not_lt_of_ge hp.le
        simp only [lower, Fin.rev_rev, ite_eq_left hp, ite_eq_right hn, add_zero]
      · have hn : ¬p < p.rev := not_lt_of_ge hp.le
        simp only [lower, Fin.rev_rev, ite_eq_right hn, ite_eq_left hp, zero_add, ← H.symm hw p]
    _ = (∑ p, lower p) + ∑ p, lower p := by
      have hreindex : (∑ p, lower (Fin.rev p)) = ∑ p, lower p :=
        Equiv.sum_comp Fin.revPerm lower
      rw [Finset.sum_add_distrib, hreindex]

/-- Every index of `weightOne g` has multiplicity `g`. -/
@[simp] theorem weightOne_h (g : ℕ) (p : Fin 2) : (weightOne g).h p = g := by rfl

/-- The two endpoints of `newform k hk` have multiplicity one, and all other entries vanish. -/
@[simp] theorem newform_h (k : ℕ) (hk : 2 ≤ k) (p : Fin ((k - 1) + 1)) :
    (newform k hk).h p = if p = 0 ∨ p = Fin.last (k - 1) then 1 else 0 := by rfl

/-- At the sole index of `artin d`, the multiplicity is `d`. -/
@[simp] theorem artin_h (d : ℕ) (p : Fin 1) : (artin d).h p = d := by rfl

end HodgeNumbers

end TauCeti.SatoTate
