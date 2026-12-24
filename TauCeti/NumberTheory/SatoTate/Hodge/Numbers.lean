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
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import TauCeti.Data.Fin.Rev

/-!
# Hodge numbers for Sato–Tate groups

`HodgeNumbers` records the multiplicities indexed by `Fin (w + 1)` and uses `Fin.rev` to
express the required symmetry in odd weight. The standard families are `HodgeNumbers.weightOne`,
`HodgeNumbers.newform` and `HodgeNumbers.artin`. The theorem `HodgeNumbers.even_of_odd_weight`
states that odd weight forces even degree, using `Finset.sum_ninvolution` in `ZMod 2` and
the absence of fixed points given by `Fin.ne_rev_of_even`, and
`HodgeNumbers.exists_ne_zero_and_two_mul_ne_of_odd` that in odd weight and positive degree some
nonzero Hodge number sits off the middle.

## References

* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compositio Math. 148 (2012), §3, Definition 3.1.
* F. Fité, K. S. Kedlaya, A. V. Sutherland, *Sato–Tate groups of some weight 3 motives*,
  Contemp. Math. 663 (2016), §1 (Hodge multiplicities in the Hodge circle axiom).
* J.-P. Serre, *Lectures on N_X(p)*, Chapter 8 (Sato–Tate groups).
-/

public section

open scoped BigOperators

namespace TauCeti.SatoTate

/-- Hodge numbers of weight `w` and degree `d` for the Sato–Tate axioms.
The multiplicities sum to `d` and are symmetric under reversal when `w` is odd. -/
@[ext (iff := false)] structure HodgeNumbers (w d : ℕ) where
  /-- The multiplicity `h^{p,w-p}` at index `p`. -/
  h : Fin (w + 1) → ℕ
  /-- The total multiplicity is the degree `d`. -/
  sum_eq : ∑ p, h p = d
  /-- For odd weight, exchanging the two Hodge indices preserves the multiplicity. -/
  symm : Odd w → ∀ p, h p = h p.rev

namespace HodgeNumbers

/-- The weight-one Hodge numbers of an abelian variety of dimension `g`: both entries are `g`. -/
def weightOne (g : ℕ) : HodgeNumbers 1 (2 * g) where
  h _ := g
  sum_eq := by simp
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
    simp [Finset.sum_boole, Finset.filter_or, Finset.filter_eq', hend]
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

/-- Hodge numbers of odd weight have even degree. -/
theorem even_of_odd_weight {w d : ℕ} (H : HodgeNumbers w d) (hw : Odd w) : Even d := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← H.sum_eq, Nat.cast_sum]
  refine Finset.sum_ninvolution Fin.rev (fun p ↦ ?_) (fun p _ ↦ (p.ne_rev_of_even hw.add_one).symm)
    (fun p ↦ Finset.mem_univ p.rev) Fin.rev_rev
  rw [← H.symm hw p]
  exact CharTwo.add_self_eq_zero _

/-- In odd weight and positive degree some nonzero Hodge number sits off the middle: there is an
index `p` with `h p ≠ 0` and `2 p ≠ w`. -/
theorem exists_ne_zero_and_two_mul_ne_of_odd {w d : ℕ} (H : HodgeNumbers w d) (hw : Odd w)
    (hd : d ≠ 0) : ∃ p : Fin (w + 1), H.h p ≠ 0 ∧ 2 * (p : ℕ) ≠ w := by
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := H.h)
    (by rwa [H.sum_eq])
  exact ⟨p, hp, fun h ↦ Nat.not_even_iff_odd.2 hw (h ▸ even_two_mul _)⟩

/-- Every index of `weightOne g` has multiplicity `g`. -/
@[simp] theorem weightOne_h (g : ℕ) (p : Fin 2) : (weightOne g).h p = g := by rfl

/-- The two endpoints of `newform k hk` have multiplicity one, and all other entries vanish. -/
@[simp] theorem newform_h (k : ℕ) (hk : 2 ≤ k) (p : Fin ((k - 1) + 1)) :
    (newform k hk).h p = if p = 0 ∨ p = Fin.last (k - 1) then 1 else 0 := by rfl

/-- At the sole index of `artin d`, the multiplicity is `d`. -/
@[simp] theorem artin_h (d : ℕ) (p : Fin 1) : (artin d).h p = d := by rfl

end HodgeNumbers

end TauCeti.SatoTate
