/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Reindexing products and sums of residues

Multiplication by a unit modulo `n` permutes `0, …, n - 1`, and sums over `Finset.range (n + 1)`
split into residue classes modulo `q > 0` (`Finset.sum_range_succ_eq_sum_mod`).
-/

public section

namespace Nat

/-- Multiplication by `a` coprime to `n` permutes the residues `0, …, n - 1`, so a product over
them may be reindexed by `r ↦ a r mod n`. -/
@[to_additive Nat.Coprime.sum_range_mul_mod /-- Multiplication by `a` coprime to `n` permutes the
residues `0, …, n - 1`, so a sum over them may be reindexed by `r ↦ a r mod n`. -/]
theorem Coprime.prod_range_mul_mod {M : Type*} [CommMonoid M] {a n : ℕ} (han : a.Coprime n)
    (f : ℕ → M) : ∏ r ∈ Finset.range n, f (a * r % n) = ∏ r ∈ Finset.range n, f r := by
  have hinj : Set.InjOn (fun r ↦ a * r % n) (Finset.range n) := fun x hx y hy hxy ↦
    (ModEq.cancel_left_of_coprime (by rwa [Nat.gcd_comm]) hxy).eq_of_lt_of_lt
      (Finset.mem_range.1 hx) (Finset.mem_range.1 hy)
  have himage : (Finset.range n).image (fun r ↦ a * r % n) = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (Finset.card_image_of_injOn hinj).ge
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_range.2
      (mod_lt _ (Nat.pos_of_ne_zero (Finset.nonempty_range_iff.1 ⟨r, hr⟩)))
  rw [← Finset.prod_image hinj, himage]

end Nat

namespace Finset

/-- Splitting `∑ i ∈ range (n + 1), f i` into residue classes modulo `q > 0`. -/
theorem sum_range_succ_eq_sum_mod {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∑ i ∈ range (n + 1), f i =
      ∑ r ∈ range q, ∑ m ∈ range ((n + q - r) / q), f (q * m + r) := by
  have : NeZero q := ⟨hq.ne'⟩
  let e := Nat.divModEquiv q
  rw [sum_sigma' (f := fun r m ↦ f (q * m + r))]
  refine sum_nbij' (fun i ↦ ⟨(e i).2.val, (e i).1⟩) (fun p ↦ q * p.2 + p.1) ?_ ?_ ?_ ?_
    (fun i _ ↦ ?_)
  · intro i hi
    simp only [e, Nat.divModEquiv_apply, Fin.val_ofNat, mem_sigma, mem_range] at hi ⊢
    refine ⟨Nat.mod_lt i hq, (Nat.le_div_iff_mul_le hq).mpr ?_⟩
    have hdiv := e.symm_apply_apply i
    simp only [e, Nat.divModEquiv_apply, Nat.divModEquiv_symm_apply, Fin.val_ofNat] at hdiv
    rw [Nat.succ_mul]; omega
  · rintro ⟨r, m⟩ h
    simp only [mem_sigma, mem_range] at h ⊢
    have hmul := (Nat.le_div_iff_mul_le hq).mp (Nat.succ_le_of_lt h.2)
    rw [Nat.succ_mul, Nat.mul_comm m q] at hmul; omega
  · intro i _
    simpa [e, mul_comm] using e.symm_apply_apply i
  · rintro ⟨r, m⟩ h
    simp only [mem_sigma, mem_range] at h
    have hinv : e (q * m + r) = (m, ⟨r, h.1⟩) := by
      simpa [e, mul_comm] using e.apply_symm_apply (m, ⟨r, h.1⟩)
    rw [hinv]
  · dsimp only
    rw [show q * (e i).1 + ((e i).2 : ℕ) = i from by simpa [e, mul_comm] using e.symm_apply_apply i]

end Finset
