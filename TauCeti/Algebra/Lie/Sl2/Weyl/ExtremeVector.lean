/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
public import TauCeti.LinearAlgebra.End.Exp

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# The Weyl element on extreme weight vectors

Let `h, e, f` be an `sl₂`-triple in a Lie algebra `L`, and let `M` be a representation of `L` on a
rational vector space on which `e` and `f` act locally nilpotently. The Weyl element
`τ = exp e ∘ exp (-f) ∘ exp e` then acts on `M`. This file computes it on the two ends of a weight
string:

* `τ u = eⁿ u / n!` for a lowest weight vector `u` of weight `-n`;
* `τ w = (-1)ⁿ fⁿ w / n!` for a highest weight vector `w` of weight `n`.

The representation is arbitrary, and need not be finite-dimensional. For the adjoint representation
`τ` is the Weyl automorphism `TauCeti.weylAut`.

## Main results

* `IsSl2Triple.pow_toEnd_e_apply_eq_zero`: a lowest weight vector of weight `-n` is killed by
  `eⁿ⁺¹`.
* `IsSl2Triple.exp_e_exp_neg_f_exp_e_apply_of_lowest`,
  `IsSl2Triple.exp_e_exp_neg_f_exp_e_apply_of_highest`: the two formulas for `τ`.
* `IsSl2Triple.weylAut_apply_of_weight_neg_nat`, `IsSl2Triple.weylAut_apply_of_weight_nat`: the two
  formulas for the Weyl automorphism `exp (ad e) ∘ exp (-ad f) ∘ exp (ad e)` of a Lie algebra.

* `TauCeti.expAd_apply_eq_locallyNilpotentExp`: `exp (ad x)` is the locally nilpotent exponential of
  `ad x`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5, for the quantum analogue.
-/

public section

open Finset LieModule Module.End

namespace IsSl2Triple

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [Module ℚ M] [LieRingModule L M] [LieModule K L M] {h e f : L} {n : ℕ} {u : M}

/-- The string formula with rational coefficients. -/
private theorem lie_f_pow_succ_toEnd_e_rat (t : IsSl2Triple h e f) {c : ℤ}
    (hh : ⁅h, u⁆ = c • u) (hf : ⁅f, u⁆ = 0) (k : ℕ) :
    ⁅f, (toEnd K L M e ^ (k + 1)) u⁆ = (((k : ℚ) + 1) * (-c - k)) • (toEnd K L M e ^ k) u := by
  have h1 := t.lie_f_pow_succ_toEnd_e (R := K) (μ := (c : K))
    (by rw [hh, Int.cast_smul_eq_zsmul]) hf k
  have h2 : ((k : K) + 1) * (-(c : K) - k) = ((((k : ℤ) + 1) * (-c - k) : ℤ) : K) := by
    push_cast; ring
  have h3 : ((k : ℚ) + 1) * (-c - k) = ((((k : ℤ) + 1) * (-c - k) : ℤ) : ℚ) := by push_cast; ring
  rw [h1, h2, h3, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]

variable (K) in
/-- **The end of a weight string.** If `e` acts locally nilpotently, a lowest weight vector of
weight `-n` is killed by `eⁿ⁺¹`. -/
theorem pow_toEnd_e_apply_eq_zero (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0) (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    (toEnd K L M e ^ (n + 1)) u = 0 := by
  have hh' : ⁅h, u⁆ = (-n : ℤ) • u := by rw [hh, neg_smul, natCast_zsmul]
  set z := (toEnd K L M e ^ (n + 1)) u with hz
  have hfz : ⁅f, z⁆ = 0 := by rw [hz, t.lie_f_pow_succ_toEnd_e_rat hh' hf]; simp
  have hhz : ⁅h, z⁆ = ((n : ℤ) + 2) • z := by
    have := t.lie_h_pow_toEnd_e (R := K) (m := u) (μ := (-n : K))
      (by rw [hh, neg_smul, Nat.cast_smul_eq_nsmul]) (n + 1)
    rw [hz, this, ← Int.cast_smul_eq_zsmul K]
    congr 1
    push_cast
    ring
  -- The coefficients of the string of `z` are nonzero, so a power of `e` that kills `z` descends.
  have hstep (k : ℕ) (hk : (toEnd K L M e ^ k) z = 0) : z = 0 := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      have := t.lie_f_pow_succ_toEnd_e_rat (K := K) hhz hfz k
      rw [hk, lie_zero, eq_comm, smul_eq_zero] at this
      refine ih (this.resolve_left (mul_ne_zero (by positivity) ?_))
      push_cast
      have : (0 : ℚ) < n + 2 + k := by positivity
      linarith
  obtain ⟨k, hk⟩ := he z
  exact hstep k hk

/-- On a divided string, `(-f)ʲ` moves down `j` steps. -/
private theorem pow_toEnd_neg_f_apply (t : IsSl2Triple h e f) (hh : ⁅h, u⁆ = -(n • u))
    (hf : ⁅f, u⁆ = 0) (j m : ℕ) (hjm : m + j ≤ n) :
    (toEnd K L M (-f) ^ j) (((m + j).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + j)) u) =
      ((-1 : ℚ) ^ j * (n - m).descFactorial j) •
        ((m.factorial : ℚ)⁻¹ • (toEnd K L M e ^ m) u) := by
  have hh' : ⁅h, u⁆ = (-n : ℤ) • u := by rw [hh, neg_smul, natCast_zsmul]
  induction j with
  | zero => simp
  | succ j ih =>
    have hfac : ((m + (j + 1)).factorial : ℚ) = (m + j + 1) * (m + j).factorial := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    have hsub : ((n - m - j : ℕ) : ℚ) = n - (m + j) := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    have hne : (m + j + 1 : ℚ) ≠ 0 := by positivity
    have hlow : toEnd K L M (-f)
        (((m + (j + 1)).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + (j + 1))) u) =
        (-((n - m - j : ℕ) : ℚ)) •
          (((m + j).factorial : ℚ)⁻¹ • (toEnd K L M e ^ (m + j)) u) := by
      rw [map_rat_smul, toEnd_apply_apply, neg_lie, ← add_assoc,
        t.lie_f_pow_succ_toEnd_e_rat hh' hf, ← neg_smul, smul_smul, smul_smul,
        add_assoc m j 1, hfac, hsub]
      congr 1
      push_cast
      field_simp
    rw [pow_succ, mul_apply_eq_comp, hlow, map_rat_smul, ih (by omega), smul_smul]
    congr 1
    rw [Nat.descFactorial_succ]
    push_cast
    ring

/-- `exp (-f) (exp e u) = eⁿ u / n!` for a lowest weight vector `u` of weight `-n`. -/
private theorem exp_neg_f_exp_e_apply (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    locallyNilpotentExp (toEnd K L M (-f)) hf' (locallyNilpotentExp (toEnd K L M e) he u) =
      (n.factorial : ℚ)⁻¹ • (toEnd K L M e ^ n) u := by
  let d (k : ℕ) : M := (k.factorial : ℚ)⁻¹ • (toEnd K L M e ^ k) u
  let G (j m : ℕ) : M := ((-1 : ℚ) ^ j * (n - m).choose j) • d m
  have hpow (j m : ℕ) (hjm : m + j ≤ n) :
      (toEnd K L M (-f) ^ j) (d (m + j)) = ((-1 : ℚ) ^ j * (n - m).descFactorial j) • d m :=
    t.pow_toEnd_neg_f_apply hh hf j m hjm
  have hexp (k : ℕ) (hk : k ≤ n) : locallyNilpotentExp (toEnd K L M (-f)) hf' (d k) =
      ∑ m ∈ range (k + 1), G (k - m) m := by
    have hkill : (toEnd K L M (-f) ^ (k + 1)) (d k) = 0 := by
      have := hpow k 0 (by omega)
      rw [zero_add] at this
      rw [pow_succ', mul_apply_eq_comp, this, map_rat_smul]
      simp [d, hf]
    rw [locallyNilpotentExp_apply_eq_sum _ _ hkill,
      ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m j => G j m) k,
      ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have h1 := hpow j (k - j) (by omega)
    rw [Nat.sub_add_cancel hjk] at h1
    simp only [Prod.swap_prod_mk, G]
    rw [h1, smul_smul, Nat.descFactorial_eq_factorial_mul_choose]
    congr 1
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hcoeff (m : ℕ) (hm : m ∈ range (n + 1)) :
      ∑ j ∈ range (n + 1 - m), G j m = if m = n then d m else 0 := by
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    have h1 := congrArg (Int.cast : ℤ → ℚ) (Int.alternating_sum_range_choose (n := n - m))
    push_cast at h1
    rw [← sum_smul, show n + 1 - m = n - m + 1 by omega, h1]
    rcases eq_or_ne m n with rfl | hne
    · simp
    · rw [ite_eq_right (by omega), ite_eq_right hne, zero_smul]
  rw [locallyNilpotentExp_apply_eq_sum _ _ (t.pow_toEnd_e_apply_eq_zero K he hh hf), map_sum,
    sum_congr rfl fun k hk => hexp k (Nat.lt_succ_iff.1 (mem_range.1 hk)),
    sum_range_diag_flip (n + 1) fun m j => G j m, sum_congr rfl hcoeff]
  simp [d]

/-- **The Weyl element on a lowest weight vector.** Let `e` and `f` act locally nilpotently on a
representation `M` that is a rational vector space. If `u` has weight `-n` and `f u = 0`, then
`exp e (exp (-f) (exp e u)) = eⁿ u / n!`. -/
theorem exp_e_exp_neg_f_exp_e_apply_of_lowest (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    locallyNilpotentExp (toEnd K L M e) he (locallyNilpotentExp (toEnd K L M (-f)) hf'
      (locallyNilpotentExp (toEnd K L M e) he u)) =
      (n.factorial : ℚ)⁻¹ • (toEnd K L M e ^ n) u := by
  have hkill := t.pow_toEnd_e_apply_eq_zero K he hh hf
  rw [pow_succ', mul_apply_eq_comp] at hkill
  rw [t.exp_neg_f_exp_e_apply he hf' hh hf, map_rat_smul,
    locallyNilpotentExp_apply_eq_sum _ _ (k := 1) (by simpa using hkill)]
  simp

/-- **The Weyl element on a highest weight vector.** Let `e` and `f` act locally nilpotently on a
representation `M` that is a rational vector space. If `w` has weight `n` and `e w = 0`, then
`exp e (exp (-f) (exp e w)) = (-1)ⁿ fⁿ w / n!`. -/
theorem exp_e_exp_neg_f_exp_e_apply_of_highest {w : M} (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, w⁆ = n • w) (hw : ⁅e, w⁆ = 0) :
    locallyNilpotentExp (toEnd K L M e) he (locallyNilpotentExp (toEnd K L M (-f)) hf'
      (locallyNilpotentExp (toEnd K L M e) he w)) =
      ((-1 : ℚ) ^ n * (n.factorial : ℚ)⁻¹) • (toEnd K L M f ^ n) w := by
  -- For the triple `-h, -f, -e`, the vector `w` is a lowest weight vector.
  have hcore := t.neg_symm.exp_neg_f_exp_e_apply (K := K) (n := n) (u := w) hf'
    (by simpa only [neg_neg] using he) (by rw [neg_lie, hh]) (by rw [neg_lie, hw, neg_zero])
  simp only [neg_neg] at hcore
  rw [locallyNilpotentExp_apply_eq_sum (toEnd K L M e) he (x := w) (k := 1) (by simpa using hw)]
  simp only [sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
    one_apply_eq_self, one_smul]
  rw [hcore, map_neg, neg_pow, mul_apply_eq_comp, mul_comm, mul_smul]
  congr 1
  rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow]

end IsSl2Triple

/-! ### The Weyl automorphism -/

open LieAlgebra in
/-- If `ad x` is locally nilpotent, the inner automorphism `exp (ad x)` is the exponential of the
locally nilpotent operator `ad x`. -/
theorem TauCeti.expAd_apply_eq_locallyNilpotentExp {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieAlgebra ℚ L] (x : L) (hx : ∀ y, ∃ k, (ad K L x ^ k) y = 0) (y : L) :
    expAd x hx y = locallyNilpotentExp (toEnd K L L x) hx y := by
  obtain ⟨k, hk⟩ := hx y
  exact (expAd_apply_eq_sum hx hk).trans
    (locallyNilpotentExp_apply_eq_sum (toEnd K L L x) hx hk).symm

namespace IsSl2Triple

open TauCeti LieAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L] {h e f y : L}
  {n : ℕ}

/-- **The Weyl automorphism on a lowest weight vector.** Let `ad e` and `ad f` be locally nilpotent
on a Lie algebra over `ℚ`. If `⁅h, y⁆ = -n y` and `⁅f, y⁆ = 0`, then the Weyl automorphism sends `y`
to `(ad e)ⁿ y / n!`. -/
theorem weylAut_apply_of_weight_neg_nat (t : IsSl2Triple h e f)
    (he : ∀ y, ∃ k, (ad K L e ^ k) y = 0) (hf : ∀ y, ∃ k, (ad K L f ^ k) y = 0)
    (hh : ⁅h, y⁆ = -(n • y)) (hy : ⁅f, y⁆ = 0) :
    weylAut t he hf y = (n.factorial : ℚ)⁻¹ • (ad K L e ^ n) y := by
  simp only [weylAut_apply, expAd_apply_eq_locallyNilpotentExp]
  exact t.exp_e_exp_neg_f_exp_e_apply_of_lowest he _ hh hy

/-- **The Weyl automorphism on a highest weight vector.** Let `ad e` and `ad f` be locally nilpotent
on a Lie algebra over `ℚ`. If `⁅h, y⁆ = n y` and `⁅e, y⁆ = 0`, then the Weyl automorphism sends `y`
to `(-1)ⁿ (ad f)ⁿ y / n!`. -/
theorem weylAut_apply_of_weight_nat (t : IsSl2Triple h e f)
    (he : ∀ y, ∃ k, (ad K L e ^ k) y = 0) (hf : ∀ y, ∃ k, (ad K L f ^ k) y = 0)
    (hh : ⁅h, y⁆ = n • y) (hy : ⁅e, y⁆ = 0) :
    weylAut t he hf y = ((-1 : ℚ) ^ n * (n.factorial : ℚ)⁻¹) • (ad K L f ^ n) y := by
  simp only [weylAut_apply, expAd_apply_eq_locallyNilpotentExp]
  exact t.exp_e_exp_neg_f_exp_e_apply_of_highest he _ hh hy

end IsSl2Triple
