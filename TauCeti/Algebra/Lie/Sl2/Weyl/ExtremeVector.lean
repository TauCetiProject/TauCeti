/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.InnerAutomorphism.LocallyNilpotent
import TauCeti.Algebra.Lie.Sl2.LowestWeightString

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

* `IsSl2Triple.locallyNilpotentExp_e_neg_f_e_apply_of_lowest`,
  `IsSl2Triple.locallyNilpotentExp_e_neg_f_e_apply_of_highest`: the two formulas for `τ`.
* `IsSl2Triple.weylAut_apply_of_weight_neg_nat`, `IsSl2Triple.weylAut_apply_of_weight_nat`: the two
  formulas for the Weyl automorphism `exp (ad e) ∘ exp (-ad f) ∘ exp (ad e)` of a Lie algebra.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5, for the quantum analogue.
-/

public section

open Finset LieModule Module.End

namespace IsSl2Triple

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [Module ℚ M] [LieRingModule L M] [LieModule K L M] {h e f : L} {n : ℕ} {u : M}

/-- `exp (-f) (exp e u) = eⁿ u / n!` for a lowest weight vector `u` of weight `-n`. -/
private theorem locallyNilpotentExp_neg_f_e_apply (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    locallyNilpotentExp (toEnd K L M (-f)) hf' (locallyNilpotentExp (toEnd K L M e) he u) =
      (n.factorial : ℚ)⁻¹ • (toEnd K L M e ^ n) u := by
  have := HasUniqueDiv.of_module_rat M
  let d (k : ℕ) : M := (k.factorial : ℚ)⁻¹ • (toEnd K L M e ^ k) u
  let G (j m : ℕ) : M := ((-1 : ℚ) ^ j * (n - m).choose j) • d m
  have hpow (j m : ℕ) (hjm : m + j ≤ n) :
      (toEnd K L M (-f) ^ j) (d (m + j)) = ((-1 : ℚ) ^ j * (n - m).descFactorial j) • d m :=
    t.pow_toEnd_neg_f_inv_factorial_smul_pow_toEnd_e hh hf (by omega) j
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
  rw [locallyNilpotentExp_apply_eq_sum _ _ (t.pow_toEnd_e_apply_eq_zero K (he u) hh hf), map_sum,
    sum_congr rfl fun k hk => hexp k (Nat.lt_succ_iff.1 (mem_range.1 hk)),
    sum_range_diag_flip (n + 1) fun m j => G j m, sum_congr rfl hcoeff]
  simp [d]

/-- **The Weyl element on a lowest weight vector.** Let `e` and `f` act locally nilpotently on a
representation `M` that is a rational vector space. If `u` has weight `-n` and `f u = 0`, then
`exp e (exp (-f) (exp e u)) = eⁿ u / n!`. -/
theorem locallyNilpotentExp_e_neg_f_e_apply_of_lowest (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, u⁆ = -(n • u)) (hf : ⁅f, u⁆ = 0) :
    locallyNilpotentExp (toEnd K L M e) he (locallyNilpotentExp (toEnd K L M (-f)) hf'
      (locallyNilpotentExp (toEnd K L M e) he u)) =
      (n.factorial : ℚ)⁻¹ • (toEnd K L M e ^ n) u := by
  have := HasUniqueDiv.of_module_rat M
  have hkill := t.pow_toEnd_e_apply_eq_zero K (he u) hh hf
  rw [pow_succ', mul_apply_eq_comp] at hkill
  rw [t.locallyNilpotentExp_neg_f_e_apply he hf' hh hf, map_rat_smul,
    locallyNilpotentExp_apply_eq_sum _ _ (k := 1) (by simpa using hkill)]
  simp

/-- **The Weyl element on a highest weight vector.** Let `e` and `f` act locally nilpotently on a
representation `M` that is a rational vector space. If `w` has weight `n` and `e w = 0`, then
`exp e (exp (-f) (exp e w)) = (-1)ⁿ fⁿ w / n!`. -/
theorem locallyNilpotentExp_e_neg_f_e_apply_of_highest {w : M} (t : IsSl2Triple h e f)
    (he : ∀ x : M, ∃ k, (toEnd K L M e ^ k) x = 0)
    (hf' : ∀ x : M, ∃ k, (toEnd K L M (-f) ^ k) x = 0)
    (hh : ⁅h, w⁆ = n • w) (hw : ⁅e, w⁆ = 0) :
    locallyNilpotentExp (toEnd K L M e) he (locallyNilpotentExp (toEnd K L M (-f)) hf'
      (locallyNilpotentExp (toEnd K L M e) he w)) =
      ((-1 : ℚ) ^ n * (n.factorial : ℚ)⁻¹) • (toEnd K L M f ^ n) w := by
  -- For the triple `-h, -f, -e`, the vector `w` is a lowest weight vector.
  have hcore := t.neg_symm.locallyNilpotentExp_neg_f_e_apply (K := K) (n := n) (u := w) hf'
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
  simp only [weylAut_apply, expAd_apply_eq_locallyNilpotentExp, ad_eq_toEnd]
  exact t.locallyNilpotentExp_e_neg_f_e_apply_of_lowest (by simpa only [ad_eq_toEnd] using he) _
    hh hy

/-- **The Weyl automorphism on a highest weight vector.** Let `ad e` and `ad f` be locally nilpotent
on a Lie algebra over `ℚ`. If `⁅h, y⁆ = n y` and `⁅e, y⁆ = 0`, then the Weyl automorphism sends `y`
to `(-1)ⁿ (ad f)ⁿ y / n!`. -/
theorem weylAut_apply_of_weight_nat (t : IsSl2Triple h e f)
    (he : ∀ y, ∃ k, (ad K L e ^ k) y = 0) (hf : ∀ y, ∃ k, (ad K L f ^ k) y = 0)
    (hh : ⁅h, y⁆ = n • y) (hy : ⁅e, y⁆ = 0) :
    weylAut t he hf y = ((-1 : ℚ) ^ n * (n.factorial : ℚ)⁻¹) • (ad K L f ^ n) y := by
  simp only [weylAut_apply, expAd_apply_eq_locallyNilpotentExp, ad_eq_toEnd]
  exact t.locallyNilpotentExp_e_neg_f_e_apply_of_highest (by simpa only [ad_eq_toEnd] using he) _
    hh hy

end IsSl2Triple
