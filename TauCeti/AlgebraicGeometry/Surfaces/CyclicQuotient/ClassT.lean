/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq

/-!
# Class T weights of cyclic surface quotients

The cyclic action of order `r` with weights `(1, w)` depends only on `w` modulo `r`.
A class T presentation expresses the order as `r = d * n ^ 2` and the second weight as
`w ≡ d * n * a - 1 [MOD r]`, with `n` and `a` coprime and `d * n * a > 0`.
We characterize the weights admitting a class T presentation by a divisibility test
and show that they are automatically coprime to the order. This is an arithmetic
criterion for the presentation, without any assertion about smoothability.
For a fixed ordered pair of weights we also recover `d`, `n` and the residue of `a`.

## References

* P. Hacking and Y. Prokhorov, *Smoothable del Pezzo surfaces with quotient singularities*,
  arXiv:0808.1550, p. 5, for the parametrization of T_d-singularities.
-/

public section

namespace TauCeti.CyclicQuotient

private theorem order_dvd_sq (d n a : ℕ) : d * n ^ 2 ∣ (d * n * a) ^ 2 := by
  rw [mul_pow, mul_pow]
  exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl |>.trans (dvd_mul_right _ _)

/-- A class T presentation exists exactly when the order divides the square of the
sum of the weights. -/
theorem dvd_sq_iff_exists_classT {r w : ℕ} :
    r ∣ (w + 1) ^ 2 ↔ ∃ d n a : ℕ, 0 < d * n * a ∧ n.Coprime a ∧
      r = d * n ^ 2 ∧ w ≡ d * n * a - 1 [MOD r] := by
  constructor
  · intro h
    obtain ⟨g, n, a, hg, hc, hr, hw⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_right r (show 0 < w + 1 from Nat.succ_pos w))
    rw [hr, hw, mul_pow, sq g, ← mul_assoc (a ^ 2)] at h
    have hn := (hc.pow_right 2).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)
    obtain ⟨d, rfl⟩ := hn
    rw [mul_comm n d, mul_comm a] at hw
    refine ⟨d, n, a, by rw [← hw]; exact Nat.succ_pos w, hc, ?_, ?_⟩
    · rw [hr, sq]
      ac_rfl
    · rw [← hw, Nat.add_sub_cancel]
  · rintro ⟨d, n, a, hp, _, rfl, hw⟩
    rw [((hw.add_right 1).pow 2).dvd_iff dvd_rfl, Nat.sub_add_cancel hp]
    exact order_dvd_sq d n a

/-- Any weight passing the divisibility test is prime to the order. -/
theorem coprime_of_dvd_succ_sq {r w : ℕ} (h : r ∣ (w + 1) ^ 2) : w.Coprime r :=
  ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right w)).pow_right 2).of_dvd_right h

/-- The class T weight is prime to the order even without assuming `a` prime to `n`. -/
theorem coprime_classT_weight {d n a : ℕ} (hp : 0 < d * n * a) :
    Nat.Coprime (d * n * a - 1) (d * n ^ 2) := by
  apply coprime_of_dvd_succ_sq
  rw [Nat.sub_add_cancel hp]
  exact order_dvd_sq d n a

/-- The gcd of the weight sum and the order recovers the product `d * n`. -/
theorem gcd_classT_weight_sum {d n a s : ℕ} (hc : n.Coprime a)
    (hs : s ≡ d * n * a [MOD d * n ^ 2]) :
    Nat.gcd s (d * n ^ 2) = d * n := by
  rw [hs.gcd_eq, sq, ← mul_assoc d n n, Nat.gcd_mul_left, hc.symm.gcd_eq_one, mul_one]

/-- Two class T presentations have the same order and congruent weight sums precisely
when they agree in `d`, `n` and the residue of `a` modulo `n`. For weights `(1, w)`,
the sum `w + 1` represents `d * n * a` modulo the order. -/
theorem classT_parameters_iff {d n a d' n' a' : ℕ}
    (hdn : 0 < d * n) (hc : n.Coprime a) (hc' : n'.Coprime a') :
    (d * n ^ 2 = d' * n' ^ 2 ∧ d * n * a ≡ d' * n' * a' [MOD d * n ^ 2]) ↔
      d = d' ∧ n = n' ∧ a ≡ a' [MOD n] := by
  constructor
  · rintro ⟨hr, hs⟩
    have hg := gcd_classT_weight_sum hc hs.symm
    rw [hr, gcd_classT_weight_sum hc' (Nat.ModEq.refl _)] at hg
    rw [sq, sq, ← mul_assoc, ← mul_assoc, hg] at hr
    obtain rfl := Nat.eq_of_mul_eq_mul_left hdn hr
    obtain rfl := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hdn) hg
    rw [sq, ← mul_assoc] at hs
    exact ⟨rfl, rfl, Nat.ModEq.mul_left_cancel' hdn.ne' hs⟩
  · rintro ⟨rfl, rfl, ha⟩
    refine ⟨rfl, ?_⟩
    rw [sq, ← mul_assoc]
    exact ha.mul_left' _

end TauCeti.CyclicQuotient
