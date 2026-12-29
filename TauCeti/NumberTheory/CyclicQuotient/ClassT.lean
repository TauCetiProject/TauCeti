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
We characterize the weights admitting a class T presentation by a divisibility test
and show that they are automatically coprime to the order. This is an arithmetic
criterion for the presentation, without any assertion about smoothability.
-/

public section

namespace TauCeti.CyclicQuotient

/-- A class T presentation exists exactly when the order divides the square of the
sum of the weights. In the forward construction, reducing `(w + 1) / r` gives
`a / n`, and the test forces the common factor to be a multiple of `n`. -/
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
    rw [((hw.add_right 1).pow 2).dvd_iff dvd_rfl, Nat.sub_add_cancel hp, mul_pow, mul_pow]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by decide)) dvd_rfl |>.trans (dvd_mul_right _ _)

/-- The class T weight is prime to the order even without assuming `a` prime to `n`. -/
theorem coprime_classT_weight {d n a : ℕ} (hp : 0 < d * n * a) :
    Nat.Coprime (d * n * a - 1) (d * n ^ 2) := by
  have h : Nat.Coprime (d * n * a - 1) (d * n * a) := by
    simpa only [Nat.sub_add_cancel hp] using
      (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (d * n * a - 1)))
  obtain ⟨hd, hn⟩ := Nat.coprime_mul_iff_right.mp (h.of_dvd_right (dvd_mul_right _ a))
  exact hd.mul_right (hn.pow_right 2)

end TauCeti.CyclicQuotient
