/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Roots of a tame label and the factorial level

Adapted from New.IsLabel.root_pow_eq_one in the community Riemann Hypothesis repository at
bc0e48a9c6 (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Polynomial

namespace Polynomial

/-- A root of a monic polynomial of degree at most d over the finite field with q elements
lies in a field of size q^m for some positive m at most d. If the constant term is nonzero,
the root has order dividing q^m - 1 and q^(d!) - 1. -/
theorem Monic.pow_card_pow_factorial_sub_one_eq_one_of_aeval_eq_zero
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    {P : k[X]} (hP : P.Monic) (hP₀ : P.coeff 0 ≠ 0) {d : ℕ} (hd : P.natDegree ≤ d)
    {x : K} (hx : aeval x P = 0) :
    x ^ (Nat.card k ^ d.factorial - 1) = 1 ∧
      ∃ m ∈ Set.Icc 1 d, x ^ (Nat.card k ^ m - 1) = 1 := by
  let Q := minpoly k x
  have hQ := minpoly.irreducible (show IsIntegral k x from ⟨P, hP, hx⟩)
  have hQd : Q.natDegree ≤ d := (natDegree_le_natDegree (minpoly.min k x hP hx)).trans hd
  have hQx : aeval x Q = 0 := minpoly.aeval k x
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact hP₀ ((algebraMap k K).injective (by simpa [aeval_def] using hx))
  let _ := Fintype.ofFinite k
  have hpow {m : ℕ} (hdiv : Q.natDegree ∣ m) :
      x ^ (Nat.card k ^ m - 1) = 1 := by
    have hfix : x ^ (Nat.card k ^ m) = x := by
      simpa only [Nat.card_eq_fintype_card] using
        (TauCeti.FiniteField.pow_card_pow_eq_self_iff hQ hQx).2 hdiv
    apply mul_right_cancel₀ hx₀
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ Nat.card_pos), hfix, one_mul]
  exact ⟨hpow (Nat.dvd_factorial hQ.natDegree_pos hQd),
    Q.natDegree, ⟨hQ.natDegree_pos, hQd⟩, hpow dvd_rfl⟩

end Polynomial
