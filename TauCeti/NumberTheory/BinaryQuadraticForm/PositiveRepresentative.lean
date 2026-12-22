/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive-leading representatives of indefinite binary forms

An integral binary form of positive discriminant represents a positive integer on a
primitive vector. Completing that vector to an oriented basis gives a properly equivalent
form with positive leading coefficient. Primitivity and discriminant are preserved by the
existing special-linear action. This applies to both square and nonsquare discriminants.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Theorem 7.7 and the narrow analogue.
-/

public section

open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

/-- An indefinite integral form represents a positive integer on a primitive vector. -/
theorem exists_isCoprime_eval_pos (f : BinaryQuadraticForm ℤ) (hD : 0 < f.discrim) :
    ∃ x y : ℤ, IsCoprime x y ∧ 0 < f.eval x y := by
  by_cases ha : 0 < f.a
  · exact ⟨1, 0, isCoprime_one_left, by simpa using ha⟩
  by_cases ha₀ : f.a = 0
  · have hb : f.b ≠ 0 := by
      intro hb
      simp [discrim_def, _root_.discrim, ha₀, hb] at hD
    by_cases hc : 0 < f.c
    · exact ⟨0, 1, isCoprime_one_right, by simpa using hc⟩
    rcases lt_or_gt_of_ne hb with hb | hb
    · refine ⟨f.c - 1, 1, isCoprime_one_right, ?_⟩
      rw [eval_def, ha₀]
      nlinarith
    · refine ⟨1 - f.c, 1, isCoprime_one_right, ?_⟩
      rw [eval_def, ha₀]
      nlinarith
  have ha' : f.a < 0 := by omega
  have hval : 0 < f.eval (-f.b) (2 * f.a) := by
    have hmul : f.eval (-f.b) (2 * f.a) = -f.a * f.discrim := by
      simp only [eval_def, discrim_def, _root_.discrim]
      ring
    rw [hmul]
    exact mul_pos (neg_pos.mpr ha') hD
  obtain ⟨x, y, hxy, _, _, hscale⟩ :=
    exists_isCoprime_eval_eq_gcd_sq_mul f (-f.b) (2 * f.a)
      (Or.inr (mul_ne_zero (by decide) ha₀))
  refine ⟨x, y, hxy, ?_⟩
  rw [hscale] at hval
  exact pos_of_mul_pos_right hval (sq_nonneg _)

/-- An indefinite integral form representing an integer coprime to a nonzero `M` also represents a
positive integer coprime to `M`. -/
theorem exists_eval_pos_and_isCoprime (f : BinaryQuadraticForm ℤ) (hD : 0 < f.discrim) {M : ℤ}
    (hM : M ≠ 0) {x y : ℤ} (hxy : IsCoprime (f.eval x y) M) :
    ∃ u v : ℤ, 0 < f.eval u v ∧ IsCoprime (f.eval u v) M := by
  -- Move `(x, y)` by `N = M k` times a vector `(p, q)` with `Q(p, q) ≥ 1`: the value stays in its
  -- residue class modulo `M`, and is positive once `k` is large.
  obtain ⟨p, q, -, hpq⟩ := exists_isCoprime_eval_pos f hD
  set L := 2 * f.a * x * p + f.b * (x * q + y * p) + 2 * f.c * y * q
  set k := |f.eval x y| + |L| + 1
  have hexp (N : ℤ) :
      f.eval (x + N * p) (y + N * q) = f.eval x y + N * L + N * N * f.eval p q := by
    simp only [L, eval_def]
    ring
  refine ⟨x + M * k * p, y + M * k * q, ?_, ?_⟩
  · -- With `A = |M k| ≥ k`, the value is at least `A² - A |L| - |f x y|`, and
    -- `A² ≥ A k = A (|f x y| + |L| + 1)`, so it is at least `(A - 1) |f x y| + A > 0`.
    have hk1 : 1 ≤ k := by linarith [abs_nonneg (f.eval x y), abs_nonneg L]
    have hkN : k ≤ |M * k| := by
      rw [abs_mul, abs_of_pos (by omega : 0 < k)]
      exact le_mul_of_one_le_left (by omega) (Int.one_le_abs hM)
    have hNL : -(|M * k| * |L|) ≤ M * k * L := by
      rw [← abs_mul]
      exact neg_abs_le _
    have hNN : |M * k| * |M * k| ≤ M * k * (M * k) * f.eval p q := by
      rw [abs_mul_abs_self]
      exact le_mul_of_one_le_right (mul_self_nonneg _) hpq
    have hN1 : |f.eval x y| ≤ |M * k| * |f.eval x y| :=
      le_mul_of_one_le_left (abs_nonneg _) (by omega)
    have hAk : |M * k| * (|f.eval x y| + |L| + 1) ≤ |M * k| * |M * k| :=
      mul_le_mul_of_nonneg_left hkN (abs_nonneg _)
    rw [hexp]
    linarith [neg_abs_le (f.eval x y)]
  · rw [hexp, show f.eval x y + M * k * L + M * k * (M * k) * f.eval p q =
      f.eval x y + M * (k * L + k * (M * k) * f.eval p q) by ring]
    exact hxy.add_mul_left_left _

/-- Every indefinite integral binary form has a proper representative with positive leading term. -/
theorem exists_smul_a_pos (f : BinaryQuadraticForm ℤ) (hD : 0 < f.discrim) :
    ∃ γ : SL(2, ℤ), 0 < (γ • f).a := by
  obtain ⟨x, y, hxy, hval⟩ := exists_isCoprime_eval_pos f hD
  obtain ⟨γ, hγ⟩ := exists_smul_a_eq_eval f hxy
  exact ⟨γ, hγ ▸ hval⟩

end TauCeti.BinaryQuadraticForm
