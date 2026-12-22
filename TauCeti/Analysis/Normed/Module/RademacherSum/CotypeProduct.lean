/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Products of finite cotype-two estimates

If the cotype-two inequalities at lengths `m` and `n` hold with constants `A` and `B`,
the inequality at length `m * n` holds with constant `A * B`. Iterating gives the
constant `C ^ k` at length `n ^ k` from a bound `C` at length `n`.
These are the block estimates used to propagate a strict finite cotype gain to larger
lengths. Padding with zero vectors transfers a cotype-two inequality to families indexed
by any finite type embedding into the original one, in particular to shorter lengths.
The statements use real signs, also when the vectors belong to a complex space.
No scalar structure or completeness on the target is required.

The product estimate is stated for arbitrary finite index types, including empty ones.
It uses independent signs within each row and fresh signs on the rows; these together
have the same second moment as independent signs on all entries.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 100–103 (finite block estimates).
-/

public section

open Finset
open scoped BigOperators ENNReal

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem sum_norm_sq_le_of_norm_toLp_le {A : ℝ} (hA : 0 ≤ A) (x : ι → E)
    (h : ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x) :
    ∑ i, ‖x i‖ ^ 2 ≤ A ^ 2 * rademacherSecondMoment x ^ 2 := by
  simpa only [mul_pow, PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp] using
    (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg hA (rademacherSecondMoment_nonneg x))).mpr h

/-- Cotype-two bounds on the rows and columns give the product bound on the whole
array. The randomization uses independent real signs on all entries. -/
theorem norm_toLp_two_prod_le_mul_rademacherSecondMoment {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hι : ∀ x : ι → E, ‖WithLp.toLp 2 x‖ ≤ A * rademacherSecondMoment x)
    (hκ : ∀ x : κ → E, ‖WithLp.toLp 2 x‖ ≤ B * rademacherSecondMoment x)
    (y : ι × κ → E) :
    ‖WithLp.toLp 2 y‖ ≤ A * B * rademacherSecondMoment y := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (mul_nonneg hA hB) (rademacherSecondMoment_nonneg y))).mp
  calc
    ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i, ∑ j, ‖y (i, j)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_toLp, Fintype.sum_prod_type]
    _ ≤ B ^ 2 * ∑ i, rademacherSecondMoment (fun j ↦ y (i, j)) ^ 2 := by
      rw [mul_sum]
      gcongr with i
      exact sum_norm_sq_le_of_norm_toLp_le hB _ (hκ _)
    _ = B ^ 2 * (𝔼 δ : (ι × κ) → ℤˣ, ∑ i, ‖∑ j, δ (i, j) • y (i, j)‖ ^ 2) := by
      rw [expect_sum_comm]
      simp_rw [expect_norm_sum_units_smul_row_sq]
    _ ≤ B ^ 2 * (𝔼 δ : (ι × κ) → ℤˣ,
        A ^ 2 * rademacherSecondMoment (fun i ↦ ∑ j, δ (i, j) • y (i, j)) ^ 2) := by
      gcongr
      exact sum_norm_sq_le_of_norm_toLp_le hA _ (hι _)
    _ = (A * B * rademacherSecondMoment y) ^ 2 := by
      rw [← mul_expect, ← rademacherSecondMoment_prod_sq]
      ring

/-- A cotype-two estimate at length `n` propagates to its powers, with the corresponding
power of the constant. This includes `n = 0`, `k = 0` and spaces with zero seminorm. -/
theorem norm_toLp_two_le_pow_mul_rademacherSecondMoment {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Fin n → E, ‖WithLp.toLp 2 x‖ ≤ C * rademacherSecondMoment x)
    (k : ℕ) : ∀ x : Fin (n ^ k) → E,
      ‖WithLp.toLp 2 x‖ ≤ C ^ k * rademacherSecondMoment x := by
  induction k with
  | zero =>
    intro x
    let : Unique (Fin (n ^ 0)) := (finCongr (pow_zero n)).unique
    rw [pow_zero C, one_mul, ← rademacherMoment_two, rademacherMoment_unique two_ne_zero]
    rw [← PiLp.norm_apply_eq_norm two_ne_zero (WithLp.toLp 2 x) default,
      WithLp.ofLp_toLp]
    exact le_rfl
  | succ k ih =>
    intro x
    let e : Fin (n ^ k) × Fin n ≃ Fin (n ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ n k).symm)
    have hprod := norm_toLp_two_prod_le_mul_rademacherSecondMoment
      (pow_nonneg hC k) hC ih h (x ∘ e)
    simpa only [rademacherSecondMoment_comp_equiv, PiLp.norm_toLp_comp_equiv,
      pow_succ] using hprod

/-- A cotype-two estimate for families indexed by `ι` also holds for families indexed
by any `κ` embedding into `ι`, with the same constant: pad the family with zero vectors. -/
theorem norm_toLp_two_le_mul_rademacherSecondMoment_of_embedding {C : ℝ} (f : κ ↪ ι)
    (h : ∀ x : ι → E, ‖WithLp.toLp 2 x‖ ≤ C * rademacherSecondMoment x) (x : κ → E) :
    ‖WithLp.toLp 2 x‖ ≤ C * rademacherSecondMoment x := by
  have hnorm : ‖WithLp.toLp 2 (Function.extend f x 0)‖ = ‖WithLp.toLp 2 x‖ := by
    have hext := funext (LinearIsometry.piLpExtendByZero_apply_ofLp 2 ℤ E f (WithLp.toLp 2 x))
    rw [WithLp.ofLp_toLp] at hext
    rw [← hext, WithLp.toLp_ofLp]
    exact (LinearIsometry.piLpExtendByZero 2 ℤ E f).norm_map _
  simpa only [hnorm, rademacherSecondMoment_extend_zero f.injective] using
    h (Function.extend f x 0)

end TauCeti
