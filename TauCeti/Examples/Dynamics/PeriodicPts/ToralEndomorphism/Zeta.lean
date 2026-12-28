/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.CatMap
public import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism.Zeta
public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Int.NatAbs
import TauCeti.Dynamics.PeriodicPts.ToralEndomorphism

/-!
# Zeta functions of automorphisms of the two-torus: examples and a counterexample

For a `2 × 2` integer matrix `A` with determinant `δ = ± 1`, trace `τ ≠ 0` of sign `σ` and
`1 + δ ≤ |τ|`, the Artin–Mazur zeta function of the toral endomorphism `f_A` is
`(1 - σ t) (1 - σ δ t) / (1 - |τ| t + δ t²)`
(`TauCeti.artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace`). This file evaluates it for one
matrix in each of the four sign cases of `(σ, δ)` and reads off coefficients:

* the cat map `!![2, 1; 1, 1]` (`σ = δ = 1`): `ζ(t) = (1 - t)² / (1 - 3 t + t²)`, whose coefficient
  of `tⁿ` is the Fibonacci number `F₂ₙ` for `n ≠ 0`, so `ζ(t) = 1 + t + 3 t² + 8 t³ + 21 t⁴ + ⋯`.
  It is the reciprocal of the homological zeta function `(1 - 3 t + t²) / (1 - t)²` of the cat map
  (`TauCeti.subst_exp_two_sub_trace_catMap_pow`);
* the golden map `!![0, 1; 1, 1]` (`σ = 1`, `δ = -1`): `ζ(t) = (1 - t²) / (1 - t - t²)`, whose
  coefficient of `tⁿ` is `Fₙ` for `n ≠ 0`;
* `!![-3, 1; -1, 0]` (`σ = -1`, `δ = 1`): `ζ(t) = (1 + t)² / (1 - 3 t + t²)`, with coefficient
  `5 F₂ₙ` for `n ≠ 0`, so `ζ(t) = 1 + 5 t + 15 t² + ⋯`;
* `!![3, 1; 1, 0]` (`σ = 1`, `δ = -1`): `ζ(t) = (1 - t²) / (1 - 3 t - t²) = 1 + 3 t + 9 t² + 30 t³
  + ⋯`;
* `!![-2, 1; 1, 0]` (`σ = δ = -1`): `ζ(t) = (1 + t) (1 - t) / (1 - 2 t - t²) = 1 + 2 t + 4 t² +
  10 t³ + ⋯`.

The hypothesis `δ = ± 1` cannot be dropped from
`TauCeti.artinMazurZeta_toralEndomorphism_mul`, even for hyperbolic matrices. The matrix
`diag(2, 3)` is hyperbolic, and the `n`-th iterate of its toral endomorphism has
`(2ⁿ - 1) (3ⁿ - 1)` fixed points, so its zeta function is
`(1 - 2 t) (1 - 3 t) / ((1 - t) (1 - 6 t))`. The formula would give
`(1 - t) (1 - 6 t) / (1 - 5 t + 6 t²)` instead, and the two differ in the coefficient of `t`
(`TauCeti.artinMazurZeta_toralEndomorphism_two_three_mul_ne`).

All identities of power series are stated without inverses, as in
`TauCeti.artinMazurZeta_toralEndomorphism_mul`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, Proposition 1
  and Example 2.
-/

public section

open Function Matrix PowerSeries

namespace TauCeti

/-- If `Z (1 - a X + b X²) = R`, the coefficients of `Z` satisfy
`zₙ₊₂ = a zₙ₊₁ - b zₙ + rₙ₊₂`. -/
private theorem coeff_add_two_of_mul_eq {Z R : ℚ⟦X⟧} {a b : ℚ}
    (h : Z * (1 - C a * X + C b * X ^ 2) = R) (n : ℕ) :
    coeff (n + 2) Z = a * coeff (n + 1) Z - b * coeff n Z + coeff (n + 2) R := by
  rw [← h, mul_add, mul_sub, mul_one, mul_left_comm, ← mul_assoc, mul_left_comm, ← mul_assoc,
    map_add, map_sub, coeff_succ_mul_X, coeff_mul_X_pow, coeff_C_mul, coeff_C_mul]
  ring

/-- If `Z (1 - a X + b X²) = R`, then `z₁ = a z₀ + r₁`. -/
private theorem coeff_one_of_mul_eq {Z R : ℚ⟦X⟧} {a b : ℚ}
    (h : Z * (1 - C a * X + C b * X ^ 2) = R) :
    coeff 1 Z = a * coeff 0 Z + coeff 1 R := by
  rw [← h, mul_add, mul_sub, mul_one, mul_left_comm, ← mul_assoc, mul_left_comm, ← mul_assoc,
    map_add, map_sub, coeff_succ_mul_X, coeff_C_mul]
  simp [coeff_mul_X_pow']

/-- If `Z (1 - a X + b X²) = 1 - c X + e X²`, the first four coefficients of `Z` are `1`,
`z₁ = a - c`, `z₂ = a z₁ - b + e` and `z₃ = a z₂ - b z₁`. -/
private theorem trunc_four_of_mul_eq {Z : ℚ⟦X⟧} {a b c e : ℚ}
    (h : Z * (1 - C a * X + C b * X ^ 2) = 1 - C c * X + C e * X ^ 2) :
    trunc 4 Z = 1 + Polynomial.C (a - c) * Polynomial.X +
      Polynomial.C (a * (a - c) - b + e) * Polynomial.X ^ 2 +
      Polynomial.C (a * (a * (a - c) - b + e) - b * (a - c)) * Polynomial.X ^ 3 := by
  have h₀ : coeff 0 Z = 1 := by simpa using congrArg constantCoeff h
  have h₁ : coeff 1 Z = a - c := by
    rw [coeff_one_of_mul_eq h, h₀]
    simp [coeff_one]
    ring
  have h₂ : coeff 2 Z = a * (a - c) - b + e := by
    rw [coeff_add_two_of_mul_eq h 0, h₁, h₀]
    simp [coeff_one, coeff_X_pow]
  have h₃ : coeff 3 Z = a * (a * (a - c) - b + e) - b * (a - c) := by
    rw [coeff_add_two_of_mul_eq h 1, h₂, h₁]
    simp [coeff_one, coeff_X_pow]
  ext (_ | _ | _ | _ | k) <;>
    simp only [coeff_trunc, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_one] <;>
    simp [h₀, h₁, h₂, h₃]

/-- If `Z (1 - 3 X + X²) = 1 - c X + X²`, then `zₙ₊₁ = (3 - c) F₂ₙ₊₂` for the Fibonacci
numbers `F`. -/
private theorem coeff_succ_eq_mul_fib {Z : ℚ⟦X⟧} {c : ℚ}
    (h : Z * (1 - C 3 * X + C 1 * X ^ 2) = 1 - C c * X + C 1 * X ^ 2) (n : ℕ) :
    coeff (n + 1) Z = (3 - c) * Nat.fib (2 * n + 2) := by
  have h0 : constantCoeff Z = 1 := by simpa using congrArg constantCoeff h
  have hR (n : ℕ) : coeff (n + 1 + 2) (1 - C c * X + C 1 * X ^ 2 : ℚ⟦X⟧) = 0 := by
    simp [coeff_X_pow, coeff_one]
  have h₁ : coeff 1 Z = 3 - c := by
    rw [coeff_one_of_mul_eq h, coeff_zero_eq_constantCoeff_apply, h0]
    simp [coeff_one]
    ring
  -- `Fₘ₊₄ = 3 Fₘ₊₂ - Fₘ`, from `Fₖ₊₂ = Fₖ + Fₖ₊₁` three times.
  have hF (m : ℕ) : (Nat.fib (m + 4) : ℚ) = 3 * Nat.fib (m + 2) - Nat.fib m := by
    have h₁ := Nat.fib_add_two (n := m)
    have h₂ := Nat.fib_add_two (n := m + 1)
    have h₃ := Nat.fib_add_two (n := m + 2)
    push_cast [h₁, h₂, h₃]
    ring
  have key (n : ℕ) : coeff (n + 1) Z = (3 - c) * Nat.fib (2 * n + 2) ∧
      coeff (n + 1 + 1) Z = (3 - c) * Nat.fib (2 * n + 4) := by
    induction n with
    | zero =>
      refine ⟨by simpa using h₁, ?_⟩
      rw [coeff_add_two_of_mul_eq h 0, h₁, coeff_zero_eq_constantCoeff_apply, h0]
      simp [coeff_X_pow, Nat.fib_add_two]
      ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [coeff_add_two_of_mul_eq h (n + 1), hR, ih.1, ih.2,
        show 2 * (n + 1) + 4 = 2 * n + 2 + 4 by ring, hF (2 * n + 2),
        show 2 * n + 2 + 2 = 2 * n + 4 by ring]
      simp
      ring
  exact (key n).1

/-! ### Arnold's cat map -/

/-- **The zeta function of the cat map.** The Artin–Mazur zeta function of the toral automorphism of
`!![2, 1; 1, 1]` (trace `3`, determinant `1`) is `(1 - t)² / (1 - 3 t + t²)`, stated without
inverses. -/
theorem artinMazurZeta_toralEndomorphism_catMap_mul :
    artinMazurZeta (toralEndomorphism catMap) * (1 - 3 * X + X ^ 2) = (1 - X) ^ 2 := by
  rw [catMap_def]
  have h := artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace (A := !![2, 1; 1, 1])
    (by rw [det_fin_two_of]; decide) (by decide) (by decide)
  norm_num [trace_fin_two, det_fin_two_of, Int.sign_eq_one_of_pos, map_ofNat] at h
  linear_combination h

/-- The coefficients of the zeta function of the cat map are the Fibonacci numbers of even index:
`ζ(t) = 1 + t + 3 t² + 8 t³ + 21 t⁴ + ⋯`, with coefficient `F₂ₙ` at `tⁿ` for `n ≠ 0`. -/
theorem coeff_artinMazurZeta_toralEndomorphism_catMap {n : ℕ} (hn : n ≠ 0) :
    coeff n (artinMazurZeta (toralEndomorphism catMap)) = Nat.fib (2 * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h : artinMazurZeta (toralEndomorphism catMap) * (1 - C 3 * X + C 1 * X ^ 2) =
      1 - C 2 * X + C 1 * X ^ 2 := by
    simp only [map_ofNat, map_one, one_mul]
    linear_combination artinMazurZeta_toralEndomorphism_catMap_mul
  rw [coeff_succ_eq_mul_fib h, mul_add_one]
  norm_num

/-- The zeta function of the cat map is the reciprocal of its homological (signed Lefschetz) zeta
function `exp (∑ₙ (2 - tr (Pⁿ)) tⁿ / n) = (1 - 3 t + t²) / (1 - t)²`
(`TauCeti.subst_exp_two_sub_trace_catMap_pow`): every fixed point of `f_Pⁿ`, `n ≥ 1`, has
Lefschetz sign `-1`. -/
theorem artinMazurZeta_toralEndomorphism_catMap_mul_subst_exp_two_sub_trace_catMap_pow :
    artinMazurZeta (toralEndomorphism catMap) *
        (exp ℚ).subst (mk fun n ↦ (n : ℚ)⁻¹ • (2 - ((catMap ^ n).trace : ℚ))) = 1 := by
  rw [← logOf_inj (by simp) constantCoeff_one, logOf_mul (by simp)
    (constantCoeff_subst_exp (by simp)), logOf_artinMazurZeta, logOf_subst_exp (by simp), logOf_one]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [map_add, coeff_mk, coeff_mk, ← smul_add, natCard_fixedPoints_iterate_toralEndomorphism,
    Nat.cast_natAbs, abs_of_neg (det_one_sub_catMap_pow_neg hn),
    det_one_sub_catMap_pow]
  simp

/-! ### The golden map -/

/-- **The zeta function of the golden map.** The Artin–Mazur zeta function of the toral
automorphism of `!![0, 1; 1, 1]` (trace `1`, determinant `-1`) is `(1 - t²) / (1 - t - t²)`, stated
without inverses. -/
theorem artinMazurZeta_toralEndomorphism_zero_one_one_one_mul :
    artinMazurZeta (toralEndomorphism !![0, 1; 1, 1]) * (1 - X - X ^ 2) = 1 - X ^ 2 := by
  have h := artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace (A := !![0, 1; 1, 1])
    (by rw [det_fin_two_of]; decide) (by decide) (by decide)
  norm_num [trace_fin_two, det_fin_two_of] at h
  linear_combination h

/-- The coefficients of the zeta function of the golden map are the Fibonacci numbers:
`ζ(t) = 1 + t + t² + 2 t³ + 3 t⁴ + ⋯`, with coefficient `Fₙ` at `tⁿ` for `n ≠ 0`. -/
theorem coeff_artinMazurZeta_toralEndomorphism_zero_one_one_one {n : ℕ} (hn : n ≠ 0) :
    coeff n (artinMazurZeta (toralEndomorphism !![0, 1; 1, 1])) = Nat.fib n := by
  set Z := artinMazurZeta (toralEndomorphism !![(0 : ℤ), 1; 1, 1])
  have h : Z * (1 - C 1 * X + C (-1) * X ^ 2) = 1 - C 0 * X + C (-1) * X ^ 2 := by
    simp only [map_neg, map_one, map_zero, one_mul, zero_mul, neg_one_mul, sub_zero]
    linear_combination artinMazurZeta_toralEndomorphism_zero_one_one_one_mul
  have h₁ : coeff 1 Z = 1 := by
    rw [coeff_one_of_mul_eq h, coeff_zero_eq_constantCoeff_apply, constantCoeff_artinMazurZeta]
    simp
  have key (n : ℕ) : coeff (n + 1) Z = Nat.fib (n + 1) ∧ coeff (n + 1 + 1) Z = Nat.fib (n + 2) := by
    induction n with
    | zero =>
      refine ⟨by simpa using h₁, ?_⟩
      rw [coeff_add_two_of_mul_eq h 0, h₁, coeff_zero_eq_constantCoeff_apply,
        constantCoeff_artinMazurZeta]
      simp [coeff_X_pow]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [coeff_add_two_of_mul_eq h (n + 1), ih.1, ih.2, Nat.fib_add_two (n := n + 1)]
      simp [coeff_X_pow]
      ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact (key n).1

/-! ### Negative trace and negative determinant -/

/-- The Artin–Mazur zeta function of the toral automorphism of `!![-3, 1; -1, 0]` (trace `-3`,
determinant `1`) is `(1 + t)² / (1 - 3 t + t²)`, stated without inverses. -/
theorem artinMazurZeta_toralEndomorphism_neg_three_one_neg_one_zero_mul :
    artinMazurZeta (toralEndomorphism !![-3, 1; -1, 0]) * (1 - 3 * X + X ^ 2) = (1 + X) ^ 2 := by
  have h := artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace (A := !![-3, 1; -1, 0])
    (by rw [det_fin_two_of]; decide) (by decide) (by decide)
  norm_num [trace_fin_two, det_fin_two_of, Int.sign_eq_one_of_pos, map_ofNat] at h
  linear_combination h

/-- The coefficients of the zeta function of `!![-3, 1; -1, 0]` are five times those of the cat
map: `ζ(t) = 1 + 5 t + 15 t² + 40 t³ + ⋯`, with coefficient `5 F₂ₙ` at `tⁿ` for `n ≠ 0`. -/
theorem coeff_artinMazurZeta_toralEndomorphism_neg_three_one_neg_one_zero {n : ℕ} (hn : n ≠ 0) :
    coeff n (artinMazurZeta (toralEndomorphism !![-3, 1; -1, 0])) = 5 * Nat.fib (2 * n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have h : artinMazurZeta (toralEndomorphism !![-3, 1; -1, 0]) * (1 - C 3 * X + C 1 * X ^ 2) =
      1 - C (-2) * X + C 1 * X ^ 2 := by
    simp only [map_neg, map_ofNat, map_one, one_mul]
    linear_combination artinMazurZeta_toralEndomorphism_neg_three_one_neg_one_zero_mul
  rw [coeff_succ_eq_mul_fib h, mul_add_one]
  norm_num

/-- The Artin–Mazur zeta function of the toral automorphism of `!![3, 1; 1, 0]` (trace `3`,
determinant `-1`) is `(1 - t²) / (1 - 3 t - t²)`, stated without inverses. -/
theorem artinMazurZeta_toralEndomorphism_three_one_one_zero_mul :
    artinMazurZeta (toralEndomorphism !![3, 1; 1, 0]) * (1 - 3 * X - X ^ 2) = 1 - X ^ 2 := by
  have h := artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace (A := !![3, 1; 1, 0])
    (by rw [det_fin_two_of]; decide) (by decide) (by decide)
  norm_num [trace_fin_two, det_fin_two_of, Int.sign_eq_one_of_pos, map_ofNat] at h
  linear_combination h

/-- The zeta function of `!![3, 1; 1, 0]` begins `1 + 3 t + 9 t² + 30 t³`. -/
theorem trunc_artinMazurZeta_toralEndomorphism_three_one_one_zero :
    trunc 4 (artinMazurZeta (toralEndomorphism !![3, 1; 1, 0])) =
      1 + 3 * Polynomial.X + 9 * Polynomial.X ^ 2 + 30 * Polynomial.X ^ 3 := by
  have h : artinMazurZeta (toralEndomorphism !![3, 1; 1, 0]) * (1 - C 3 * X + C (-1) * X ^ 2) =
      1 - C 0 * X + C (-1) * X ^ 2 := by
    simp only [map_neg, map_ofNat, map_one, map_zero, zero_mul, sub_zero, neg_one_mul]
    linear_combination artinMazurZeta_toralEndomorphism_three_one_one_zero_mul
  rw [trunc_four_of_mul_eq h]
  norm_num [map_ofNat]

/-- The Artin–Mazur zeta function of the toral automorphism of `!![-2, 1; 1, 0]` (trace `-2`,
determinant `-1`) is `(1 + t) (1 - t) / (1 - 2 t - t²)`, stated without inverses. -/
theorem artinMazurZeta_toralEndomorphism_neg_two_one_one_zero_mul :
    artinMazurZeta (toralEndomorphism !![-2, 1; 1, 0]) * (1 - 2 * X - X ^ 2) = 1 - X ^ 2 := by
  have h := artinMazurZeta_toralEndomorphism_mul_of_le_abs_trace (A := !![-2, 1; 1, 0])
    (by rw [det_fin_two_of]; decide) (by decide) (by decide)
  norm_num [trace_fin_two, det_fin_two_of, Int.sign_eq_one_of_pos, map_ofNat] at h
  linear_combination h

/-- The zeta function of `!![-2, 1; 1, 0]` begins `1 + 2 t + 4 t² + 10 t³`. -/
theorem trunc_artinMazurZeta_toralEndomorphism_neg_two_one_one_zero :
    trunc 4 (artinMazurZeta (toralEndomorphism !![-2, 1; 1, 0])) =
      1 + 2 * Polynomial.X + 4 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 := by
  have h : artinMazurZeta (toralEndomorphism !![-2, 1; 1, 0]) * (1 - C 2 * X + C (-1) * X ^ 2) =
      1 - C 0 * X + C (-1) * X ^ 2 := by
    simp only [map_neg, map_ofNat, map_one, map_zero, zero_mul, sub_zero, neg_one_mul]
    linear_combination artinMazurZeta_toralEndomorphism_neg_two_one_one_zero_mul
  rw [trunc_four_of_mul_eq h]
  norm_num [map_ofNat]

/-! ### The determinant hypothesis cannot be dropped -/

/-- The diagonal matrix `diag(2, 3)` is hyperbolic: its eigenvalues `2` and `3` have modulus
different from `1`. -/
theorem isSpectrallyHyperbolic_diagonal_two_three :
    (diagonal ![(2 : ℤ), 3]).IsSpectrallyHyperbolic := by
  rw [isSpectrallyHyperbolic_iff, charpoly_diagonal, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Polynomial.aroots_mul (Polynomial.monic_X_sub_C _ |>.mul
    (Polynomial.monic_X_sub_C _) |>.ne_zero), Polynomial.aroots_X_sub_C,
    Polynomial.aroots_X_sub_C]
  rintro z hz
  simp only [Multiset.singleton_add, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> norm_num

/-- The `n`-th iterate of the toral endomorphism of `diag(2, 3)` has `(2ⁿ - 1) (3ⁿ - 1)` fixed
points, using `Nat.card` at `n = 0`. -/
theorem natCard_fixedPoints_iterate_toralEndomorphism_two_three (n : ℕ) :
    Nat.card (fixedPoints (⇑(toralEndomorphism (diagonal ![2, 3])))^[n]) =
      (2 ^ n - 1) * (3 ^ n - 1) := by
  rw [natCard_fixedPoints_iterate_toralEndomorphism, diagonal_pow, det_fin_two]
  have h2 := Int.natAbs_natCast_sub_natCast_of_le (one_le_pow₀ one_le_two (n := n))
  have h3 := Int.natAbs_natCast_sub_natCast_of_le (one_le_pow₀ (by norm_num : 1 ≤ 3) (n := n))
  push_cast at h2 h3
  simp [Int.natAbs_mul, h2, h3]

/-- The Artin–Mazur zeta function of the toral endomorphism of `diag(2, 3)` is
`(1 - 2 t) (1 - 3 t) / ((1 - t) (1 - 6 t))`, stated without inverses. -/
theorem artinMazurZeta_toralEndomorphism_two_three_mul :
    artinMazurZeta (toralEndomorphism (diagonal ![2, 3])) * ((1 - X) * (1 - 6 * X)) =
      (1 - 2 * X) * (1 - 3 * X) := by
  have hC (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) :=
    (map_ofNat C c).symm
  have hX : (1 - X : ℚ⟦X⟧) = 1 - C 1 * X := by rw [map_one, one_mul]
  rw [hC 6, hC 2, hC 3, hX, ← logOf_inj (by simp) (by simp), logOf_mul (by simp) (by simp),
    logOf_mul (by simp) (by simp), logOf_mul (by simp) (by simp), logOf_artinMazurZeta,
    logOf_one_sub_C_mul_X, logOf_one_sub_C_mul_X, logOf_one_sub_C_mul_X, logOf_one_sub_C_mul_X]
  ext n
  simp only [map_add, coeff_mk, ← smul_add, natCard_fixedPoints_iterate_toralEndomorphism_two_three]
  congr 1
  push_cast [Nat.one_le_two_pow, Nat.one_le_pow n 3 (by norm_num)]
  rw [show (6 : ℚ) = 2 * 3 by norm_num, mul_pow]
  ring

/-- **The determinant hypothesis is needed** in
`TauCeti.artinMazurZeta_toralEndomorphism_mul`. The matrix `A = diag(2, 3)` is hyperbolic
(`TauCeti.isSpectrallyHyperbolic_diagonal_two_three`), with trace `5`, determinant `6` and so
`σ = 1`, but its zeta function `(1 - 2 t) (1 - 3 t) / ((1 - t) (1 - 6 t))` is not
`(1 - σ t) (1 - σ δ t) / (1 - |τ| t + δ t²) = (1 - t) (1 - 6 t) / (1 - 5 t + 6 t²)`: the
coefficients of `t` are `2` and `-2`. -/
theorem artinMazurZeta_toralEndomorphism_two_three_mul_ne :
    artinMazurZeta (toralEndomorphism (diagonal ![2, 3])) *
        (1 - C ((|(diagonal ![(2 : ℤ), 3]).trace| : ℤ) : ℚ) * X +
          C (((diagonal ![(2 : ℤ), 3]).det : ℤ) : ℚ) * X ^ 2) ≠
      (1 - C (((diagonal ![(2 : ℤ), 3]).trace.sign : ℤ) : ℚ) * X) *
        (1 - C (((diagonal ![(2 : ℤ), 3]).trace.sign * (diagonal ![(2 : ℤ), 3]).det : ℤ) : ℚ) *
          X) := by
  set Z := artinMazurZeta (toralEndomorphism (diagonal ![(2 : ℤ), 3]))
  have ht : (diagonal ![(2 : ℤ), 3]).trace = 5 := by simp
  have hd : (diagonal ![(2 : ℤ), 3]).det = 6 := by simp
  have h₀ : coeff 0 Z = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_artinMazurZeta]
  -- From the true zeta function, the coefficient of `t` is `2`.
  have h : Z * (1 - C 7 * X + C 6 * X ^ 2) = 1 - C 5 * X + C 6 * X ^ 2 := by
    simp only [map_ofNat]
    linear_combination artinMazurZeta_toralEndomorphism_two_three_mul
  have h₁ : coeff 1 Z = 2 := by
    rw [coeff_one_of_mul_eq h, h₀]
    norm_num
  -- From the formula, it would be `-2`.
  rw [ht, hd, Int.sign_eq_one_of_pos (by norm_num)]
  intro h'
  have h'' : Z * (1 - C 5 * X + C 6 * X ^ 2) = 1 - C 7 * X + C 6 * X ^ 2 := by
    norm_num [map_ofNat] at h' ⊢
    linear_combination h'
  have := coeff_one_of_mul_eq h''
  rw [h₀, h₁] at this
  norm_num at this

end TauCeti
