/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic

/-!
# Explicit parameters for Baker's p-adic theorem

This file constructs the explicit parameter choice for the extrapolation argument in
`TauCeti.Baker.exists_siegelConstant_ne_add_sum_mul`. For `k + 1` logarithms, put
`Kmax = (2 * k + 3) * (3 * k + 7)` and, for a sufficiently large integer `t`, `X = 2 ^ t`,
`h = X ^ (3 * k + 7)`, `L = X ^ (6 * k + 11)`, `R J = X ^ (3 * k + 7 + J)`, and
`S J = 2 ^ (Kmax - J) * X ^ (6 * k + 13)`.

Because the `p`-adic gain per zero in Schwarz's lemma is the fixed factor `r₀ > 1` rather than a
power of `h`, each extrapolation inequality compares `r₀ ^ (c * (t + 1) * X ^ m)` with
`r₀ ^ (X ^ (m + 1))` for a constant `c` independent of `t`, while the final Hermite-interpolation
inequality uses `(6 * k + 11) * (k + 3) = 6 * k ^ 2 + 29 * k + 33 < 6 * k ^ 2 + 32 * k + 41`,
the exponent of `R Kmax * S Kmax`.

## Main results

* `TauCeti.Baker.exists_extrapolation_parameters`: existence of parameters `L, h, Kmax, S, R`
  satisfying the counting, monotonicity, extrapolation, and final inequalities for any `r₀ > 1`,
  `B, G, C : ℝ`, and `lmin > 0`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2.
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124.
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Parameters.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit `65cdef5722`).
-/

public section

open Filter

namespace TauCeti.Baker

section Helpers

private abbrev paramX (t : ℕ) : ℕ := 2 ^ t

private abbrev paramH (k t : ℕ) : ℕ := paramX t ^ (3 * k + 7)

private abbrev paramL (k t : ℕ) : ℕ := paramX t ^ (6 * k + 11)

private abbrev paramR (k t J : ℕ) : ℕ := paramX t ^ (3 * k + 7 + J)

private abbrev paramKmax (k : ℕ) : ℕ := (2 * k + 3) * (3 * k + 7)

private abbrev paramS (k t J : ℕ) : ℕ := 2 ^ (paramKmax k - J) * paramX t ^ (6 * k + 13)

private abbrev houseCoeff (k M : ℕ) : ℕ :=
  M * (1 + (6 * k + 12) * (k + 3) + 3 * (k + 1) + (3 * k + 7) + (6 * k + 13) * (k + 1))

private abbrev extrapInnerCoeff (k M : ℕ) : ℕ :=
  M * (6 * k + 12) * (k + 3) + houseCoeff k M + M * (3 * k + 8 + paramKmax k) +
    M * (6 * k + 13) * 2 ^ paramKmax k + M * (k + 1)

private abbrev extrapCoeff (k D M : ℕ) : ℕ :=
  2 * M * 2 ^ paramKmax k + 1 + D * extrapInnerCoeff k M

private abbrev finalCoeff (k D M : ℕ) : ℕ :=
  D * houseCoeff k M + M + M * D * (k + 2) * 2 ^ (k + 2) + 1

private noncomputable abbrev paramHP (k t : ℕ) (G C : ℝ) : ℝ :=
  C * ((paramL k t : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G (paramL k t) (paramH k t)

private noncomputable abbrev extrapInner (k t J : ℕ) (G C : ℝ) : ℝ :=
  ((paramL k t : ℝ) + 1) ^ (k + 2) * paramHP k t G C * (paramL k t + 1) *
    (paramR k t (J + 1) : ℝ) ^ paramL k t * (2 * paramL k t * G) ^ paramS k t (J + 1) *
    G ^ ((k + 1) * paramL k t * paramR k t (J + 1))

private theorem nat_pow_le_rpow_M {r₀ : ℝ} (hr₀ : 1 ≤ r₀) {M : ℕ} (h2 : (2 : ℝ) ≤ r₀ ^ M)
    (t e : ℕ) : ((2 ^ t : ℕ) : ℝ) ^ e ≤ r₀ ^ (M * (t + 1) * e) := by
  have hX : ((2 ^ t : ℕ) : ℝ) ≤ r₀ ^ (M * t) := by
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ zero_le_two h2 t
  refine (pow_le_pow_left₀ (by positivity) hX e).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hr₀ (by nlinarith)

private theorem two_pow_add_one_le_rpow {k M : ℕ} {r₀ : ℝ} (hr₀ : 1 ≤ r₀) (h2 : (2 : ℝ) ≤ r₀ ^ M)
    (t : ℕ) : (paramL k t : ℝ) + 1 ≤ r₀ ^ (M * (6 * k + 12) * (t + 1)) := by
  have hL1 : 1 ≤ paramL k t := Nat.one_le_pow _ _ (Nat.two_pow_pos t)
  calc (paramL k t : ℝ) + 1
      ≤ 2 * (paramL k t : ℝ) := by
        have : (1 : ℝ) ≤ paramL k t := by exact_mod_cast hL1
        linarith
    _ ≤ r₀ ^ M * r₀ ^ (M * (t + 1) * (6 * k + 11)) := by
        rw [Nat.cast_pow]
        exact mul_le_mul h2 (nat_pow_le_rpow_M hr₀ h2 t _) (by positivity) (by positivity)
    _ = r₀ ^ (M + M * (t + 1) * (6 * k + 11)) := (pow_add _ _ _).symm
    _ ≤ r₀ ^ (M * (6 * k + 12) * (t + 1)) := pow_le_pow_right₀ hr₀ (by nlinarith)

private theorem two_mul_L_mul_G_le_rpow {k M : ℕ} {r₀ G : ℝ} (hr₀ : 1 ≤ r₀) (hG0 : 0 ≤ G)
    (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (t : ℕ) :
    2 * (paramL k t : ℝ) * G ≤ r₀ ^ (M * (6 * k + 13) * (t + 1)) := by
  calc 2 * (paramL k t : ℝ) * G
      ≤ r₀ ^ M * r₀ ^ (M * (t + 1) * (6 * k + 11)) * r₀ ^ M := by
        rw [Nat.cast_pow]
        exact mul_le_mul (mul_le_mul h2 (nat_pow_le_rpow_M hr₀ h2 t _) (by positivity)
          (by positivity)) hG hG0 (by positivity)
    _ = r₀ ^ (M + M * (t + 1) * (6 * k + 11) + M) := by rw [← pow_add, ← pow_add]
    _ ≤ r₀ ^ (M * (6 * k + 13) * (t + 1)) := pow_le_pow_right₀ hr₀ (by nlinarith)

private theorem pow_le_rpow_M_mul {r₀ u : ℝ} (hr₀ : 1 ≤ r₀) (hu0 : 0 ≤ u) {M a b c : ℕ}
    (hu : u ≤ r₀ ^ M) (hab : a ≤ b * c) : u ^ a ≤ r₀ ^ (M * b * c) := by
  refine (pow_le_pow_left₀ hu0 hu a).trans ?_
  rw [← pow_mul, mul_assoc]
  exact pow_le_pow_right₀ hr₀ (Nat.mul_le_mul_left M hab)

private theorem siegelEntryBound_le_rpow {k M : ℕ} {r₀ G : ℝ} (hr₀ : 1 ≤ r₀) (hG0 : 0 ≤ G)
    (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (t : ℕ) :
    siegelEntryBound k G (paramL k t) (paramH k t) ≤
      r₀ ^ (M * ((6 * k + 12) + 3 * (k + 1) + (3 * k + 7) + (6 * k + 13) * (k + 1)) *
        (t + 1) * paramX t ^ (9 * k + 18)) := by
  set X := paramX t
  set h := paramH k t
  set L := paramL k t
  have hX1 : 1 ≤ X := Nat.two_pow_pos t
  have hY : 1 ≤ X ^ (9 * k + 18) := Nat.one_le_pow _ _ hX1
  have hh2_le : h ^ 2 ≤ X ^ (9 * k + 18) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right hX1 (by omega)
  have hLh_eq : L * h = X ^ (9 * k + 18) := by rw [← pow_add]; congr 1; ring
  have hL_le : L ≤ X ^ (9 * k + 18) := Nat.pow_le_pow_right hX1 (by omega)
  rw [siegelEntryBound_def]
  have h1 : G ^ ((k + 1) * h ^ 2 + (k + 1) * L * h) ≤
      r₀ ^ (M * (2 * (k + 1)) * ((t + 1) * X ^ (9 * k + 18))) :=
    pow_le_rpow_M_mul hr₀ hG0 hG <| by
      calc (k + 1) * h ^ 2 + (k + 1) * L * h
          ≤ 2 * (k + 1) * X ^ (9 * k + 18) := by rw [mul_assoc (k + 1) L h, hLh_eq]; nlinarith
        _ = 2 * (k + 1) * (1 * X ^ (9 * k + 18)) := by ring
        _ ≤ 2 * (k + 1) * ((t + 1) * X ^ (9 * k + 18)) := by gcongr; omega
  have h2' : (L : ℝ) + 1 ≤ r₀ ^ (M * (6 * k + 12) * (t + 1) * X ^ (9 * k + 18)) :=
    (two_pow_add_one_le_rpow hr₀ h2 t).trans (pow_le_pow_right₀ hr₀ (Nat.le_mul_of_pos_right _ hY))
  have h3 : (h : ℝ) ^ L ≤ r₀ ^ (M * (3 * k + 7) * (t + 1) * X ^ (9 * k + 18)) := by
    have hh : (h : ℝ) ^ L = ((2 ^ t : ℕ) : ℝ) ^ ((3 * k + 7) * L) := by
      dsimp only [h, paramH, paramX]; rw [Nat.cast_pow, ← pow_mul]
    rw [hh]
    refine (nat_pow_le_rpow_M hr₀ h2 t _).trans (pow_le_pow_right₀ hr₀ ?_)
    calc M * (t + 1) * ((3 * k + 7) * L)
        ≤ M * (t + 1) * ((3 * k + 7) * X ^ (9 * k + 18)) := by gcongr
      _ = M * (3 * k + 7) * (t + 1) * X ^ (9 * k + 18) := by ring
  have h4 : (2 * (L : ℝ) * G) ^ ((k + 1) * h ^ 2) ≤
      r₀ ^ (M * ((6 * k + 13) * (k + 1)) * (t + 1) * X ^ (9 * k + 18)) := by
    refine (pow_le_pow_left₀ (by positivity) (two_mul_L_mul_G_le_rpow hr₀ hG0 h2 hG t) _).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_right₀ hr₀ ?_
    calc M * (6 * k + 13) * (t + 1) * ((k + 1) * h ^ 2)
        ≤ M * (6 * k + 13) * (t + 1) * ((k + 1) * X ^ (9 * k + 18)) := by gcongr
      _ = M * ((6 * k + 13) * (k + 1)) * (t + 1) * X ^ (9 * k + 18) := by ring
  have h5 : G ^ ((k + 1) * L * h) ≤ r₀ ^ (M * (k + 1) * ((t + 1) * X ^ (9 * k + 18))) :=
    pow_le_rpow_M_mul hr₀ hG0 hG <| by
      rw [mul_assoc (k + 1) L h, hLh_eq]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
  refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h1 h2' (by positivity) (by positivity))
    h3 (by positivity) (by positivity)) h4 (by positivity) (by positivity)) h5 (by positivity)
    (by positivity)).trans_eq ?_
  simp only [← pow_add]; congr 1; ring

private theorem house_bound_le_rpow {k M : ℕ} {r₀ C G : ℝ} (hr₀ : 1 ≤ r₀)
    (hG0 : 0 ≤ G) (h2 : (2 : ℝ) ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (t : ℕ) :
    paramHP k t G C ≤ r₀ ^ (houseCoeff k M * (t + 1) * paramX t ^ (9 * k + 18)) := by
  set X := paramX t
  set h := paramH k t
  set L := paramL k t
  have hY : 1 ≤ X ^ (9 * k + 18) := Nat.one_le_pow _ _ (Nat.two_pow_pos t)
  have hC_le : C ≤ r₀ ^ (M * 1 * (t + 1) * X ^ (9 * k + 18)) := by
    refine hC.trans (pow_le_pow_right₀ hr₀ ?_)
    calc M = M * 1 * 1 * 1 := by ring
      _ ≤ M * 1 * (t + 1) * X ^ (9 * k + 18) := by gcongr; omega
  have hLpow : ((L : ℝ) + 1) ^ (k + 2) ≤
      r₀ ^ (M * ((6 * k + 12) * (k + 2)) * (t + 1) * X ^ (9 * k + 18)) := by
    refine (pow_le_pow_left₀ (by positivity) (two_pow_add_one_le_rpow hr₀ h2 t) (k + 2)).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_right₀ hr₀ ?_
    calc M * (6 * k + 12) * (t + 1) * (k + 2)
        = M * ((6 * k + 12) * (k + 2)) * (t + 1) * 1 := by ring
      _ ≤ M * ((6 * k + 12) * (k + 2)) * (t + 1) * X ^ (9 * k + 18) := by gcongr
  refine (mul_le_mul (mul_le_mul hC_le hLpow (by positivity) (by positivity))
    (siegelEntryBound_le_rpow hr₀ hG0 h2 hG t)
    (siegelEntryBound_nonneg k G L h) (by positivity)).trans_eq ?_
  simp only [← pow_add, houseCoeff]; congr 1; ring

private theorem counting_bound_of_le (k t : ℕ) :
    2 * ((paramH k t ^ 2 + 1) ^ (k + 1) * paramH k t) ≤ (paramL k t + 1) ^ (k + 2) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [paramH, paramL, paramX, ← pow_succ']
  · set X := paramX t
    set h := paramH k t
    set L := paramL k t
    have hX1 : 1 ≤ X := Nat.two_pow_pos t
    have hX2 : (2 : ℝ) ≤ X := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.pos_of_ne_zero ht) : 2 ≤ X)
    have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.one_le_pow _ _ hX1
    have hLh2 : (L : ℝ) ≤ (h : ℝ) ^ 2 := by
      have h' : L ≤ X ^ (2 * (3 * k + 7)) := Nat.pow_le_pow_right hX1 (by omega)
      exact_mod_cast h'.trans_eq (by dsimp only [h, paramH, paramX]; simp only [← pow_mul]; ring)
    have hfac : (1 + ((h : ℝ) ^ 2)⁻¹) ^ (k + 1) ≤ (1 + (L : ℝ)⁻¹) ^ (k + 1) := by gcongr
    have hmain : ((h : ℝ) ^ 2 + 1) ^ (k + 1) =
        (h : ℝ) ^ (2 * (k + 1)) * (1 + ((h : ℝ) ^ 2)⁻¹) ^ (k + 1) := by
      rw [pow_mul, ← mul_pow, mul_add, mul_one, mul_inv_cancel₀ (by positivity)]
    have hR : ((L : ℝ) + 1) ^ (k + 2) = (L : ℝ) ^ (k + 2) * (1 + (L : ℝ)⁻¹) ^ (k + 2) := by
      rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ hLpos.ne']
    have hpow_nat : X * (h ^ (2 * (k + 1)) * h) = L ^ (k + 2) := by
      dsimp only [L, h]; simp only [← pow_mul, ← pow_add]; ring
    have hpow : (X : ℝ) * ((h : ℝ) ^ (2 * (k + 1)) * (h : ℝ)) = (L : ℝ) ^ (k + 2) := by
      exact_mod_cast hpow_nat
    have h1L : (1 : ℝ) ≤ 1 + (L : ℝ)⁻¹ := by linarith [inv_pos.mpr hLpos]
    exact Nat.cast_le (α := ℝ).mp (by
      push_cast
      calc (2 : ℝ) * (((h : ℝ) ^ 2 + 1) ^ (k + 1) * h)
          = 2 * ((h : ℝ) ^ (2 * (k + 1)) * h) * (1 + ((h : ℝ) ^ 2)⁻¹) ^ (k + 1) := by
              rw [hmain]; ring
        _ ≤ X * ((h : ℝ) ^ (2 * (k + 1)) * h) * (1 + (L : ℝ)⁻¹) ^ (k + 1) := by gcongr
        _ = (L : ℝ) ^ (k + 2) * (1 + (L : ℝ)⁻¹) ^ (k + 1) * 1 := by rw [hpow, mul_one]
        _ ≤ (L : ℝ) ^ (k + 2) * (1 + (L : ℝ)⁻¹) ^ (k + 1) * (1 + (L : ℝ)⁻¹) := by gcongr
        _ = ((L : ℝ) + 1) ^ (k + 2) := by rw [hR, pow_succ]; ring)

private theorem extrapolation_inner_le_rpow {k M t J : ℕ} {r₀ G C : ℝ} (hr₀ : 1 ≤ r₀)
    (hG0 : 0 ≤ G) (hC0 : 0 ≤ C) (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M)
    (hJ : J < paramKmax k) :
    extrapInner k t J G C ≤
      r₀ ^ (extrapInnerCoeff k M * (t + 1) * paramX t ^ (9 * k + 19 + J)) := by
  set Y := paramX t ^ (9 * k + 19 + J)
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hL1pow : ((paramL k t : ℝ) + 1) ^ (k + 2) * ((paramL k t : ℝ) + 1) ≤
      r₀ ^ (M * (6 * k + 12) * (k + 3) * (t + 1) * Y) := by
    rw [← pow_succ]
    refine (pow_le_pow_left₀ (by positivity) (two_pow_add_one_le_rpow hr₀ h2 t) (k + 3)).trans ?_
    rw [← pow_mul, mul_right_comm _ (t + 1) (k + 3)]
    exact pow_le_pow_right₀ hr₀ (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX1))
  have hHP_le : paramHP k t G C ≤ r₀ ^ (houseCoeff k M * (t + 1) * Y) :=
    (house_bound_le_rpow hr₀ hG0 h2 hC hG t).trans
      (pow_le_pow_right₀ hr₀ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))))
  have hR'_le : (paramR k t (J + 1) : ℝ) ^ paramL k t ≤
      r₀ ^ (M * (3 * k + 8 + paramKmax k) * (t + 1) * Y) := by
    rw [paramR, paramX, Nat.cast_pow, ← pow_mul]
    refine (nat_pow_le_rpow_M hr₀ h2 t _).trans (pow_le_pow_right₀ hr₀ ?_)
    have hL_Y : paramL k t ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
    have hJK : 3 * k + 7 + (J + 1) ≤ 3 * k + 8 + paramKmax k := by omega
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hJK hL_Y)).trans_eq (by ring)
  have h2LG_le : (2 * (paramL k t : ℝ) * G) ^ paramS k t (J + 1) ≤
      r₀ ^ (M * (6 * k + 13) * 2 ^ paramKmax k * (t + 1) * Y) := by
    refine (pow_le_pow_left₀ (by positivity)
      (two_mul_L_mul_G_le_rpow hr₀ hG0 h2 hG t) _).trans ?_
    rw [← pow_mul]
    have hS_Y : paramS k t (J + 1) ≤ 2 ^ paramKmax k * Y := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right hX1 (by omega))
    exact pow_le_pow_right₀ hr₀ ((Nat.mul_le_mul_left _ hS_Y).trans_eq (by ring))
  have hG_le : G ^ ((k + 1) * paramL k t * paramR k t (J + 1)) ≤
      r₀ ^ (M * (k + 1) * ((t + 1) * Y)) :=
    pow_le_rpow_M_mul hr₀ hG0 hG <| by
      have heq : paramL k t * paramR k t (J + 1) = Y := by
        dsimp only [paramL, paramR, Y]; rw [← pow_add]; congr 1; omega
      rw [mul_assoc (k + 1) (paramL k t), heq]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos t))
  have hHP_nn : 0 ≤ paramHP k t G C := by
    have := siegelEntryBound_nonneg k G (paramL k t) (paramH k t); positivity
  have hprod_le : (((paramL k t : ℝ) + 1) ^ (k + 2) * ((paramL k t : ℝ) + 1)) *
      paramHP k t G C * (paramR k t (J + 1) : ℝ) ^ paramL k t *
      (2 * paramL k t * G) ^ paramS k t (J + 1) *
      G ^ ((k + 1) * paramL k t * paramR k t (J + 1)) ≤
      r₀ ^ (extrapInnerCoeff k M * (t + 1) * Y) := by
    refine (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hL1pow hHP_le (by positivity)
      (by positivity)) hR'_le (by positivity) (by positivity)) h2LG_le (by positivity)
      (by positivity)) hG_le (by positivity) (by positivity)).trans_eq ?_
    simp only [← pow_add, extrapInnerCoeff]; congr 1; ring
  exact hprod_le.trans_eq' (by dsimp only [extrapInner]; ring)

private theorem extrapolation_bound_of_le {k D M t : ℕ} {r₀ B G C lmin : ℝ} (hr₀ : 1 < r₀)
    (hB0 : 0 ≤ B) (hG0 : 0 ≤ G) (hC0 : 0 ≤ C) (hlmin : 0 < lmin) (h2 : (2 : ℝ) ≤ r₀ ^ M)
    (hB : B ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M) (hl : lmin⁻¹ ≤ r₀ ^ M)
    (ht : extrapCoeff k D M * (t + 1) < 2 ^ t) :
    ∀ J < paramKmax k,
      B ^ paramS k t (J + 1) * r₀ ^ paramL k t * (extrapInner k t J G C) ^ D <
      lmin ^ paramS k t (J + 1) * r₀ ^ (paramR k t J * paramS k t (J + 1)) := by
  intro J hJ
  set Y := paramX t ^ (9 * k + 19 + J)
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hS_Y : paramS k t (J + 1) ≤ 2 ^ paramKmax k * ((t + 1) * Y) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right hX1 (by omega))).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)))
  have hrL_le : r₀ ^ paramL k t ≤ r₀ ^ (1 * (t + 1) * Y) := pow_le_pow_right₀ hr₀.le <| by
    calc paramL k t ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
      _ = 1 * 1 * Y := by ring
      _ ≤ 1 * (t + 1) * Y := by gcongr; omega
  have hHP_nn : 0 ≤ paramHP k t G C := by
    have := siegelEntryBound_nonneg k G (paramL k t) (paramH k t); positivity
  have hD_le : (extrapInner k t J G C) ^ D ≤ r₀ ^ (extrapInnerCoeff k M * (t + 1) * Y * D) :=
    (pow_le_pow_left₀ (by positivity)
      (extrapolation_inner_le_rpow (k := k) (M := M) (t := t) hr₀.le hG0 hC0 h2 hG hC hJ)
      D).trans_eq (pow_mul r₀ _ D).symm
  have hLHS : B ^ paramS k t (J + 1) * r₀ ^ paramL k t * (extrapInner k t J G C) ^ D *
      (lmin⁻¹) ^ paramS k t (J + 1) ≤ r₀ ^ (extrapCoeff k D M * (t + 1) * Y) := by
    refine (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_rpow_M_mul hr₀.le hB0 hB hS_Y) hrL_le
      (by positivity) (by positivity)) hD_le (by positivity) (by positivity))
      (pow_le_rpow_M_mul hr₀.le (by positivity) hl hS_Y)
      (by positivity) (by positivity)).trans_eq ?_
    simp only [← pow_add, extrapCoeff]; congr 1; ring
  have hRS : paramX t * Y ≤ paramR k t J * paramS k t (J + 1) := by
    have hXY : paramX t * Y = paramX t ^ (3 * k + 7 + J) * paramX t ^ (6 * k + 13) := by
      simp only [Y, ← pow_succ', ← pow_add]; congr 1; omega
    rw [hXY]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hlt := hLHS.trans_lt
    (pow_lt_pow_right₀ hr₀ ((Nat.mul_lt_mul_of_pos_right ht (Nat.one_le_pow _ _ hX1)).trans_le hRS))
  rw [inv_pow, mul_inv_lt_iff₀ (pow_pos hlmin (paramS k t (J + 1))), mul_comm (r₀ ^ _)] at hlt
  exact hlt

private theorem final_hermite_factor_le_rpow {k D M t : ℕ} {r₀ G : ℝ} (hr₀ : 1 ≤ r₀)
    (hG0 : 0 ≤ G) (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) :
    (2 * G ^ ((k + 1) * paramL k t)) ^ (D * (paramL k t + 1) ^ (k + 2)) ≤
      r₀ ^ (M * D * (k + 2) * 2 ^ (k + 2) * (t + 1) *
        paramX t ^ (6 * k ^ 2 + 29 * k + 33)) := by
  set X := paramX t
  set L := paramL k t
  set Z := X ^ (6 * k ^ 2 + 29 * k + 33)
  have hX1 : 1 ≤ X := Nat.two_pow_pos t
  have hbase : 2 * G ^ ((k + 1) * L) ≤ r₀ ^ (M * (1 + (k + 1) * L)) := by
    have hGpow : G ^ ((k + 1) * L) ≤ r₀ ^ (M * ((k + 1) * L)) :=
      (pow_le_pow_left₀ hG0 hG ((k + 1) * L)).trans_eq (pow_mul r₀ M ((k + 1) * L)).symm
    refine (mul_le_mul h2 hGpow (by positivity) (by positivity)).trans_eq ?_
    rw [← pow_add, mul_add, mul_one]
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hX1
  have hL2 : (L + 1) ^ (k + 2) ≤ 2 ^ (k + 2) * L ^ (k + 2) := by
    calc (L + 1) ^ (k + 2) ≤ (2 * L) ^ (k + 2) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (k + 2) * L ^ (k + 2) := mul_pow 2 L (k + 2)
  have hL3 : L * L ^ (k + 2) = Z := by
    dsimp only [L, Z, X]; simp only [← pow_mul, ← pow_add]; congr 1; ring
  have hexp : M * (1 + (k + 1) * L) * (D * (L + 1) ^ (k + 2)) ≤
      M * D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z := by
    have h1kL : 1 + (k + 1) * L ≤ (k + 2) * L := by nlinarith
    calc M * (1 + (k + 1) * L) * (D * (L + 1) ^ (k + 2))
        ≤ M * ((k + 2) * L) * (D * (2 ^ (k + 2) * L ^ (k + 2))) := by gcongr
      _ = M * D * (k + 2) * 2 ^ (k + 2) * Z * 1 := by rw [← hL3]; ring
      _ ≤ M * D * (k + 2) * 2 ^ (k + 2) * Z * (t + 1) := by gcongr; omega
      _ = M * D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z := by ring
  refine (pow_le_pow_left₀ (by positivity) hbase _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hr₀ hexp

private theorem final_bound_of_le {k D M t p : ℕ} {r₀ G C : ℝ} (hr₀ : 1 < r₀) (hG0 : 0 ≤ G)
    (hC0 : 0 ≤ C) (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M)
    (hp : (p : ℝ) ≤ r₀ ^ M) (ht : finalCoeff k D M * (t + 1) < 2 ^ t) :
    (C * ((paramL k t : ℝ) + 1) ^ (k + 2) *
        siegelEntryBound k G (paramL k t) (paramH k t)) ^ D * (p : ℝ) ^ paramL k t *
        (2 * G ^ ((k + 1) * paramL k t)) ^ (D * (paramL k t + 1) ^ (k + 2)) *
        r₀ ^ paramL k t <
      r₀ ^ (paramR k t (paramKmax k) * paramS k t (paramKmax k)) := by
  set X := paramX t
  set h := paramH k t
  set L := paramL k t
  set Z := X ^ (6 * k ^ 2 + 29 * k + 33)
  have hX1 : 1 ≤ X := Nat.two_pow_pos t
  have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ hX1
  have h918Z : X ^ (9 * k + 18) ≤ Z := Nat.pow_le_pow_right hX1 (by nlinarith)
  have hLZ : L ≤ Z := Nat.pow_le_pow_right hX1 (by nlinarith)
  have hHP_nn : 0 ≤ C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h := by
    have := siegelEntryBound_nonneg k G L h; positivity
  have hHP_le : (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) ^ D ≤
      r₀ ^ (D * houseCoeff k M * (t + 1) * Z) := by
    have hHP := (house_bound_le_rpow (k := k) hr₀.le hG0 h2 hC hG t).trans
      (pow_le_pow_right₀ hr₀.le (Nat.mul_le_mul_left _ h918Z))
    refine (pow_le_pow_left₀ hHP_nn hHP D).trans_eq ?_
    rw [← pow_mul]; congr 1; ring
  have hp_le : (p : ℝ) ^ L ≤ r₀ ^ (M * (t + 1) * Z) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg p) hp L).trans ?_
    rw [← pow_mul]
    refine pow_le_pow_right₀ hr₀.le ?_
    calc M * L ≤ M * Z := by gcongr
      _ = M * 1 * Z := by ring
      _ ≤ M * (t + 1) * Z := by gcongr; omega
  have hrL_le : r₀ ^ L ≤ r₀ ^ (1 * (t + 1) * Z) := pow_le_pow_right₀ hr₀.le <| by
    calc L ≤ Z := hLZ
      _ = 1 * 1 * Z := by ring
      _ ≤ 1 * (t + 1) * Z := by gcongr; omega
  have hLHS : (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) ^ D * (p : ℝ) ^ L *
      (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) * r₀ ^ L ≤
      r₀ ^ (finalCoeff k D M * (t + 1) * Z) := by
    refine (mul_le_mul (mul_le_mul (mul_le_mul hHP_le hp_le (by positivity) (by positivity))
      (final_hermite_factor_le_rpow hr₀.le hG0 h2 hG) (by positivity) (by positivity)) hrL_le
      (by positivity) (by positivity)).trans_eq ?_
    simp only [← pow_add, finalCoeff]; congr 1; ring
  have hRS : X * Z ≤ paramR k t (paramKmax k) * paramS k t (paramKmax k) := by
    have hRS_eq : paramR k t (paramKmax k) * paramS k t (paramKmax k) =
        X ^ (6 * k ^ 2 + 32 * k + 41) := by
      simp only [paramR, paramS, paramKmax, Nat.sub_self, pow_zero, one_mul, ← pow_add]
      congr 1; ring
    have hXZ_eq : X * Z = X ^ (6 * k ^ 2 + 29 * k + 34) := by dsimp only [Z]; rw [← pow_succ']
    rw [hRS_eq, hXZ_eq]
    exact Nat.pow_le_pow_right hX1 (by omega)
  exact hLHS.trans_lt (pow_lt_pow_right₀ hr₀ ((Nat.mul_lt_mul_of_pos_right ht hZ1).trans_le hRS))

private theorem abs_siegelEntryBound (k : ℕ) (G : ℝ) (L h : ℕ) :
    |siegelEntryBound k G L h| = siegelEntryBound k |G| L h := by
  rw [siegelEntryBound_def, siegelEntryBound_def]
  simp only [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1),
    abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ h),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))]

private theorem exists_extrapolation_parameters_of_nonneg (k D p : ℕ) {r₀ B G C lmin : ℝ}
    (hr₀ : 1 < r₀) (hB : 0 ≤ B) (hG : 0 ≤ G) (hC : 0 ≤ C) (hlmin : 0 < lmin) :
    ∃ L h Kmax : ℕ, ∃ S R : ℕ → ℕ,
      1 ≤ h ∧
      2 * ((h ^ 2 + 1) ^ (k + 1) * h) ≤ (L + 1) ^ (k + 2) ∧
      (S 0 ≤ h ^ 2 ∧ R 0 ≤ h ∧ ∀ J < Kmax, 2 * S (J + 1) ≤ S J) ∧
      (∀ J < Kmax,
        B ^ S (J + 1) * r₀ ^ L * (((L : ℝ) + 1) ^ (k + 2) *
          (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) * (L + 1) *
          (R (J + 1) : ℝ) ^ L * (2 * L * G) ^ S (J + 1) *
          G ^ ((k + 1) * L * R (J + 1))) ^ D <
        lmin ^ S (J + 1) * r₀ ^ (R J * S (J + 1))) ∧
      ((C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) ^ D * (p : ℝ) ^ L *
          (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) * r₀ ^ L <
        r₀ ^ (R Kmax * S Kmax)) := by
  let U : ℝ := max 2 (max B (max G (max C (max lmin⁻¹ (p : ℝ)))))
  obtain ⟨M, hM⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr₀).eventually_ge_atTop U).exists
  simp only [U, max_le_iff] at hM
  obtain ⟨h2, hB', hG', hC', hl', hp'⟩ := hM
  set Kmax := paramKmax k
  set m := max Kmax (max (extrapCoeff k D M) (finalCoeff k D M) + 1)
  set t := 2 * m
  have hm1 : 1 ≤ m := le_trans (Nat.succ_pos _) (le_max_right _ _)
  have hbound (A : ℕ) (hA : A ≤ max (extrapCoeff k D M) (finalCoeff k D M)) :
      A * (t + 1) < 2 ^ t := by
    have hAm : A + 1 ≤ m := le_trans (Nat.succ_le_succ hA) (le_max_right _ _)
    have hmul : A * (2 * m + 1) ≤ (m - 1) * (2 * m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hquad : (m - 1) * (2 * m + 1) < 2 * m ^ 2 + 1 := by
      zify [hm1]
      nlinarith
    exact (hmul.trans_lt hquad).trans_le (Nat.two_mul_sq_add_one_le_two_pow_two_mul m)
  refine ⟨paramL k t, paramH k t, Kmax, paramS k t, paramR k t,
    Nat.one_le_pow _ _ (Nat.two_pow_pos t), counting_bound_of_le k t, ⟨?_, le_rfl, ?_⟩,
    extrapolation_bound_of_le hr₀ hB hG hC hlmin h2 hB' hG' hC' hl'
      (hbound _ (le_max_left _ _)),
    final_bound_of_le hr₀ hG hC h2 hG' hC' hp' (hbound _ (le_max_right _ _))⟩
  · have h2K : 2 ^ Kmax ≤ paramX t := Nat.pow_le_pow_right (by omega) (by omega)
    calc paramS k t 0 = 2 ^ Kmax * paramX t ^ (6 * k + 13) := rfl
      _ ≤ paramX t * paramX t ^ (6 * k + 13) := by gcongr
      _ = (paramX t ^ (3 * k + 7)) ^ 2 := by simp only [paramX, ← pow_mul, ← pow_add]; congr 1; ring
  · intro J hJ
    have hsub : Kmax - J = (Kmax - (J + 1)) + 1 := by omega
    calc 2 * paramS k t (J + 1) = 2 * (2 ^ (Kmax - (J + 1)) * paramX t ^ (6 * k + 13)) := rfl
      _ = 2 ^ (Kmax - J) * paramX t ^ (6 * k + 13) := by rw [hsub, pow_succ']; ring
      _ ≤ paramS k t J := le_rfl

end Helpers

/-- **Explicit parameter choice for Baker's `p`-adic theorem.**
Given `k, D, p : ℕ`, `r₀ > 1`, `B, G, C : ℝ`, and `lmin > 0`, there exist `L, h, Kmax : ℕ` and
sequences `S, R : ℕ → ℕ` with `1 ≤ h` satisfying the counting condition, monotonicity conditions,
extrapolation inequalities, and final inequality needed by
`TauCeti.Baker.exists_siegelConstant_ne_add_sum_mul`. -/
theorem exists_extrapolation_parameters (k D p : ℕ) {r₀ B G C lmin : ℝ} (hr₀ : 1 < r₀)
    (hlmin : 0 < lmin) :
    ∃ L h Kmax : ℕ, ∃ S R : ℕ → ℕ,
      1 ≤ h ∧
      2 * ((h ^ 2 + 1) ^ (k + 1) * h) ≤ (L + 1) ^ (k + 2) ∧
      (S 0 ≤ h ^ 2 ∧ R 0 ≤ h ∧ ∀ J < Kmax, 2 * S (J + 1) ≤ S J) ∧
      (∀ J < Kmax,
        B ^ S (J + 1) * r₀ ^ L * (((L : ℝ) + 1) ^ (k + 2) *
          (C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) * (L + 1) *
          (R (J + 1) : ℝ) ^ L * (2 * L * G) ^ S (J + 1) *
          G ^ ((k + 1) * L * R (J + 1))) ^ D <
        lmin ^ S (J + 1) * r₀ ^ (R J * S (J + 1))) ∧
      ((C * ((L : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G L h) ^ D * (p : ℝ) ^ L *
          (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) * r₀ ^ L <
        r₀ ^ (R Kmax * S Kmax)) := by
  obtain ⟨L, h, Kmax, S, R, hh, h1, h2, h3, h4⟩ :=
    exists_extrapolation_parameters_of_nonneg k D p hr₀ (abs_nonneg B) (abs_nonneg G)
      (abs_nonneg C) hlmin
  refine ⟨L, h, Kmax, S, R, hh, h1, h2, fun J hJ ↦ ?_, ?_⟩
  · refine (le_abs_self _).trans_lt ?_
    simpa only [abs_mul, abs_pow, abs_siegelEntryBound,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ r₀),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1),
      abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ R (J + 1)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (L : ℝ))] using h3 J hJ
  · refine (le_abs_self _).trans_lt ?_
    simpa only [abs_mul, abs_pow, abs_siegelEntryBound,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) + 1),
      abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ p),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ r₀)] using h4

end TauCeti.Baker
