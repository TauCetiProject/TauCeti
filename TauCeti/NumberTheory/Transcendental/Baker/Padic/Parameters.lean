/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Baker.Padic.Arithmetic

import TauCeti.Algebra.Order.GroupWithZero.Pow

/-!
# Extrapolation parameters for Baker's p-adic theorem

This file proves the existence of extrapolation parameters for the argument in
`TauCeti.Baker.exists_one_le_forall_ne_add_sum_mul`. The exported theorem is purely existential
and keeps the parameter schedule in internal `private` definitions: for `k + 1` logarithms, put
`Kmax = (2 * k + 3) * (3 * k + 7)` and, for a natural number `t` above an existential threshold,
`X = 2 ^ t`, `h = X ^ (3 * k + 7)`, `L = X ^ (6 * k + 11)`, `R J = X ^ (3 * k + 7 + J)`, and
`S J = 2 ^ (Kmax - J) * X ^ (6 * k + 13)`.

Because the `p`-adic gain per zero in Schwarz's lemma is the fixed factor `r₀ > 1` rather than a
power of `h`, each extrapolation inequality compares `r₀ ^ (c * (t + 1) * X ^ m)` with
`r₀ ^ (X ^ (m + 1))` for a constant `c` independent of `t`, while the final Hermite-interpolation
inequality uses `(6 * k + 11) * (k + 3) = 6 * k ^ 2 + 29 * k + 33 < 6 * k ^ 2 + 32 * k + 41`,
the exponent of `X` in `R Kmax * S Kmax`.

## Main results

* `TauCeti.Baker.exists_extrapolation_parameters`: existence of parameters `L, h, Kmax, S, R`
  satisfying `TauCeti.Baker.IsExtrapolationParameters` for any `r₀ > 1`, `B, G, C : ℝ`, and
  `lmin > 0`.

## References

* A. Baker, *Transcendental Number Theory*, Cambridge University Press, 1975, Chapter 2 (general
  context for the extrapolation inequalities, not the explicit fixed-`r₀` parameter schedule used
  here).
* A. Brumer, *On the units of algebraic number fields*, Mathematika 14 (1967), 121–124 (general
  `p`-adic context for the extrapolation inequalities, not these parameter formulas).
* M. Karatarakis, `Mathlib/NumberTheory/Transcendental/Baker/Padic/Parameters.lean` on the
  `baker-padic` branch of `mkaratarakis/mathlib4` (commit
  `65cdef5722194f07709ab40ff46eede531f52f5d`, Apache 2.0), whose statement and fixed-`r₀` parameter
  schedule for `exists_parameters` this independent formalization follows (dropping the
  nonnegativity hypotheses on `B`, `G`, and `C` in `TauCeti.Baker.exists_extrapolation_parameters`).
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

private abbrev houseCoeff (k : ℕ) : ℕ :=
  1 + (6 * k + 12) * (k + 3) + 3 * (k + 1) + (3 * k + 7) + (6 * k + 13) * (k + 1)

private abbrev extrapInnerCoeff (k : ℕ) : ℕ :=
  (6 * k + 12) * (k + 2) + houseCoeff k + 1 + (6 * k + 13) * 2 ^ paramKmax k + (k + 1)

private abbrev extrapCoeff (k D M : ℕ) : ℕ :=
  2 * M * 2 ^ paramKmax k + 1 + M * D * extrapInnerCoeff k

private abbrev finalCoeff (k D M : ℕ) : ℕ :=
  M * D * houseCoeff k + M + M * D * (k + 2) * 2 ^ (k + 2) + 1

private noncomputable abbrev paramHP (k t : ℕ) (G C : ℝ) : ℝ :=
  C * ((paramL k t : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G (paramL k t) (paramH k t)

private lemma paramHP_nonneg (k t : ℕ) {G C : ℝ} (hC0 : 0 ≤ C) : 0 ≤ paramHP k t G C := by
  have := siegelEntryBound_nonneg k G (paramL k t) (paramH k t)
  positivity

private noncomputable abbrev extrapInner (k t J : ℕ) (G C : ℝ) : ℝ :=
  ((paramL k t : ℝ) + 1) ^ (k + 2) * paramHP k t G C *
    (paramR k t (J + 1) : ℝ) ^ paramL k t * (2 * paramL k t * G) ^ paramS k t (J + 1) *
    G ^ ((k + 1) * paramL k t * paramR k t (J + 1))

private theorem paramL_le_pow {k : ℕ} {u : ℝ} (h2 : (2 : ℝ) ≤ u) (t : ℕ) :
    (paramL k t : ℝ) ≤ u ^ ((t + 1) * (6 * k + 11)) := by
  simp only [paramL, paramX, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  exact (pow_le_pow_left₀ zero_le_two h2 _).trans
    (pow_le_pow_right₀ (one_le_two.trans h2) (by nlinarith))

private theorem paramL_add_one_le_pow {k : ℕ} {u : ℝ} (h2 : (2 : ℝ) ≤ u) (t : ℕ) :
    (paramL k t : ℝ) + 1 ≤ u ^ ((6 * k + 12) * (t + 1)) := by
  have hL1 : (1 : ℝ) ≤ paramL k t := by exact_mod_cast Nat.one_le_pow _ _ (Nat.two_pow_pos t)
  have hLpow := paramL_le_pow (k := k) h2 t
  calc (paramL k t : ℝ) + 1 ≤ 2 * (paramL k t : ℝ) := by linarith
    _ ≤ u * u ^ ((t + 1) * (6 * k + 11)) := by gcongr
    _ = u ^ ((t + 1) * (6 * k + 11) + 1) := (pow_succ' _ _).symm
    _ ≤ u ^ ((6 * k + 12) * (t + 1)) := pow_le_pow_right₀ (one_le_two.trans h2) (by nlinarith)

private theorem two_mul_paramL_mul_le_pow {k : ℕ} {u G : ℝ} (h2 : (2 : ℝ) ≤ u) (hG : G ≤ u)
    (t : ℕ) : 2 * (paramL k t : ℝ) * G ≤ u ^ ((6 * k + 13) * (t + 1)) := by
  have hLpow := paramL_le_pow (k := k) h2 t
  calc 2 * (paramL k t : ℝ) * G ≤ 2 * (paramL k t : ℝ) * u := by gcongr
    _ ≤ u * u ^ ((t + 1) * (6 * k + 11)) * u := by gcongr
    _ = u ^ ((t + 1) * (6 * k + 11) + 2) := by rw [← pow_succ', ← pow_succ]
    _ ≤ u ^ ((6 * k + 13) * (t + 1)) := pow_le_pow_right₀ (one_le_two.trans h2) (by nlinarith)

private theorem siegelEntryBound_le_pow {k : ℕ} {u G : ℝ} (hG0 : 0 ≤ G) (h2 : (2 : ℝ) ≤ u)
    (hG : G ≤ u) (t : ℕ) :
    siegelEntryBound k G (paramL k t) (paramH k t) ≤
      u ^ (((6 * k + 12) + 3 * (k + 1) + (3 * k + 7) + (6 * k + 13) * (k + 1)) *
        (t + 1) * paramX t ^ (9 * k + 18)) := by
  set Y := paramX t ^ (9 * k + 18)
  have hu : (1 : ℝ) ≤ u := one_le_two.trans h2
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hh2_le : paramH k t ^ 2 ≤ Y := by
    rw [paramH, ← pow_mul]; exact Nat.pow_le_pow_right hX1 (by omega)
  have hLh_eq : paramL k t * paramH k t = Y := by rw [paramL, paramH, ← pow_add]; congr 1; ring
  have hL_le : paramL k t ≤ Y := Nat.pow_le_pow_right hX1 (by omega)
  have h1 : G ^ ((k + 1) * paramH k t ^ 2 + (k + 1) * paramL k t * paramH k t) ≤
      u ^ (2 * (k + 1) * (t + 1) * Y) :=
    (pow_le_pow_left₀ hG0 hG _).trans <| pow_le_pow_right₀ hu <| by
      calc (k + 1) * paramH k t ^ 2 + (k + 1) * paramL k t * paramH k t
          ≤ (k + 1) * Y + (k + 1) * Y := by rw [mul_assoc (k + 1), hLh_eq]; gcongr
        _ = 2 * (k + 1) * 1 * Y := by ring
        _ ≤ 2 * (k + 1) * (t + 1) * Y := by gcongr; omega
  have h2' : (paramL k t : ℝ) + 1 ≤ u ^ ((6 * k + 12) * (t + 1) * Y) :=
    (paramL_add_one_le_pow h2 t).trans
      (pow_le_pow_right₀ hu (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hX1)))
  have h3 : (paramH k t : ℝ) ^ paramL k t ≤ u ^ ((3 * k + 7) * (t + 1) * Y) := by
    rw [paramH, paramX, Nat.cast_pow]
    push_cast
    rw [← pow_mul, ← pow_mul]
    exact (pow_le_pow_left₀ zero_le_two h2 _).trans (pow_le_pow_right₀ hu <| by
      have := Nat.mul_le_mul_left (t * (3 * k + 7)) hL_le
      nlinarith)
  have h4 : (2 * (paramL k t : ℝ) * G) ^ ((k + 1) * paramH k t ^ 2) ≤
      u ^ ((6 * k + 13) * (k + 1) * (t + 1) * Y) :=
    pow_le_pow_of_le_pow_of_mul_le hu (by positivity) (two_mul_paramL_mul_le_pow h2 hG t)
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hh2_le)).trans_eq (by ring))
  have h5 : G ^ ((k + 1) * paramL k t * paramH k t) ≤ u ^ ((k + 1) * (t + 1) * Y) :=
    (pow_le_pow_left₀ hG0 hG _).trans <| pow_le_pow_right₀ hu <| by
      rw [mul_assoc (k + 1), hLh_eq]
      exact Nat.mul_le_mul_right Y (Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos t))
  rw [siegelEntryBound_def]
  calc _ ≤ u ^ (2 * (k + 1) * (t + 1) * Y) * u ^ ((6 * k + 12) * (t + 1) * Y) *
            u ^ ((3 * k + 7) * (t + 1) * Y) * u ^ ((6 * k + 13) * (k + 1) * (t + 1) * Y) *
            u ^ ((k + 1) * (t + 1) * Y) := by gcongr
    _ = _ := by simp only [← pow_add]; congr 1; ring

private theorem paramHP_le_pow {k : ℕ} {u C G : ℝ} (hG0 : 0 ≤ G) (h2 : (2 : ℝ) ≤ u)
    (hC : C ≤ u) (hG : G ≤ u) (t : ℕ) :
    paramHP k t G C ≤ u ^ (houseCoeff k * (t + 1) * paramX t ^ (9 * k + 18)) := by
  have hu : (1 : ℝ) ≤ u := one_le_two.trans h2
  set Y := paramX t ^ (9 * k + 18)
  have hY : 1 ≤ Y := Nat.one_le_pow _ _ (Nat.two_pow_pos t)
  have hC_le : C ≤ u ^ (1 * (t + 1) * Y) :=
    hC.trans <| (pow_one u).symm.trans_le (pow_le_pow_right₀ hu (by nlinarith))
  have hLpow : ((paramL k t : ℝ) + 1) ^ (k + 2) ≤ u ^ ((6 * k + 12) * (k + 2) * (t + 1) * Y) :=
    pow_le_pow_of_le_pow_of_mul_le hu (by positivity) (paramL_add_one_le_pow h2 t)
      ((Nat.le_mul_of_pos_right _ hY).trans_eq (by ring))
  have hS := siegelEntryBound_le_pow (k := k) hG0 h2 hG t
  calc C * ((paramL k t : ℝ) + 1) ^ (k + 2) * siegelEntryBound k G (paramL k t) (paramH k t)
      ≤ u ^ (1 * (t + 1) * Y) * u ^ ((6 * k + 12) * (k + 2) * (t + 1) * Y) *
          u ^ (((6 * k + 12) + 3 * (k + 1) + (3 * k + 7) + (6 * k + 13) * (k + 1)) *
            (t + 1) * Y) := by
        have := siegelEntryBound_nonneg k G (paramL k t) (paramH k t)
        gcongr
    _ = _ := by simp only [← pow_add, houseCoeff]; congr 1; ring

private theorem two_mul_paramH_sq_add_one_pow_mul_le (k t : ℕ) :
    2 * ((paramH k t ^ 2 + 1) ^ (k + 1) * paramH k t) ≤ (paramL k t + 1) ^ (k + 2) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [paramH, paramL, paramX, ← pow_succ']
  · set X := paramX t
    set h := paramH k t
    set L := paramL k t
    have hX1 : 1 ≤ X := Nat.two_pow_pos t
    have hX2 : 2 ≤ X := Nat.le_self_pow ht 2
    have hLh2 : L ≤ h ^ 2 :=
      (Nat.pow_le_pow_right hX1 (by omega : 6 * k + 11 ≤ 2 * (3 * k + 7))).trans_eq
        (by dsimp only [h, paramH]; rw [← pow_mul]; ring)
    have hstep : (L * (h ^ 2 + 1)) ^ (k + 1) ≤ ((L + 1) * h ^ 2) ^ (k + 1) :=
      Nat.pow_le_pow_left (by nlinarith) _
    have hpow : X * (h ^ (2 * (k + 1)) * h) = L ^ (k + 2) := by
      dsimp only [L, h]; simp only [← pow_mul, ← pow_add]; ring
    have hLpos : 0 < L ^ (k + 1) := pow_pos (Nat.one_le_pow _ _ hX1) _
    refine Nat.le_of_mul_le_mul_left ?_ hLpos
    calc L ^ (k + 1) * (2 * ((h ^ 2 + 1) ^ (k + 1) * h))
        = 2 * h * (L * (h ^ 2 + 1)) ^ (k + 1) := by rw [mul_pow]; ring
      _ ≤ 2 * h * ((L + 1) * h ^ 2) ^ (k + 1) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (h ^ (2 * (k + 1)) * h) * (L + 1) ^ (k + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ X * (h ^ (2 * (k + 1)) * h) * (L + 1) ^ (k + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hX2)
      _ = L ^ (k + 1) * ((L + 1) ^ (k + 1) * L) := by rw [hpow, pow_succ]; ring
      _ ≤ L ^ (k + 1) * (L + 1) ^ (k + 2) :=
          Nat.mul_le_mul_left _ (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_succ L))

private theorem paramR_pow_paramL_le_pow {k t J : ℕ} {u : ℝ} (h2 : (2 : ℝ) ≤ u) :
    (paramR k t (J + 1) : ℝ) ^ paramL k t ≤ u ^ ((t + 1) * paramX t ^ (9 * k + 19 + J)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa [paramR, paramX] using one_le_two.trans h2
  · rw [paramR, paramX, Nat.cast_pow]
    push_cast
    rw [← pow_mul, ← pow_mul]
    have hlt : 3 * k + 7 + (J + 1) ≤ paramX t ^ (3 * k + 7 + (J + 1)) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_self_pow ht0 2) _)
    have hmul : (3 * k + 7 + (J + 1)) * paramL k t ≤ paramX t ^ (9 * k + 19 + J) :=
      (Nat.mul_le_mul_right _ hlt).trans_eq <| by
        dsimp only [paramL]; rw [← pow_add]; congr 1; omega
    exact (pow_le_pow_left₀ zero_le_two h2 _).trans
      (pow_le_pow_right₀ (one_le_two.trans h2) (Nat.mul_le_mul (Nat.le_succ t) hmul))

private theorem extrapInner_le_pow {k t J : ℕ} {u G C : ℝ} (hG0 : 0 ≤ G) (hC0 : 0 ≤ C)
    (h2 : (2 : ℝ) ≤ u) (hG : G ≤ u) (hC : C ≤ u) :
    extrapInner k t J G C ≤ u ^ (extrapInnerCoeff k * (t + 1) * paramX t ^ (9 * k + 19 + J)) := by
  have hu : (1 : ℝ) ≤ u := one_le_two.trans h2
  set Y := paramX t ^ (9 * k + 19 + J)
  set L := paramL k t
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hL1pow : ((L : ℝ) + 1) ^ (k + 2) ≤ u ^ ((6 * k + 12) * (k + 2) * (t + 1) * Y) :=
    pow_le_pow_of_le_pow_of_mul_le hu (by positivity) (paramL_add_one_le_pow h2 t)
      ((Nat.le_mul_of_pos_right _ (Nat.one_le_pow (9 * k + 19 + J) _ hX1)).trans_eq (by ring))
  have hHP_le : paramHP k t G C ≤ u ^ (houseCoeff k * (t + 1) * Y) :=
    (paramHP_le_pow hG0 h2 hC hG t).trans
      (pow_le_pow_right₀ hu (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))))
  have hR'_le := paramR_pow_paramL_le_pow (k := k) (t := t) (J := J) h2
  have h2LG_le : (2 * (L : ℝ) * G) ^ paramS k t (J + 1) ≤
      u ^ ((6 * k + 13) * 2 ^ paramKmax k * (t + 1) * Y) :=
    pow_le_pow_of_le_pow_of_mul_le hu (by positivity) (two_mul_paramL_mul_le_pow h2 hG t) <|
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.sub_le _ _))
        (Nat.pow_le_pow_right hX1 (by omega : 6 * k + 13 ≤ 9 * k + 19 + J)))).trans_eq (by ring)
  have hG_le : G ^ ((k + 1) * L * paramR k t (J + 1)) ≤ u ^ ((k + 1) * (t + 1) * Y) :=
    (pow_le_pow_left₀ hG0 hG _).trans <| pow_le_pow_right₀ hu <| by
      have heq : L * paramR k t (J + 1) = Y := by rw [← pow_add]; congr 1; omega
      rw [mul_assoc (k + 1), heq]
      exact Nat.mul_le_mul_right Y (Nat.le_mul_of_pos_right (k + 1) (Nat.succ_pos t))
  have := paramHP_nonneg k t (G := G) hC0
  calc extrapInner k t J G C
      = ((L : ℝ) + 1) ^ (k + 2) * paramHP k t G C * (paramR k t (J + 1) : ℝ) ^ L *
          (2 * L * G) ^ paramS k t (J + 1) * G ^ ((k + 1) * L * paramR k t (J + 1)) := rfl
    _ ≤ u ^ ((6 * k + 12) * (k + 2) * (t + 1) * Y) * u ^ (houseCoeff k * (t + 1) * Y) *
          u ^ ((t + 1) * Y) * u ^ ((6 * k + 13) * 2 ^ paramKmax k * (t + 1) * Y) *
          u ^ ((k + 1) * (t + 1) * Y) := by gcongr
    _ = _ := by simp only [← pow_add, extrapInnerCoeff]; congr 1; ring

private theorem forall_mul_extrapInner_pow_lt {k D M t : ℕ} {r₀ B G C lmin : ℝ} (hr₀ : 1 < r₀)
    (hB0 : 0 ≤ B) (hG0 : 0 ≤ G) (hC0 : 0 ≤ C) (hlmin : 0 < lmin) (h2 : (2 : ℝ) ≤ r₀ ^ M)
    (hB : B ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M) (hl : lmin⁻¹ ≤ r₀ ^ M)
    (ht : extrapCoeff k D M * (t + 1) < 2 ^ t) :
    ∀ J, B ^ paramS k t (J + 1) * r₀ ^ paramL k t * (extrapInner k t J G C) ^ D <
      lmin ^ paramS k t (J + 1) * r₀ ^ (paramR k t J * paramS k t (J + 1)) := by
  intro J
  set Y := paramX t ^ (9 * k + 19 + J)
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hS_Y : paramS k t (J + 1) ≤ 2 ^ paramKmax k * ((t + 1) * Y) :=
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right hX1 (by omega))).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos t)))
  have hrL_le : r₀ ^ paramL k t ≤ r₀ ^ (1 * (t + 1) * Y) := pow_le_pow_right₀ hr₀.le <| by
    rw [one_mul]
    exact (Nat.pow_le_pow_right hX1 (by omega) : paramL k t ≤ Y).trans
      (Nat.le_mul_of_pos_left Y (Nat.succ_pos t))
  have hHP_nn : 0 ≤ paramHP k t G C := paramHP_nonneg k t hC0
  have hD_le : (extrapInner k t J G C) ^ D ≤ r₀ ^ (M * D * extrapInnerCoeff k * (t + 1) * Y) :=
    (pow_le_pow_left₀ (by positivity) (extrapInner_le_pow hG0 hC0 h2 hG hC) D).trans_eq
      (by simp only [← pow_mul]; congr 1; ring)
  have hB_le : B ^ paramS k t (J + 1) ≤ r₀ ^ (M * 2 ^ paramKmax k * ((t + 1) * Y)) :=
    pow_le_pow_of_le_pow_of_mul_le hr₀.le hB0 hB (by nlinarith)
  have hl_le : (lmin⁻¹) ^ paramS k t (J + 1) ≤ r₀ ^ (M * 2 ^ paramKmax k * ((t + 1) * Y)) :=
    pow_le_pow_of_le_pow_of_mul_le hr₀.le (by positivity) hl (by nlinarith)
  have hLHS : B ^ paramS k t (J + 1) * r₀ ^ paramL k t * (extrapInner k t J G C) ^ D *
      (lmin⁻¹) ^ paramS k t (J + 1) ≤ r₀ ^ (extrapCoeff k D M * (t + 1) * Y) := calc
    _ ≤ r₀ ^ (M * 2 ^ paramKmax k * ((t + 1) * Y)) * r₀ ^ (1 * (t + 1) * Y) *
          r₀ ^ (M * D * extrapInnerCoeff k * (t + 1) * Y) *
          r₀ ^ (M * 2 ^ paramKmax k * ((t + 1) * Y)) := by gcongr
    _ = _ := by simp only [← pow_add, extrapCoeff]; congr 1; ring
  have hRS : paramX t * Y ≤ paramR k t J * paramS k t (J + 1) := by
    have hXY : paramX t * Y = paramX t ^ (3 * k + 7 + J) * paramX t ^ (6 * k + 13) := by
      simp only [Y, ← pow_succ', ← pow_add]; congr 1; omega
    rw [hXY]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have hlt := hLHS.trans_lt <| pow_lt_pow_right₀ hr₀ <|
    (Nat.mul_lt_mul_of_pos_right ht (Nat.one_le_pow _ _ hX1)).trans_le hRS
  rwa [inv_pow, mul_inv_lt_iff₀ (pow_pos hlmin (paramS k t (J + 1))), mul_comm (r₀ ^ _)] at hlt

private theorem two_mul_pow_pow_le_pow {k D t : ℕ} {u G : ℝ} (hG0 : 0 ≤ G) (h2 : (2 : ℝ) ≤ u)
    (hG : G ≤ u) :
    (2 * G ^ ((k + 1) * paramL k t)) ^ (D * (paramL k t + 1) ^ (k + 2)) ≤
      u ^ (D * (k + 2) * 2 ^ (k + 2) * (t + 1) * paramX t ^ (6 * k ^ 2 + 29 * k + 33)) := by
  set L := paramL k t
  set Z := paramX t ^ (6 * k ^ 2 + 29 * k + 33)
  have hX1 : 1 ≤ paramX t := Nat.two_pow_pos t
  have hbase : 2 * G ^ ((k + 1) * L) ≤ u ^ (1 + (k + 1) * L) := by
    have hGpow : G ^ ((k + 1) * L) ≤ u ^ ((k + 1) * L) := pow_le_pow_left₀ hG0 hG _
    calc 2 * G ^ ((k + 1) * L) ≤ u * u ^ ((k + 1) * L) := by gcongr
      _ = u ^ (1 + (k + 1) * L) := by rw [← pow_succ', add_comm]
  have hL1 : 1 ≤ L := Nat.one_le_pow _ _ hX1
  have hL2 : (L + 1) ^ (k + 2) ≤ 2 ^ (k + 2) * L ^ (k + 2) :=
    (Nat.pow_le_pow_left (by omega : L + 1 ≤ 2 * L) _).trans_eq (mul_pow 2 L (k + 2))
  have hL3 : L * L ^ (k + 2) = Z := by
    dsimp only [L, Z]; simp only [← pow_mul, ← pow_add]; congr 1; ring
  have hexp : (1 + (k + 1) * L) * (D * (L + 1) ^ (k + 2)) ≤
      D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z := by
    have h1kL : 1 + (k + 1) * L ≤ (k + 2) * L := by nlinarith
    calc (1 + (k + 1) * L) * (D * (L + 1) ^ (k + 2))
        ≤ ((k + 2) * L) * (D * (2 ^ (k + 2) * L ^ (k + 2))) := by gcongr
      _ = D * (k + 2) * 2 ^ (k + 2) * Z * 1 := by rw [← hL3]; ring
      _ ≤ D * (k + 2) * 2 ^ (k + 2) * Z * (t + 1) := by gcongr; omega
      _ = D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z := by ring
  exact pow_le_pow_of_le_pow_of_mul_le (one_le_two.trans h2) (by positivity) hbase hexp

private theorem paramHP_pow_mul_lt_pow {k D M t p : ℕ} {r₀ G C : ℝ} (hr₀ : 1 < r₀) (hG0 : 0 ≤ G)
    (hC0 : 0 ≤ C) (h2 : (2 : ℝ) ≤ r₀ ^ M) (hG : G ≤ r₀ ^ M) (hC : C ≤ r₀ ^ M)
    (hp : (p : ℝ) ≤ r₀ ^ M) (ht : finalCoeff k D M * (t + 1) < 2 ^ t) :
    (paramHP k t G C) ^ D * (p : ℝ) ^ paramL k t *
        (2 * G ^ ((k + 1) * paramL k t)) ^ (D * (paramL k t + 1) ^ (k + 2)) *
        r₀ ^ paramL k t <
      r₀ ^ (paramR k t (paramKmax k) * paramS k t (paramKmax k)) := by
  set X := paramX t
  set L := paramL k t
  set Z := X ^ (6 * k ^ 2 + 29 * k + 33)
  have hX1 : 1 ≤ X := Nat.two_pow_pos t
  have hZ1 : 1 ≤ Z := Nat.one_le_pow _ _ hX1
  have h918Z : X ^ (9 * k + 18) ≤ Z := Nat.pow_le_pow_right hX1 (by nlinarith)
  have hLZ : L ≤ Z := Nat.pow_le_pow_right hX1 (by nlinarith)
  have hHP_nn : 0 ≤ paramHP k t G C := paramHP_nonneg k t hC0
  have hHP_le : (paramHP k t G C) ^ D ≤ r₀ ^ (M * D * houseCoeff k * (t + 1) * Z) :=
    (pow_le_pow_left₀ hHP_nn ((paramHP_le_pow hG0 h2 hC hG t).trans
      (pow_le_pow_right₀ (one_le_two.trans h2) (Nat.mul_le_mul_left _ h918Z))) D).trans_eq
      (by simp only [← pow_mul]; congr 1; ring)
  have hp_le : (p : ℝ) ^ L ≤ r₀ ^ (M * (t + 1) * Z) :=
    pow_le_pow_of_le_pow_of_mul_le hr₀.le (Nat.cast_nonneg p) hp
      ((Nat.mul_le_mul_left M (hLZ.trans (Nat.le_mul_of_pos_left Z (Nat.succ_pos t)))).trans_eq
        (mul_assoc M (t + 1) Z).symm)
  have hrL_le : r₀ ^ L ≤ r₀ ^ (1 * (t + 1) * Z) := pow_le_pow_right₀ hr₀.le (by nlinarith)
  have hFH : (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) ≤
      r₀ ^ (M * D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z) :=
    (two_mul_pow_pow_le_pow hG0 h2 hG).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have hLHS : (paramHP k t G C) ^ D * (p : ℝ) ^ L *
      (2 * G ^ ((k + 1) * L)) ^ (D * (L + 1) ^ (k + 2)) * r₀ ^ L ≤
      r₀ ^ (finalCoeff k D M * (t + 1) * Z) := calc
    _ ≤ r₀ ^ (M * D * houseCoeff k * (t + 1) * Z) * r₀ ^ (M * (t + 1) * Z) *
          r₀ ^ (M * D * (k + 2) * 2 ^ (k + 2) * (t + 1) * Z) * r₀ ^ (1 * (t + 1) * Z) := by
        gcongr
    _ = _ := by simp only [← pow_add, finalCoeff]; congr 1; ring
  have hRS : X * Z ≤ paramR k t (paramKmax k) * paramS k t (paramKmax k) := by
    have hRS_eq : paramR k t (paramKmax k) * paramS k t (paramKmax k) =
        X ^ (6 * k ^ 2 + 32 * k + 41) := by
      simp only [paramR, paramS, paramKmax, Nat.sub_self, pow_zero, one_mul, ← pow_add]
      congr 1; ring
    have hXZ_eq : X * Z = X ^ (6 * k ^ 2 + 29 * k + 34) := by dsimp only [Z]; rw [← pow_succ']
    rw [hRS_eq, hXZ_eq]
    exact Nat.pow_le_pow_right hX1 (by omega)
  exact hLHS.trans_lt (pow_lt_pow_right₀ hr₀ ((Nat.mul_lt_mul_of_pos_right ht hZ1).trans_le hRS))

private theorem exists_extrapolation_parameters_of_nonneg (k D p : ℕ) {r₀ B G C lmin : ℝ}
    (hr₀ : 1 < r₀) (hB : 0 ≤ B) (hG : 0 ≤ G) (hC : 0 ≤ C) (hlmin : 0 < lmin) :
    ∃ L h Kmax : ℕ, ∃ S R : ℕ → ℕ,
      IsExtrapolationParameters k D p r₀ B G C lmin L h Kmax S R := by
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
    Nat.one_le_pow _ _ (Nat.two_pow_pos t), two_mul_paramH_sq_add_one_pow_mul_le k t, ?_, le_rfl,
    ?_, fun J _ ↦ forall_mul_extrapInner_pow_lt hr₀ hB hG hC hlmin h2 hB' hG' hC' hl'
      (hbound _ (le_max_left _ _)) J,
    paramHP_pow_mul_lt_pow hr₀ hG hC h2 hG' hC' hp' (hbound _ (le_max_right _ _))⟩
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

/-- **Existence of extrapolation parameters for Baker's `p`-adic theorem.**
Given `k, D, p : ℕ`, `B, G, C : ℝ`, `r₀ > 1`, and `lmin > 0`, there exist `L, h, Kmax : ℕ` and
sequences `S, R : ℕ → ℕ` satisfying `TauCeti.Baker.IsExtrapolationParameters`. -/
theorem exists_extrapolation_parameters (k D p : ℕ) (B G C : ℝ) {r₀ lmin : ℝ} (hr₀ : 1 < r₀)
    (hlmin : 0 < lmin) :
    ∃ L h Kmax : ℕ, ∃ S R : ℕ → ℕ,
      IsExtrapolationParameters k D p r₀ B G C lmin L h Kmax S R := by
  obtain ⟨L, h, Kmax, S, R, hp⟩ :=
    exists_extrapolation_parameters_of_nonneg k D p hr₀ (abs_nonneg B) (abs_nonneg G)
      (abs_nonneg C) hlmin
  have hr₀' : |r₀| = r₀ := abs_of_nonneg (zero_le_one.trans hr₀.le)
  have hL1 : |(L : ℝ) + 1| = (L : ℝ) + 1 := abs_of_nonneg (by positivity)
  have hS : |siegelEntryBound k G L h| = siegelEntryBound k |G| L h := by
    rw [abs_of_nonneg (siegelEntryBound_nonneg k G L h), siegelEntryBound_abs]
  refine ⟨L, h, Kmax, S, R, hp.one_le_h, hp.counting, hp.initial_S, hp.initial_R, hp.halving,
    fun J hJ ↦ (le_abs_self _).trans_lt ?_, (le_abs_self _).trans_lt ?_⟩
  · simpa only [abs_mul, abs_pow, hS, hr₀', hL1, abs_two, Nat.abs_cast] using hp.extrap J hJ
  · simpa only [abs_mul, abs_pow, hS, hr₀', hL1, abs_two, Nat.abs_cast] using hp.final

end TauCeti.Baker
