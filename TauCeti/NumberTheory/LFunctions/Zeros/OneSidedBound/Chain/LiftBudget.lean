/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.FromMainInequality
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.MainAmount.Admissible

/-!
# The height budget of one lift of a chain

Let `D` be admissible data with chain length `m = 2 ^ e`, target rank `r = 3 ^ e'` and row gap
`k = r + 1 - m`, and let `d` be a dimension. This file names two scales,

* `archimedeanHeightUnit = f m b (log b)²`, with `f` the number of cyclotomic place labels;
* `denominatorBudget = errorUnit / (m k)`, with `errorUnit = errorScale (log b)³` the unit of
  loss, the budget for the denominators of one row;

and shows that bounds `B ≤ d (3 archimedeanHeightUnit + r denominatorBudget)` and
`B' ≤ 10 m x₁ + k (6 denominatorBudget - directionAmount)` give
`B + d B' ≤ d (errorScale (log b)⁴ / m - k directionAmount)`, the share of one lift in the height
of a chain. These are the shapes of the bounds for the height of the ratio of the Gram
determinants of one lift.

## Main results

In the namespace `TauCeti.OneSidedBound`:

* `AdmissibleData.three_pow_add_one_sub_two_pow_mul_log_mul_denominatorBudget`:
  `k log b denominatorBudget = errorScale (log b)⁴ / m`.
* `AdmissibleData.three_mul_archimedeanHeightUnit_add_le`: the size inequality
  `3 A + r δ + (10 m x₁ + k (6 δ - h)) ≤ k (log b · δ - h)` with `A = archimedeanHeightUnit`,
  `δ = denominatorBudget` and `h = directionAmount`.
* `AdmissibleData.add_mul_le_mul_errorScale_div_sub`: bounds `B`, `B'` by these scales give
  `B + d B' ≤ d (errorScale (log b)⁴ / m - k directionAmount)`.

## Provenance

Adapted from `New.Data.archimedeanHeightUnit`, `New.Data.liftDeterminant_height_budget_le` and
the budget step of `New.Data.heightLe_liftDeterminant_ratio` in
`src/New/OneLift/LiftVolumeHeight.lean` and `New.Data.denominatorBudget` in
`src/New/Determinant/Twist/FitTwists.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean. There the size inequality follows from the
class `HasLogBound` and uses the smaller main-pair bound `New.Data.mainPairHeightBound`; here it
is proved from the fields of `AdmissibleData` for the bound `6 denominatorBudget - directionAmount`
on the main pairs. The place count `f` is the number of cyclotomic place labels, as in
`AdmissibleData.errorScale`.
-/

public section

noncomputable section

open Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The archimedean height unit `f m b (log b)²`. -/
def archimedeanHeightUnit : ℝ :=
  (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 ^ D.e : ℕ) * D.b * log D.b ^ 2

/-- The definition of the archimedean height unit. -/
theorem archimedeanHeightUnit_def :
    D.archimedeanHeightUnit =
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (2 ^ D.e : ℕ) * D.b * log D.b ^ 2 :=
  (rfl)

/-- The denominator budget `errorUnit / (m k)` per lift and per row, with the unit of loss
`errorUnit = errorScale (log b)³`. -/
def denominatorBudget : ℝ :=
  D.errorUnit / ((2 ^ D.e : ℕ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ))

/-- The definition of the denominator budget. -/
theorem denominatorBudget_def :
    D.denominatorBudget =
      D.errorUnit / ((2 ^ D.e : ℕ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)) :=
  (rfl)

/-- `k log b denominatorBudget = errorScale (log b)⁴ / 2 ^ e`, with `k = 3 ^ e' + 1 - 2 ^ e`. -/
theorem three_pow_add_one_sub_two_pow_mul_log_mul_denominatorBudget :
    ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * (log D.b * D.denominatorBudget) =
      D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) := by
  have hk : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 D.three_pow_add_one_sub_two_pow_pos.ne'
  have hm : ((2 ^ D.e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
  rw [denominatorBudget_def, errorUnit_def]
  field_simp

/-- `12 L² + 8 L³ + 40 ≤ L⁴` for `L ≥ 64`. -/
private theorem poly_le_pow_four {L : ℝ} (hL : 64 ≤ L) : 12 * L ^ 2 + 8 * L ^ 3 + 40 ≤ L ^ 4 := by
  have h1 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L)
  have h2 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L ^ 2)
  have h3 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L ^ 3)
  rw [show L * L = L ^ 2 by ring] at h1
  rw [show L * L ^ 2 = L ^ 3 by ring] at h2
  rw [show L * L ^ 3 = L ^ 4 by ring] at h3
  linarith

/-- The arithmetic core of `three_mul_archimedeanHeightUnit_add_le`, for real numbers `F = f`,
`M = m`, `R = r`, `K = k`, `X = x`, `X₁ = x₁`, `B = b`, `L = log b` and
`δ = denominatorBudget`. -/
private theorem budget_arith {F M R K X X₁ B L δ : ℝ} (hF : 1 ≤ F) (hM : 1 ≤ M)
    (hM2 : M ^ 2 ≤ 4 * X) (hRK : R + 2 * K ≤ 4 * K) (hX : 1 ≤ X) (hX₁ : 0 ≤ X₁)
    (hX₁B : X₁ ≤ B) (hL : 64 ≤ L) (hδ : 0 ≤ δ) (hMKδ : M * K * δ = F * X * B * L ^ 3) :
    3 * (F * M * B * L ^ 2) + (R + 6 * K) * δ + 10 * M * X₁ ≤ K * L * δ := by
  have hB : 0 ≤ B := hX₁.trans hX₁B
  have hXB : X * B ≤ F * X * B := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X) hB]
  -- After multiplying by `M`, each term is a multiple of `F X B L ^ j` with `j ≤ 3`.
  have t1 : M * (3 * (F * M * B * L ^ 2)) ≤ 12 * (F * X * B) * L ^ 2 := by
    calc M * (3 * (F * M * B * L ^ 2)) = 3 * F * B * L ^ 2 * M ^ 2 := by ring
      _ ≤ 3 * F * B * L ^ 2 * (4 * X) := by gcongr
      _ = 12 * (F * X * B) * L ^ 2 := by ring
  have t2 : M * ((R + 6 * K) * δ) ≤ 8 * (F * X * B) * L ^ 3 := by
    calc M * ((R + 6 * K) * δ) ≤ M * ((8 * K) * δ) := by gcongr; linarith
      _ = 8 * (M * K * δ) := by ring
      _ = 8 * (F * X * B) * L ^ 3 := by rw [hMKδ]; ring
  have t3 : M * (10 * M * X₁) ≤ 40 * (F * X * B) := by
    calc M * (10 * M * X₁) = 10 * X₁ * M ^ 2 := by ring
      _ ≤ 10 * X₁ * (4 * X) := by gcongr
      _ = 40 * (X * X₁) := by ring
      _ ≤ 40 * (X * B) := by gcongr
      _ ≤ 40 * (F * X * B) := by gcongr
  have hfin := mul_le_mul_of_nonneg_left (poly_le_pow_four hL)
    (by nlinarith : (0 : ℝ) ≤ F * X * B)
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < M)
  rw [show M * (K * L * δ) = (F * X * B) * L ^ 4 by
    rw [show M * (K * L * δ) = L * (M * K * δ) by ring, hMKδ]; ring]
  linarith [t1, t2, t3, hfin]

/-- **The budget of one lift fits.** For admissible data,
`3 A + r δ + (10 m x₁ + k (6 δ - h)) ≤ k (log b · δ - h)`, where `A = archimedeanHeightUnit`,
`δ = denominatorBudget`, `h = directionAmount`, `m = 2 ^ e`, `r = 3 ^ e'` and `k = r + 1 - m`. -/
theorem three_mul_archimedeanHeightUnit_add_le :
    3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget +
        (10 * (2 ^ D.e : ℕ) * D.x₁ +
          (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * (6 * D.denominatorBudget - D.directionAmount)) ≤
      (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * (log D.b * D.denominatorBudget - D.directionAmount) := by
  -- The terms of `directionAmount` cancel; the rest is `budget_arith`, by `m² ≤ 4x`, `x₁ ≤ b`,
  -- `r + 2k ≤ 4k` and `log b ≥ 64`.
  have hk := D.three_pow_add_one_sub_two_pow_pos
  have h2mr := D.two_mul_chainLength_le_rank
  have hF : (1 : ℝ) ≤ (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hK : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) = (3 ^ D.e' : ℕ) + 1 - (2 ^ D.e : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hM1 : (1 : ℝ) ≤ (2 ^ D.e : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have hM2 : ((2 ^ D.e : ℕ) : ℝ) ^ 2 ≤ 4 * x := by exact_mod_cast D.chainLength_sq_mem.2
  have h2M : 2 * ((2 ^ D.e : ℕ) : ℝ) ≤ (3 ^ D.e' : ℕ) := by exact_mod_cast h2mr
  have hMKδ : ((2 ^ D.e : ℕ) : ℝ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.denominatorBudget =
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * x * D.b * log D.b ^ 3 := by
    have : (0 : ℝ) < (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) := by exact_mod_cast hk
    rw [denominatorBudget_def, errorUnit_def, errorScale_def]
    field_simp
  have hδ : 0 ≤ D.denominatorBudget := by
    rw [denominatorBudget_def, errorUnit_def, errorScale_def]
    have := D.sixty_four_le_log_b
    positivity
  have hRK : ((3 ^ D.e' : ℕ) : ℝ) + 2 * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≤
      4 * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by
    rw [hK]
    linarith
  have key := budget_arith hF hM1 hM2 hRK hX (Nat.cast_nonneg _)
    (by exact_mod_cast D.x_le_x₁_and_x₁_le_b.2) D.sixty_four_le_log_b hδ hMKδ
  rw [archimedeanHeightUnit_def]
  linarith [key]

/-- **The budget of one lift.** If `B ≤ d (3 archimedeanHeightUnit + r denominatorBudget)` and
`B' ≤ 10 m x₁ + k (6 denominatorBudget - directionAmount)`, then
`B + d B' ≤ d (errorScale (log b)⁴ / 2 ^ e - k directionAmount)`. -/
theorem add_mul_le_mul_errorScale_div_sub {d : ℕ} {B B' : ℝ}
    (hB : B ≤ d * (3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget))
    (hB' : B' ≤ 10 * (2 ^ D.e : ℕ) * D.x₁ +
      (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * (6 * D.denominatorBudget - D.directionAmount)) :
    B + d * B' ≤ d * (D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) -
      ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← D.three_pow_add_one_sub_two_pow_mul_log_mul_denominatorBudget, ← mul_sub]
  calc B + d * B' ≤ d * (3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget) +
        d * (10 * (2 ^ D.e : ℕ) * D.x₁ +
          (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * (6 * D.denominatorBudget - D.directionAmount)) :=
        add_le_add hB (mul_le_mul_of_nonneg_left hB' hd)
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left D.three_mul_archimedeanHeightUnit_add_le hd

end TauCeti.OneSidedBound.AdmissibleData
