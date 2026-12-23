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
`k = r + 1 - m`. The height of the ratio `Z_j(1) / Z_j(ξ)` of the Gram determinants of one lift
is bounded by `B + d B'`, where `d` is the dimension of the lifted forms, `B` collects the
archimedean and `p`-adic bounds of the compressed comparison operators and `B'` bounds the height
of a ratio of Hecke values. This file names the three scales of these bounds and shows that they
fit into the budget `d (errorScale (log b)⁴ / m - k directionAmount)` of one lift in the height
of a chain:

* `archimedeanHeightUnit = f m b (log b)²`, with `f` the number of cyclotomic place labels;
* `denominatorBudget = errorScale (log b)³ / (m k)`, the budget for the denominators of one row;
* `mainPairHeightBound`, the height bound of the main pairs of Hecke values.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.rowGap_mul_log_mul_denominatorBudget`:
  `k log b denominatorBudget = errorScale (log b)⁴ / m`.
* `TauCeti.OneSidedBound.AdmissibleData.liftBudget_le`: the size inequality
  `3 archimedeanHeightUnit + r denominatorBudget + (10 m x₁ + k mainPairHeightBound) ≤
  k (log b denominatorBudget - directionAmount)`.
* `TauCeti.OneSidedBound.AdmissibleData.add_mul_le_singleLiftBudget`: bounds `B`, `B'` by these
  scales give `B + d B' ≤ d (errorScale (log b)⁴ / m - k directionAmount)`.

## Provenance

Adapted from `New.Data.archimedeanHeightUnit`, `New.Data.liftDeterminant_height_budget_le` and
the budget step of `New.Data.heightLe_liftDeterminant_ratio` in
`src/New/OneLift/LiftVolumeHeight.lean`, `New.Data.denominatorBudget` in
`src/New/Determinant/Twist/FitTwists.lean` and `New.Data.mainPairHeightBound` in
`src/New/OneLift/HeckeValues/TwistedValueHeights.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), which
descends from https://github.com/lsernau/grh-lean. There the size inequality follows from the
class `HasLogBound`; here it is proved from the fields of `AdmissibleData`. The place count `f` is
the number of cyclotomic place labels, as in `AdmissibleData.errorScale`.
-/

@[expose] public section

noncomputable section

open Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- The place count `f` of the error scale, the number of cyclotomic place labels, as a real
number. -/
abbrev placeCount : ℝ := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ)

/-- The archimedean height unit `f m b (log b)²` of the compressed comparison operators. -/
def archimedeanHeightUnit : ℝ := D.placeCount * (2 ^ D.e : ℕ) * D.b * log D.b ^ 2

/-- The definition of the archimedean height unit. -/
theorem archimedeanHeightUnit_def :
    D.archimedeanHeightUnit = D.placeCount * (2 ^ D.e : ℕ) * D.b * log D.b ^ 2 :=
  (rfl)

/-- The denominator budget `errorScale (log b)³ / (m k)` per lift and per row. -/
def denominatorBudget : ℝ :=
  D.errorScale * log D.b ^ 3 / ((2 ^ D.e : ℕ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ))

/-- The definition of the denominator budget. -/
theorem denominatorBudget_def :
    D.denominatorBudget =
      D.errorScale * log D.b ^ 3 / ((2 ^ D.e : ℕ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ)) :=
  (rfl)

/-- The height bound of the main pairs of Hecke values. -/
def mainPairHeightBound : ℝ :=
  2 * D.denominatorBudget +
    2 * (D.placeCount * (2 ^ D.e : ℕ) / (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.b + 3 * (x : ℝ) ^ 34) +
    2 * D.x₁ - D.directionAmount

/-- The definition of the height bound of the main pairs. -/
theorem mainPairHeightBound_def :
    D.mainPairHeightBound = 2 * D.denominatorBudget +
      2 * (D.placeCount * (2 ^ D.e : ℕ) / (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.b + 3 * (x : ℝ) ^ 34) +
      2 * D.x₁ - D.directionAmount :=
  (rfl)

/-- `k = 3 ^ e' + 1 - 2 ^ e` is positive. -/
theorem rowGap_pos : 0 < 3 ^ D.e' + 1 - 2 ^ D.e := by
  have := D.chainLength_le_rank
  omega

/-- `k log b denominatorBudget = errorScale (log b)⁴ / 2 ^ e`. -/
theorem rowGap_mul_log_mul_denominatorBudget :
    ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * (log D.b * D.denominatorBudget) =
      D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) := by
  have hk : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 D.rowGap_pos.ne'
  have hm : ((2 ^ D.e : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ two_ne_zero)
  rw [denominatorBudget_def]
  field_simp

/-- Twice the chain length is at most the target rank: `2 · 2 ^ e ≤ 3 ^ e'`. -/
theorem two_mul_chainLength_le_rank : 2 * 2 ^ D.e ≤ 3 ^ D.e' := by
  have h1 := D.chainLength_le_cutoff
  have h2 := D.rank_mem.1
  have h3 := D.three_pow_eight_le_cutoff
  have h4 : 2 * x ≤ x ^ 5 :=
    calc 2 * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- The second cutoff times the sixth power of the initial cutoff is at most the large cutoff. -/
theorem x₁_mul_pow_six_le_b : (D.x₁ : ℝ) * (x : ℝ) ^ 6 ≤ D.b := by
  have h7 : (D.x₁ : ℝ) ^ 7 ≤ D.b := by
    exact_mod_cast D.pow_x₁_le_b_of_le (by norm_num : 7 ≤ 10 ^ 6)
  have hxx : (x : ℝ) ≤ D.x₁ := by exact_mod_cast D.x_le_x₁_and_x₁_le_b.1
  calc (D.x₁ : ℝ) * (x : ℝ) ^ 6 ≤ D.x₁ * (D.x₁ : ℝ) ^ 6 := by gcongr
    _ = (D.x₁ : ℝ) ^ 7 := by ring
    _ ≤ D.b := h7

/-- `12 L² + 4 L³ + 80 ≤ L⁴` for `L ≥ 64`. -/
private theorem poly_le_pow_four {L : ℝ} (hL : 64 ≤ L) : 12 * L ^ 2 + 4 * L ^ 3 + 80 ≤ L ^ 4 := by
  have h1 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L)
  have h2 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L ^ 2)
  have h3 := mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ L ^ 3)
  rw [show L * L = L ^ 2 by ring] at h1
  rw [show L * L ^ 2 = L ^ 3 by ring] at h2
  rw [show L * L ^ 3 = L ^ 4 by ring] at h3
  linarith

/-- The arithmetic core of `liftBudget_le`, for real numbers `F = f`, `M = m`, `R = r`, `K = k`,
`X = x`, `X₁ = x₁`, `B = b`, `L = log b` and `δ = denominatorBudget`. -/
private theorem budget_arith {F M R K X X₁ B L δ : ℝ} (hF : 1 ≤ F) (hM : 1 ≤ M)
    (hM2 : M ^ 2 ≤ 4 * X) (hKM : K * M ≤ 4 * X ^ 6) (hRK : R + 2 * K ≤ 4 * K) (hX : 1 ≤ X)
    (hX₁ : 0 ≤ X₁) (hX₁B : X₁ ≤ B) (hX40 : X ^ 40 ≤ B) (hX6 : X₁ * X ^ 6 ≤ B) (hL : 64 ≤ L)
    (hδ : 0 ≤ δ) (hMKδ : M * K * δ = F * X * B * L ^ 3) :
    3 * (F * M * B * L ^ 2) + (R + 2 * K) * δ + 10 * M * X₁ + 2 * (F * M * B) +
      6 * K * X ^ 34 + 2 * K * X₁ ≤ K * L * δ := by
  have hB : 0 ≤ B := hX₁.trans hX₁B
  have hXB : X * B ≤ F * X * B := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X) hB]
  have hBXB : B ≤ X * B := by nlinarith
  have t1 : M * (3 * (F * M * B * L ^ 2)) ≤ 12 * (F * X * B) * L ^ 2 := by
    calc M * (3 * (F * M * B * L ^ 2)) = 3 * F * B * L ^ 2 * M ^ 2 := by ring
      _ ≤ 3 * F * B * L ^ 2 * (4 * X) := by gcongr
      _ = 12 * (F * X * B) * L ^ 2 := by ring
  have t2 : M * ((R + 2 * K) * δ) ≤ 4 * (F * X * B) * L ^ 3 := by
    calc M * ((R + 2 * K) * δ) ≤ M * ((4 * K) * δ) := by gcongr
      _ = 4 * (M * K * δ) := by ring
      _ = 4 * (F * X * B) * L ^ 3 := by rw [hMKδ]; ring
  have t3 : M * (10 * M * X₁) + M * (2 * (F * M * B)) ≤ 48 * (F * X * B) := by
    have h1 : M * (10 * M * X₁) ≤ 40 * (X * B) := by
      calc M * (10 * M * X₁) = 10 * X₁ * M ^ 2 := by ring
        _ ≤ 10 * X₁ * (4 * X) := by gcongr
        _ = 40 * (X * X₁) := by ring
        _ ≤ 40 * (X * B) := by gcongr
    have h2 : M * (2 * (F * M * B)) ≤ 8 * (F * X * B) := by
      calc M * (2 * (F * M * B)) = 2 * F * B * M ^ 2 := by ring
        _ ≤ 2 * F * B * (4 * X) := by gcongr
        _ = 8 * (F * X * B) := by ring
    linarith
  have t4 : M * (6 * K * X ^ 34) + M * (2 * K * X₁) ≤ 32 * (F * X * B) := by
    have h1 : M * (6 * K * X ^ 34) ≤ 24 * B := by
      calc M * (6 * K * X ^ 34) = 6 * X ^ 34 * (K * M) := by ring
        _ ≤ 6 * X ^ 34 * (4 * X ^ 6) := by gcongr
        _ = 24 * X ^ 40 := by ring
        _ ≤ 24 * B := by gcongr
    have h2 : M * (2 * K * X₁) ≤ 8 * B := by
      calc M * (2 * K * X₁) = 2 * X₁ * (K * M) := by ring
        _ ≤ 2 * X₁ * (4 * X ^ 6) := by gcongr
        _ = 8 * (X₁ * X ^ 6) := by ring
        _ ≤ 8 * B := by gcongr
    linarith
  have hfin := mul_le_mul_of_nonneg_left (poly_le_pow_four hL)
    (by nlinarith : (0 : ℝ) ≤ F * X * B)
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < M)
  rw [show M * (K * L * δ) = (F * X * B) * L ^ 4 by
    rw [show M * (K * L * δ) = L * (M * K * δ) by ring, hMKδ]; ring]
  linarith [t1, t2, t3, t4, hfin]

/-- **The budget of one lift fits.** For admissible data,
`3 archimedeanHeightUnit + r denominatorBudget + (10 m x₁ + k mainPairHeightBound)` is at most
`k (log b denominatorBudget - directionAmount)`, with `m = 2 ^ e`, `r = 3 ^ e'`, `k = r + 1 - m`.
The terms of `directionAmount` cancel; after multiplying by `m`, each remaining term is at most a
constant times `f x b (log b) ^ j`, `j ≤ 3`, because `m² ≤ 4x`, `k ≤ 4x⁵`, `x₁ x⁶ ≤ b`, `x⁴⁰ ≤ b`
and `r + 2k ≤ 4k`; and `12 L² + 4 L³ + 80 ≤ L⁴` for `L = log b ≥ 64`. -/
theorem liftBudget_le :
    3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget +
        (10 * (2 ^ D.e : ℕ) * D.x₁ + (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.mainPairHeightBound) ≤
      (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * (log D.b * D.denominatorBudget - D.directionAmount) := by
  have hk := D.rowGap_pos
  have h2mr := D.two_mul_chainLength_le_rank
  have hF : (1 : ℝ) ≤ D.placeCount := by
    rw [placeCount]
    exact_mod_cast Fintype.card_pos
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast D.x_pos
  have hK : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) = (3 ^ D.e' : ℕ) + 1 - (2 ^ D.e : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have : (0 : ℝ) < (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) := by exact_mod_cast hk
  have hM1 : (1 : ℝ) ≤ (2 ^ D.e : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have hM2 : ((2 ^ D.e : ℕ) : ℝ) ^ 2 ≤ 4 * x := by exact_mod_cast D.chainLength_sq_mem.2
  have hMX : ((2 ^ D.e : ℕ) : ℝ) ≤ x := by exact_mod_cast D.chainLength_le_cutoff
  have hR : ((3 ^ D.e' : ℕ) : ℝ) ≤ 3 * (x : ℝ) ^ 5 := by exact_mod_cast D.rank_mem.2
  have h2M : 2 * ((2 ^ D.e : ℕ) : ℝ) ≤ (3 ^ D.e' : ℕ) := by exact_mod_cast h2mr
  have hX5 : (1 : ℝ) ≤ (x : ℝ) ^ 5 := one_le_pow₀ hX
  have hKM : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * (2 ^ D.e : ℕ) ≤ 4 * (x : ℝ) ^ 6 :=
    calc ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * (2 ^ D.e : ℕ) ≤ 4 * (x : ℝ) ^ 5 * x := by
          gcongr
          rw [hK]
          linarith
      _ = 4 * (x : ℝ) ^ 6 := by ring
  have hMKδ : ((2 ^ D.e : ℕ) : ℝ) * (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.denominatorBudget =
      D.placeCount * x * D.b * log D.b ^ 3 := by
    rw [denominatorBudget_def, errorScale_def]
    field_simp
  have hδ : 0 ≤ D.denominatorBudget := by
    rw [denominatorBudget_def, errorScale_def]
    have := D.sixty_four_le_log_b
    positivity
  have hRK : ((3 ^ D.e' : ℕ) : ℝ) + 2 * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) ≤
      4 * ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) := by
    rw [hK]
    linarith
  have key := budget_arith hF hM1 hM2 hKM hRK hX (Nat.cast_nonneg _)
    (by exact_mod_cast D.x_le_x₁_and_x₁_le_b.2)
    (by exact_mod_cast D.pow_x_le_b (by norm_num : 40 ≤ 10 ^ 6)) D.x₁_mul_pow_six_le_b
    D.sixty_four_le_log_b hδ hMKδ
  have hFMK : ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) *
      (D.placeCount * (2 ^ D.e : ℕ) / (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.b) =
        D.placeCount * (2 ^ D.e : ℕ) * D.b := by
    field_simp
  rw [archimedeanHeightUnit_def, mainPairHeightBound_def]
  linarith [key, hFMK]

/-- **The budget of one lift.** If `B ≤ d (3 archimedeanHeightUnit + r denominatorBudget)` and
`B' ≤ 10 m x₁ + k mainPairHeightBound`, then
`B + d B' ≤ d (errorScale (log b)⁴ / 2 ^ e - k directionAmount)`. -/
theorem add_mul_le_singleLiftBudget {d : ℕ} {B B' : ℝ}
    (hB : B ≤ d * (3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget))
    (hB' : B' ≤ 10 * (2 ^ D.e : ℕ) * D.x₁ + (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.mainPairHeightBound) :
    B + d * B' ≤ d * (D.errorScale * log D.b ^ 4 / ((2 ^ D.e : ℕ) : ℝ) -
      ((3 ^ D.e' + 1 - 2 ^ D.e : ℕ) : ℝ) * D.directionAmount) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← D.rowGap_mul_log_mul_denominatorBudget, ← mul_sub]
  calc B + d * B' ≤ d * (3 * D.archimedeanHeightUnit + (3 ^ D.e' : ℕ) * D.denominatorBudget) +
        d * (10 * (2 ^ D.e : ℕ) * D.x₁ +
          (3 ^ D.e' + 1 - 2 ^ D.e : ℕ) * D.mainPairHeightBound) :=
        add_le_add hB (mul_le_mul_of_nonneg_left hB' hd)
    _ ≤ _ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left D.liftBudget_le hd

end TauCeti.OneSidedBound.AdmissibleData
