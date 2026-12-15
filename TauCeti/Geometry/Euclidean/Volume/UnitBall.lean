/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The volume `ω_k` of the unit ball of `ℝ ^ k`

This file defines `ω_k = TauCeti.unitBallVolume k`, the volume of the unit ball of
`EuclideanSpace ℝ (Fin k)`, and expresses the volume of every ball of radius `r` in a
`k`-dimensional real inner product space as `ω_k r ^ k`
(`TauCeti.volume_ball_eq_unitBallVolume_mul`, `TauCeti.volume_closedBall_eq_unitBallVolume_mul`).
The vectors `v : ι → EuclideanSpace ℝ κ` with `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2` form a ball of
radius `R` in dimension `card ι * card κ` (`TauCeti.volume_sum_norm_sq_le`).
It records `ω_0 = 1`, `ω_1 = 2`, `ω_2 = π` and `ω_3 = 4π/3` (`TauCeti.unitBallVolume_zero`,
`TauCeti.unitBallVolume_one`, `TauCeti.unitBallVolume_two`, `TauCeti.unitBallVolume_three`),
the even-dimensional values `ω_{2k} = π ^ k / k!` (`TauCeti.unitBallVolume_two_mul`), among them
`ω_4`, `ω_8` and `ω_24`, the bound `ω_k < 2 ^ k` for `k ≥ 2` (`TauCeti.unitBallVolume_lt_two_pow`:
the ball misses the corners of the cube `(-1, 1) ^ k`), the real value `ω_k = √π ^ k / Γ(k / 2 + 1)`
(`TauCeti.unitBallVolume_toReal`),
the rearrangement of `mⁿ πⁿ ≤ 4ⁿ Γ(n/2 + 1)² d` into Minkowski's bound
`m ≤ (4/π) Γ(n/2 + 1)^{2/n} d^{1/n}` (`TauCeti.le_mul_rpow_of_pow_mul_pi_pow_le`),
and that a disc of radius `r ≥ 0` in the plane has area `r ^ 2 π`
(`EuclideanSpace.volume_ball_fin_two_eq_ofReal`).
The duplication formula for `Real.Gamma` evaluates the factorial-weighted real volume
(`TauCeti.factorial_mul_unitBallVolume_toReal_eq`).
The constant `ω_k` normalizes the `k`-dimensional densities of a measure.
-/

public section

noncomputable section

open Metric MeasureTheory Module
open scoped ENNReal

namespace TauCeti

/-- `ω_k`, the volume of the unit ball of `ℝ ^ k` (that is, of `EuclideanSpace ℝ (Fin k)`). The
volume of a ball of radius `r > 0` in a `k`-dimensional real inner product space is `ω_k r ^ k`
(`TauCeti.volume_ball_eq_unitBallVolume_mul`). -/
def unitBallVolume (k : ℕ) : ℝ≥0∞ :=
  volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)

theorem unitBallVolume_def (k : ℕ) :
    unitBallVolume k = volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) :=
  (rfl)

theorem unitBallVolume_pos (k : ℕ) : 0 < unitBallVolume k :=
  measure_ball_pos _ _ one_pos

theorem unitBallVolume_ne_zero (k : ℕ) : unitBallVolume k ≠ 0 :=
  (unitBallVolume_pos k).ne'

theorem unitBallVolume_ne_top (k : ℕ) : unitBallVolume k ≠ ∞ :=
  measure_ball_lt_top.ne

/-- `ω_0 = 1`: the unit ball of the zero-dimensional space `ℝ ^ 0` is the whole space, a point of
volume `1`. -/
@[simp]
theorem unitBallVolume_zero : unitBallVolume 0 = 1 := by
  let b := EuclideanSpace.basisFun (Fin 0) ℝ
  have hb : (parallelepiped b).Nonempty :=
    ⟨_, (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  rw [unitBallVolume_def, (nonempty_ball.2 one_pos).eq_univ, ← hb.eq_univ,
    b.volume_parallelepiped]

/-- The volume `ω_k ρ ^ k` of a ball of radius `ρ > 0` in `ℝ ^ k` is nonzero. -/
theorem unitBallVolume_mul_ofReal_pow_ne_zero (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    unitBallVolume k * ENNReal.ofReal ρ ^ k ≠ 0 :=
  mul_ne_zero (unitBallVolume_ne_zero k) (pow_ne_zero _ (ENNReal.ofReal_pos.2 hρ).ne')

/-- The volume `ω_k ρ ^ k` of a ball of radius `ρ` in `ℝ ^ k` is finite. -/
theorem unitBallVolume_mul_ofReal_pow_ne_top (k : ℕ) (ρ : ℝ) :
    unitBallVolume k * ENNReal.ofReal ρ ^ k ≠ ∞ :=
  ENNReal.mul_ne_top (unitBallVolume_ne_top k) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit ball of a real inner product space of dimension `k` has volume `ω_k`. -/
theorem volume_ball_zero_one_eq_unitBallVolume :
    volume (ball (0 : E) 1) = unitBallVolume (finrank ℝ E) :=
  volume_ball_eq_of_finrank_eq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm 0 0 1

/-- A closed ball of radius `r ≥ 0` in a real inner product space of dimension `k` has volume
`ω_k r ^ k`. -/
theorem volume_closedBall_eq_unitBallVolume_mul (x : E) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = unitBallVolume (finrank ℝ E) * ENNReal.ofReal r ^ finrank ℝ E := by
  rw [Measure.addHaar_closedBall _ x hr, volume_ball_zero_one_eq_unitBallVolume,
    ENNReal.ofReal_pow hr, mul_comm]

/-- An open ball of radius `r > 0` in a real inner product space of dimension `k` has volume
`ω_k r ^ k`. -/
theorem volume_ball_eq_unitBallVolume_mul (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = unitBallVolume (finrank ℝ E) * ENNReal.ofReal r ^ finrank ℝ E := by
  rw [Measure.addHaar_ball_of_pos _ x hr, volume_ball_zero_one_eq_unitBallVolume,
    ENNReal.ofReal_pow hr.le, mul_comm]

end InnerProductSpace

/-- The families `v : ι → EuclideanSpace ℝ κ` with `∑ i, ‖v i‖ ^ 2 ≤ R ^ 2` have the volume of a
closed ball of radius `R ≥ 0` in dimension `card ι * card κ`: regrouping the coordinates
identifies them with that ball in `EuclideanSpace ℝ (ι × κ)`. -/
theorem volume_sum_norm_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] {R : ℝ} (hR : 0 ≤ R) :
    volume {v : ι → EuclideanSpace ℝ κ | ∑ i, ‖v i‖ ^ 2 ≤ R ^ 2} =
      unitBallVolume (Fintype.card ι * Fintype.card κ) *
        ENNReal.ofReal R ^ (Fintype.card ι * Fintype.card κ) := by
  let e : (ι → EuclideanSpace ℝ κ) ≃ᵐ EuclideanSpace ℝ (ι × κ) :=
    (MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.toLp 2 (κ → ℝ)).symm.trans <|
      (MeasurableEquiv.curry ι κ ℝ).symm.trans <| MeasurableEquiv.toLp 2 (ι × κ → ℝ)
  have he : MeasurePreserving e volume volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).symm.comp
      ((measurePreserving_curry fun _ _ ↦ (volume : Measure ℝ)).symm _)).comp
      (measurePreserving_pi _ _ fun _ ↦
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)
  -- Mathlib states no evaluation lemma for `MeasurableEquiv.piCongrRight`; by definition its
  -- inverse acts coordinatewise.
  have happly (v : ι → EuclideanSpace ℝ κ) (p : ι × κ) : (e v).ofLp p = (v p.1).ofLp p.2 := rfl
  have hnorm (v : ι → EuclideanSpace ℝ κ) : ‖e v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, happly, Fintype.sum_prod_type]
  have hset : {v : ι → EuclideanSpace ℝ κ | ∑ i, ‖v i‖ ^ 2 ≤ R ^ 2} = e ⁻¹' closedBall 0 R := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_preimage, mem_closedBall_zero_iff, ← hnorm,
      sq_le_sq₀ (norm_nonneg _) hR]
  rw [hset, he.measure_preimage_equiv, volume_closedBall_eq_unitBallVolume_mul _ hR,
    finrank_euclideanSpace, Fintype.card_prod]

/-- `ω_1 = 2`: the unit ball of `ℝ` is an interval of length `2`. -/
@[simp]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h := volume_ball_eq_unitBallVolume_mul (0 : ℝ) one_pos
  simp only [Real.volume_ball, Module.finrank_self, ENNReal.ofReal_one, one_pow, mul_one] at h
  rw [← h, ENNReal.ofReal_ofNat]

open Set in
/-- In dimension `k ≥ 2` the unit ball of `ℝ ^ k` has volume `ω_k < 2 ^ k`. -/
theorem unitBallVolume_lt_two_pow {k : ℕ} (hk : 2 ≤ k) : unitBallVolume k < 2 ^ k := by
  -- The ball lies in the open cube `C = (-1, 1) ^ k`, of volume `2 ^ k`, and misses the nonempty
  -- open part `U` of the cube outside the closed unit ball, which contains the point with every
  -- coordinate `3 / 4`.
  set C : Set (EuclideanSpace ℝ (Fin k)) := WithLp.ofLp ⁻¹' ball (0 : Fin k → ℝ) 1
  set U : Set (EuclideanSpace ℝ (Fin k)) := C \ closedBall 0 1
  have hC : volume C = 2 ^ k := by
    rw [(PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
      measurableSet_ball.nullMeasurableSet, Real.volume_pi_ball _ one_pos]
    simp
  have hBC : ball (0 : EuclideanSpace ℝ (Fin k)) 1 ⊆ C := fun x hx => by
    rw [mem_ball_zero_iff] at hx
    simp only [C, mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun i => (PiLp.norm_apply_le x i).trans_lt hx
  have hU : IsOpen U :=
    (isOpen_ball.preimage (PiLp.continuous_ofLp 2 _)).sdiff isClosed_closedBall
  have hUne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 fun _ => 3 / 4, ?_, ?_⟩
    · simp only [C, mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
      intro i
      norm_num
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, not_le, Real.lt_sqrt zero_le_one]
      simp only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
      linarith
  have hdisj : Disjoint (ball (0 : EuclideanSpace ℝ (Fin k)) 1) U :=
    disjoint_left.2 fun x hx hxU => hxU.2 (ball_subset_closedBall hx)
  calc unitBallVolume k
      < volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) + volume U :=
        ENNReal.lt_add_right (unitBallVolume_ne_top k) (hU.measure_pos volume hUne).ne'
    _ = volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1 ∪ U) :=
        (measure_union hdisj hU.measurableSet).symm
    _ ≤ volume C := measure_mono (union_subset hBC sdiff_subset)
    _ = 2 ^ k := hC

/-- `ω_2 = π`: the unit disc has area `π`. -/
@[simp]
theorem unitBallVolume_two : unitBallVolume 2 = ENNReal.ofReal Real.pi := by
  rw [unitBallVolume_def, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow,
    one_mul]

/-- `ω_3 = 4π/3`: the unit ball of `ℝ ^ 3` has volume `4π/3`. -/
@[simp]
theorem unitBallVolume_three : unitBallVolume 3 = ENNReal.ofReal (Real.pi * 4 / 3) := by
  rw [unitBallVolume_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
    one_mul]

/-- In even dimension, `ω_{2k} = π ^ k / k!`. -/
theorem unitBallVolume_two_mul (k : ℕ) :
    unitBallVolume (2 * k) = ENNReal.ofReal (Real.pi ^ k / k.factorial) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  rw [unitBallVolume_def, InnerProductSpace.volume_ball_of_dim_even (finrank_euclideanSpace_fin),
    ENNReal.ofReal_one, one_pow, one_mul]

/-- `ω_4 = π² / 2`. -/
@[simp]
theorem unitBallVolume_four : unitBallVolume 4 = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [show 4 = 2 * 2 from rfl, unitBallVolume_two_mul]
  norm_num [Nat.factorial]

/-- `ω_8 = π⁴ / 24`, the volume entering the density of `E₈`. -/
@[simp]
theorem unitBallVolume_eight : unitBallVolume 8 = ENNReal.ofReal (Real.pi ^ 4 / 24) := by
  rw [show 8 = 2 * 4 from rfl, unitBallVolume_two_mul]
  norm_num [Nat.factorial]

/-- `ω_24 = π¹² / 12!`, the volume entering the density of the Leech lattice. -/
@[simp]
theorem unitBallVolume_twentyFour :
    unitBallVolume 24 = ENNReal.ofReal (Real.pi ^ 12 / (12).factorial) := by
  rw [show 24 = 2 * 12 from rfl, unitBallVolume_two_mul]

/-- The real value of `ω_k` is `√π ^ k / Γ(k / 2 + 1)`. -/
theorem unitBallVolume_toReal (k : ℕ) :
    (unitBallVolume k).toReal = Real.sqrt Real.pi ^ k / Real.Gamma (k / 2 + 1) := by
  simpa only [unitBallVolume_def, MeasureTheory.measureReal_def, finrank_euclideanSpace,
    Fintype.card_fin, Real.pow_sqrt_eq_rpow Real.pi_pos.le] using
    (volume_real_unitBall (V := EuclideanSpace ℝ (Fin k)))

/-- **Minkowski's rearrangement.** For `n ≠ 0` and `0 ≤ d`, the bound
`mⁿ πⁿ ≤ 4ⁿ Γ(n/2 + 1)² d` gives `m ≤ (4/π) Γ(n/2 + 1)^{2/n} d^{1/n}`. Squared, the bound
`ω_n (√m / 2)ⁿ ≤ √d` of a ball of radius `√m / 2` has the first form; Minkowski's bound on the
minimum `m` of a positive definite form or lattice of determinant `d` is the second. -/
theorem le_mul_rpow_of_pow_mul_pi_pow_le {m d : ℝ} {n : ℕ} (hn : n ≠ 0) (hd : 0 ≤ d)
    (h : m ^ n * Real.pi ^ n ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * d) :
    m ≤ 4 / Real.pi * Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n) * d ^ ((1 : ℝ) / n) := by
  have hΓ : 0 ≤ Real.Gamma (n / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  -- The `n`-th powers of the two real powers.
  have hΓn : (Real.Gamma (n / 2 + 1) ^ ((2 : ℝ) / n)) ^ n = Real.Gamma (n / 2 + 1) ^ 2 := by
    rw [← Real.rpow_mul_natCast hΓ, div_mul_cancel₀ _ hn', Real.rpow_two]
  have hdn : (d ^ ((1 : ℝ) / n)) ^ n = d := by
    rw [← Real.rpow_mul_natCast hd, div_mul_cancel₀ _ hn', Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hn (by positivity) ?_
  rw [mul_pow, mul_pow, div_pow, hΓn, hdn, div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact h

/-- The factorial-weighted real unit ball volume `n! ω_n` is positive in every dimension. -/
theorem factorial_mul_unitBallVolume_toReal_pos (n : ℕ) :
    0 < (n.factorial : ℝ) * (unitBallVolume n).toReal :=
  mul_pos (by positivity)
    (ENNReal.toReal_pos (unitBallVolume_ne_zero n) (unitBallVolume_ne_top n))

/-- The factorial-weighted unit ball volume `n! ω_n` equals
`(2 √π)^n Γ((n + 1) / 2) / √π` for every natural number `n`.
See Schneider–Weil, p. 171. -/
theorem factorial_mul_unitBallVolume_toReal_eq (n : ℕ) :
    (n.factorial : ℝ) * (unitBallVolume n).toReal =
      (2 * Real.sqrt Real.pi) ^ n * Real.Gamma ((n + 1) / 2) / Real.sqrt Real.pi := by
  have hdouble : 2 * (((n : ℝ) + 1) / 2) = n + 1 := by ring
  have hhalf : ((n : ℝ) + 1) / 2 + 1 / 2 = n / 2 + 1 := by ring
  have hexp : 1 - ((n : ℝ) + 1) = -(n : ℝ) := by ring
  have hdup := Real.Gamma_mul_Gamma_add_half (((n : ℝ) + 1) / 2)
  -- Normalize the two Gamma arguments and the exponent in the duplication formula.
  rw [hdouble, hhalf, hexp] at hdup
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_neg (by norm_num), Real.rpow_natCast] at hdup
  have htwo : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hgamma : Real.Gamma ((n : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [unitBallVolume_toReal, mul_pow]
  field_simp [htwo, hgamma, hsqrt] at hdup ⊢; linear_combination -hdup

end TauCeti

/-- A disc of radius `r ≥ 0` in the Euclidean plane has area `r ^ 2 π`. -/
theorem EuclideanSpace.volume_ball_fin_two_eq_ofReal (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 ≤ r) : volume (ball x r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr]
