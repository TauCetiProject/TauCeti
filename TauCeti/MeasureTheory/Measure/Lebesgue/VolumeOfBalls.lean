/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The real volume of the unit ball

Mathlib computes the volume of a ball in a finite-dimensional real inner product space as an
extended nonnegative real (`InnerProductSpace.volume_ball`). This file records the real volume of
the unit ball in the form `π ^ (d / 2) / Γ(d / 2 + 1)`, where `d` is the dimension, which is the
form used in normalizing constants. It also shows that every finite-dimensional real inner
product space has a closed ball of volume one about the origin, that a ball of radius `r > 0` in
a space of dimension `2 * g` has real volume `(π r²)^g / g!`, that a closed ball of
radius `r` in a one-dimensional space has volume `2 * r`, as does a ball of radius `r ≥ 0` (in
particular, balls and closed balls of radius `r` in `EuclideanSpace ℝ (Fin 1)` have volume `2 * r`),
that a ball of radius `r` in a two-dimensional space has real volume `π * r ^ 2`, that a ball of
radius `r` in `EuclideanSpace ℝ (Fin 3)` has real volume `r ^ 3 * (π * 4 / 3)`, that a ball of
radius `r` in `ℝ × ℝ`, a square of side `2 * r` for the sup norm, has real volume `(2 * r) ^ 2`,
that a disc of radius `r` in `ℂ` has real volume `π * r ^ 2`, so that a constant `c` on it has `L²`
norm `‖c‖ₑ r √π` and `Lᵖ` norm `‖c‖ π^(1/p) r^(2/p)`, and a part `r₁ ≤ |w - a| ≤ r₂` of an annulus
with `r₂ ≤ R` has real volume at most `π * R ^ 2`, that a closed unit disc in `ℂ` has volume `π`,
and that a closed ball of radius `r ≥ 0` in `ℂ ^ d`, a polydisc for the sup norm, has volume
`(π * r ^ 2) ^ d`.
-/

public section

namespace TauCeti

open MeasureTheory Metric Module Real Set

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The real volume of the unit ball of a real inner product space of dimension `d` is
`π ^ (d / 2) / Γ(d / 2 + 1)`. -/
theorem volume_real_unitBall :
    volume.real (ball (0 : V) 1) =
      π ^ ((finrank ℝ V : ℝ) / 2) / Gamma (finrank ℝ V / 2 + 1) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- In the zero space the unit ball is the whole space.
    simp [measureReal_def, volume_eq_one_of_subsingleton (nonempty_ball.2 one_pos :
      (ball (0 : V) 1).Nonempty), finrank_zero_of_subsingleton]
  rw [measureReal_def, InnerProductSpace.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity), Real.pow_sqrt_eq_rpow pi_pos.le]

/-- The Euclidean unit ball has positive real volume in every dimension. -/
theorem volume_real_unitBall_pos (n : ℕ) :
    0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- There is a closed ball about the origin of volume one. -/
theorem exists_volume_closedBall_eq_one : ∃ ρ : ℝ, 0 < ρ ∧ volume (closedBall (0 : V) ρ) = 1 := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · -- In the zero space every closed ball is the whole space, the unit parallelepiped.
    refine ⟨1, one_pos, ?_⟩
    exact volume_eq_one_of_subsingleton (nonempty_closedBall.2 zero_le_one)
  -- Otherwise rescale the unit ball by `vol (ball 0 1) ^ (-1 / n)`.
  set n := finrank ℝ V
  set v := volume.real (ball (0 : V) 1)
  have hv : 0 < v :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hn : n ≠ 0 := finrank_pos.ne'
  refine ⟨v⁻¹ ^ (n⁻¹ : ℝ), by positivity, ?_⟩
  have hpow : (v⁻¹ ^ (n⁻¹ : ℝ)) ^ n = v⁻¹ := rpow_inv_natCast_pow (inv_nonneg.2 hv.le) hn
  have hinv : ENNReal.ofReal v⁻¹ = (volume (ball (0 : V) 1))⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hv, ofReal_measureReal measure_ball_lt_top.ne]
  rw [Measure.addHaar_closedBall volume 0 (by positivity), hpow, hinv,
    ENNReal.inv_mul_cancel (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]

/-- In a real inner product space of dimension `2 * g`, such as `ℂ^g`, a ball of radius `r > 0`
has real volume `(π r²)^g / g!`. Unlike `InnerProductSpace.volume_ball_of_dim_even`, this includes
the zero space, where the ball is everything and has volume one. -/
theorem volume_real_ball_of_finrank_eq_two_mul {g : ℕ} (h : finrank ℝ V = 2 * g) (x : V)
    {r : ℝ} (hr : 0 < r) : volume.real (ball x r) = (π * r ^ 2) ^ g / (g.factorial : ℝ) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain rfl : g = 0 := by rw [finrank_zero_of_subsingleton] at h; omega
    simp [measureReal_def, volume_eq_one_of_subsingleton (nonempty_ball.2 hr : (ball x r).Nonempty)]
  have hvol := InnerProductSpace.volume_ball_of_dim_even h x r
  rw [h] at hvol
  have hc : 0 ≤ π ^ g / (g.factorial : ℝ) := by positivity
  simp only [measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal hc]
  ring

/-- In a one-dimensional real inner product space, a closed ball of radius `r ≥ 0` has volume
`2 * r`. -/
theorem volume_real_closedBall_of_finrank_eq_one (h : finrank ℝ V = 1) (x : V) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (closedBall x r) = 2 * r := by
  rw [measureReal_def, InnerProductSpace.volume_closedBall_of_dim_odd (k := 0) h, h]
  simp [ENNReal.toReal_ofReal hr, mul_comm]

/-- In a one-dimensional real inner product space, a ball of radius `r ≥ 0` has real volume
`2 * r`. -/
theorem volume_real_ball_of_finrank_eq_one (h : finrank ℝ V = 1) (x : V) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (ball x r) = 2 * r := by
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_odd (k := 0) h, h]
  simp [ENNReal.toReal_ofReal hr, mul_comm]

/-- In a two-dimensional real inner product space, a ball of radius `r ≥ 0` has real volume
`π * r ^ 2`. -/
theorem volume_real_ball_of_finrank_eq_two (h : finrank ℝ V = 2) (x : V) {r : ℝ}
    (hr : 0 ≤ r) : volume.real (ball x r) = π * r ^ 2 := by
  have : Nontrivial V := nontrivial_of_finrank_eq_succ h
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) h, h]
  simp [ENNReal.toReal_ofReal hr, pi_nonneg, mul_comm]

end TauCeti

namespace EuclideanSpace

open MeasureTheory Metric

/-- The ball of radius `r` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)` has length `2r` (and is empty for
`r ≤ 0`). -/
@[simp]
theorem volume_ball_fin_one (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (2 * r) := by
  rw [InnerProductSpace.volume_ball_of_dim_odd (k := 0) (by simp) x, ENNReal.ofReal_mul zero_le_two]
  simp [mul_comm]

/-- The closed ball of radius `r` in `ℝ¹ = EuclideanSpace ℝ (Fin 1)` has length `2r`. -/
@[simp]
theorem volume_closedBall_fin_one (x : EuclideanSpace ℝ (Fin 1)) (r : ℝ) :
    volume (closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball, volume_ball_fin_one]

/-- A ball of radius `r ≥ 0` in `ℝ³ = EuclideanSpace ℝ (Fin 3)` has real volume `r³ · 4π / 3`. -/
theorem volume_real_ball_fin_three (x : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball x r) = r ^ 3 * (Real.pi * 4 / 3) := by
  rw [measureReal_def, volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

end EuclideanSpace

namespace Real

open MeasureTheory Metric

/-- A ball of radius `r ≥ 0` in `ℝ × ℝ`, a square of side `2 * r` for the sup norm, has real volume
`(2 * r) ^ 2`. -/
theorem volume_real_ball_prod (z : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball z r) = (2 * r) ^ 2 := by
  rw [← ball_prod_same, Measure.volume_eq_prod, measureReal_prod_prod]
  simp [hr, sq]

end Real

namespace Complex

open MeasureTheory Metric Real

/-- A disc of radius `r ≥ 0` in `ℂ` has real volume `π * r ^ 2`. -/
theorem volume_real_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball a r) = π * r ^ 2 := by
  simp [Measure.real, Complex.volume_ball, ENNReal.toReal_ofReal hr, mul_comm]

/-- A closed disc of radius `r ≥ 0` in `ℂ` has real volume `π * r ^ 2`. -/
theorem volume_real_closedBall (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (closedBall a r) = π * r ^ 2 := by
  simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_ofReal hr, mul_comm]

/-- A part `r₁ ≤ |w - a| ≤ r₂` of an annulus in `ℂ` with `r₂ ≤ R` has real volume at most
`π * R ^ 2`. -/
theorem volume_real_setOf_le_norm_sub_le_le (a : ℂ) {r₁ r₂ R : ℝ} (hR : r₂ ≤ R) :
    volume.real {w : ℂ | r₁ ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ r₂} ≤ π * R ^ 2 := by
  rcases lt_or_ge R 0 with hR0 | hR0
  · -- For `R < 0` the set is empty.
    have hempty : {w : ℂ | r₁ ≤ ‖w - a‖ ∧ ‖w - a‖ ≤ r₂} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun w hw ↦ by linarith [hw.2, norm_nonneg (w - a)]
    rw [hempty, measureReal_empty]
    positivity
  refine (measureReal_mono (fun w hw ↦ ?_) (measure_closedBall_lt_top (x := a)).ne).trans
    (volume_real_closedBall a hR0).le
  rw [mem_closedBall, dist_eq_norm]
  exact hw.2.trans hR

/-- A closed unit disc in `ℂ` has volume `π`. -/
theorem volume_closedBall_one (z : ℂ) : volume (closedBall z 1) = ENNReal.ofReal π := by
  rw [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi]

/-- A closed ball of radius `r ≥ 0` in `ℂ ^ ι` for the sup norm, a polydisc, has volume
`(π * r ^ 2) ^ #ι`. -/
@[simp]
theorem volume_pi_closedBall {ι : Type*} [Fintype ι] (z : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall z r) = ENNReal.ofReal ((π * r ^ 2) ^ Fintype.card ι) := by
  have h (w : ℂ) : volume (closedBall w r) = ENNReal.ofReal (π * r ^ 2) := by
    rw [← volume_real_closedBall w hr, ofReal_measureReal measure_closedBall_lt_top.ne]
  simp only [closedBall_pi z hr, volume_pi_pi, h, Finset.prod_const, Finset.card_univ]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- The `L²` norm of a constant `c` on the closed disc of radius `R` in `ℂ` is `‖c‖ₑ R √π`, the
square root of the disc area `π R²` times `‖c‖ₑ`. For `R < 0` the disc is empty and both sides
vanish. -/
theorem eLpNorm_two_indicator_closedBall_const {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] (a : ℂ) (c : E) (R : ℝ) :
    eLpNorm ((closedBall a R).indicator fun _ ↦ c) 2 volume = ‖c‖ₑ * ENNReal.ofReal (R * √π) := by
  rw [eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet two_ne_zero
    ENNReal.ofNat_ne_top, Complex.volume_closedBall]
  congr 1
  -- The area `R² π` is the square of `R √π`.
  have harea : ENNReal.ofReal R ^ 2 * NNReal.pi = ENNReal.ofReal (R * √π) ^ 2 := by
    rw [ENNReal.ofReal_mul' (Real.sqrt_nonneg π), mul_pow,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg π), Real.sq_sqrt Real.pi_pos.le,
      ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  rw [harea, ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- For `0 < p < ∞`, the `Lᵖ` norm of a constant `c` on the closed disc of radius `R ≥ 0` in `ℂ` is
`‖c‖ π^(1/p) R^(2/p)`. -/
theorem norm_indicatorConstLp_closedBall {E : Type*} [NormedAddCommGroup E] {p : ENNReal}
    (hp : p ≠ 0) (hp_top : p ≠ ⊤) (a : ℂ) (c : E) {R : ℝ} (hR : 0 ≤ R) :
    ‖indicatorConstLp (μ := volume) p (measurableSet_closedBall (x := a) (ε := R))
      measure_closedBall_lt_top.ne c‖ = ‖c‖ * (π ^ (1 / p.toReal) * R ^ (2 / p.toReal)) := by
  rw [norm_indicatorConstLp hp hp_top, volume_real_closedBall a hR,
    Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast_mul hR, Nat.cast_ofNat,
    mul_one_div]

end Complex
