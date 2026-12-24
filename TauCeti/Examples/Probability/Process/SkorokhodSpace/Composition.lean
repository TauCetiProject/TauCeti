/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.Process.SkorokhodSpace.FiniteDimensional
public import TauCeti.Probability.Process.SkorokhodSpace.Composition
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Limits
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation

/-!
# Checks: composition of càdlàg paths with clocks

These examples check the statements of `TauCeti.Probability.Process.SkorokhodSpace.Composition` on
explicit clocks, mostly with the outer path `1_{[1, ∞)}`:

* composition with the clock `t ↦ 2 t` is continuous at every real path;
* the limit clock must be strictly increasing: the clocks `min t (1 - 1 / (n + 1))` converge to
  `min t 1`, but the compositions with `1_{[1, ∞)}` do not converge to that of the limit;
* the outer path must be continuous at the initial value of the limit clock: the clocks
  `1 - 1 / (n + 1) + t` converge to `1 + t`, but the compositions with `1_{[1, ∞)}` do not converge
  to that of the limit;
* for a clock which is not monotone, the composed function can be càdlàg, as for `|t - 1|` and the
  identity, or fail to be so, as for `1 + (1 - t) sin (1 / (1 - t))` and `1_{[1, ∞)}`.
-/

public noncomputable section

open Filter Set TauCeti.Cadlag TauCeti.Examples.SkorokhodFiniteDimensional
open scoped NNReal Topology

namespace TauCeti.Examples.SkorokhodComposition

private theorem tendsto_one_sub : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))

private theorem one_sub_lt_one (n : ℕ) : 1 - 1 / ((n : ℝ≥0) + 1) < 1 :=
  tsub_lt_self one_pos (by positivity)

/-! ### Doubling the speed -/

/-- The clock `t ↦ 2 t`. -/
def doubleClock : Cadlag ℝ≥0 := ofContinuous ⟨(2 * ·), by fun_prop⟩

/-- The values of the clock `t ↦ 2 t`. -/
@[simp] theorem doubleClock_apply (t : ℝ≥0) : doubleClock t = 2 * t := by simp [doubleClock]

/-- The clock `t ↦ 2 t` is strictly increasing. -/
theorem strictMono_doubleClock : StrictMono doubleClock := fun s t h ↦ by
  simpa using h

example (x : Cadlag ℝ) (t : ℝ≥0) : x.comp doubleClock t = x (2 * t) := by
  simp [coe_comp_of_monotone _ strictMono_doubleClock.monotone]

-- Composition with this clock is continuous at every path.
example : Continuous fun x : Cadlag ℝ ↦ x.comp doubleClock := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  refine (tendsto_id (x := 𝓝 x)).cadlagComp_of_strictMono tendsto_const_nhds
    (.of_forall fun _ ↦ strictMono_doubleClock.monotone) ?_ strictMono_doubleClock ?_
  · exact (continuous_const_mul 2).congr fun t ↦ (doubleClock_apply t).symm
  · simp

/-! ### A limit clock which is not strictly increasing -/

/-- The clock `t ↦ min t a`, stopped at `a`. -/
def minClock (a : ℝ≥0) : Cadlag ℝ≥0 := ofContinuous ⟨(min · a), by fun_prop⟩

/-- The values of the clock `t ↦ min t a`. -/
@[simp] theorem minClock_apply (a t : ℝ≥0) : minClock a t = min t a := by simp [minClock]

/-- The composition of `1_{[1, ∞)}` with `min t a` is `1_{[1, ∞)}` for `a ≥ 1` and `0` otherwise. -/
theorem unitStep_comp_minClock (a t : ℝ≥0) :
    (unitStep 1).comp (minClock a) t = if 1 ≤ t ∧ 1 ≤ a then 1 else 0 := by
  have hmono : Monotone (minClock a) := fun s t h ↦ by
    simpa only [minClock_apply] using min_le_min_right a h
  simp [coe_comp_of_monotone _ hmono, unitStep_apply]

-- The clocks `min t (1 - 1 / (n + 1))` converge to `min t 1`.
example : Tendsto (fun n : ℕ ↦ minClock (1 - 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (minClock 1)) :=
  ((Continuous.cadlag_ofContinuous (f := fun a t ↦ min t a) (by fun_prop)).tendsto 1).comp
    tendsto_one_sub

-- Composed with `1_{[1, ∞)}` they give the zero path, but their limit gives `1_{[1, ∞)}`.
example : (unitStep 1).comp (minClock 1) = unitStep 1 ∧
    ¬Tendsto (fun n : ℕ ↦ (unitStep 1).comp (minClock (1 - 1 / ((n : ℝ≥0) + 1)))) atTop
      (𝓝 ((unitStep 1).comp (minClock 1))) := by
  have hone : (unitStep 1).comp (minClock 1) = unitStep 1 := by
    ext t
    simp [unitStep_comp_minClock, unitStep_apply]
  have hzero (n : ℕ) : (unitStep 1).comp (minClock (1 - 1 / ((n : ℝ≥0) + 1))) = const 0 := by
    ext t
    rw [unitStep_comp_minClock, const_apply,
      ite_eq_right fun h ↦ not_le.2 (one_sub_lt_one n) h.2]
  refine ⟨hone, fun h ↦ ?_⟩
  rw [hone, funext hzero, tendsto_const_nhds_iff] at h
  have h1 : (const 0 : Cadlag ℝ) 1 = unitStep 1 1 := by rw [h]
  simp [unitStep_apply] at h1

/-! ### An outer path jumping at the initial value of the limit clock -/

/-- The clock `t ↦ a + t`, started at `a`. -/
def shiftClock (a : ℝ≥0) : Cadlag ℝ≥0 := ofContinuous ⟨(a + ·), by fun_prop⟩

/-- The values of the clock `t ↦ a + t`. -/
@[simp] theorem shiftClock_apply (a t : ℝ≥0) : shiftClock a t = a + t := by simp [shiftClock]

-- The clocks `1 - 1 / (n + 1) + t` converge to `1 + t`, which is strictly increasing.
example : Tendsto (fun n : ℕ ↦ shiftClock (1 - 1 / ((n : ℝ≥0) + 1))) atTop (𝓝 (shiftClock 1)) :=
  ((Continuous.cadlag_ofContinuous (f := fun a t ↦ a + t) (by fun_prop)).tendsto 1).comp
    tendsto_one_sub

-- Composed with `1_{[1, ∞)}` they start at `0`, but their limit gives the constant path `1`.
example : (unitStep 1).comp (shiftClock 1) = const 1 ∧
    ¬Tendsto (fun n : ℕ ↦ (unitStep 1).comp (shiftClock (1 - 1 / ((n : ℝ≥0) + 1)))) atTop
      (𝓝 ((unitStep 1).comp (shiftClock 1))) := by
  have hmono : Monotone (shiftClock 1) := fun s t h ↦ by simpa using h
  refine ⟨?_, fun h ↦ ?_⟩
  · ext t
    simp [coe_comp_of_monotone _ hmono, unitStep_apply]
  · have hlim := (continuous_eval_zero.tendsto _).comp h
    simp only [Function.comp_def, comp_apply_zero, shiftClock_apply, add_zero, unitStep_apply,
      not_le.2 (one_sub_lt_one _), le_refl, ite_true, ite_false, tendsto_const_nhds_iff,
      zero_ne_one] at hlim

/-! ### Clocks which are not monotone -/

/-- The clock `t ↦ |t - 1|`. -/
def distClock : Cadlag ℝ≥0 := ofContinuous ⟨(nnDist · 1), by fun_prop⟩

/-- The values of the clock `t ↦ |t - 1|`. -/
@[simp] theorem distClock_apply (t : ℝ≥0) : distClock t = nnDist t 1 := by simp [distClock]

-- This clock is not monotone, but its composition with the identity path is itself.
example : ¬Monotone distClock ∧ (ofContinuous (.id ℝ≥0)).comp distClock = distClock := by
  refine ⟨fun h ↦ ?_, ofContinuous_id_comp _⟩
  have h01 := h (zero_le_one (α := ℝ≥0))
  simp [NNReal.nnDist_eq] at h01

/-- The function `1 + (1 - t) sin (1 / (1 - t))` for `t < 1`, equal to `1` for `t ≥ 1`. The
truncated subtraction of `ℝ≥0` and the convention `0⁻¹ = 0` cover both cases. -/
def sinFun (t : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (1 + (1 - t : ℝ≥0) * Real.sin ((1 - t : ℝ≥0) : ℝ)⁻¹)

/-- The defining formula of `sinFun`. -/
theorem sinFun_def (t : ℝ≥0) :
    sinFun t = Real.toNNReal (1 + (1 - t : ℝ≥0) * Real.sin ((1 - t : ℝ≥0) : ℝ)⁻¹) := (rfl)

/-- The function `sinFun` is continuous, also at `1`. -/
theorem continuous_sinFun : Continuous sinFun :=
  continuous_real_toNNReal.comp <| continuous_const.add <|
    Real.continuous_mul_sin_inv.comp (by fun_prop : Continuous fun t : ℝ≥0 ↦ ((1 - t : ℝ≥0) : ℝ))

/-- The path `1_{[1, ∞)}` along `sinFun` reads the sign of `sin (1 / (1 - t))`. -/
theorem unitStep_sinFun (t : ℝ≥0) :
    unitStep 1 (sinFun t) = if 0 ≤ Real.sin ((1 - t : ℝ≥0) : ℝ)⁻¹ then 1 else 0 := by
  rw [unitStep_apply, sinFun_def]
  congr 1
  rw [Real.one_le_toNNReal, le_add_iff_nonneg_right, eq_iff_iff]
  rcases (1 - t).coe_nonneg.eq_or_lt with h | h
  · simp [← h]
  · exact mul_nonneg_iff_of_pos_left h

/-- The composition of `1_{[1, ∞)}` with `sinFun` is not càdlàg. -/
theorem not_isCadlag_unitStep_comp_sinFun : ¬IsCadlag (unitStep 1 ∘ sinFun) := by
  intro h
  -- The composition has no left limit at `1`.
  obtain ⟨L, hL⟩ := h.tendsto_nhdsLT 1
  -- Along `1 - 1 / (c + 2 π n)` the composition is constant, and its value is given by the sign of
  -- `sin c`.
  have key (c : ℝ≥0) (hc : 1 ≤ c) : L = if 0 ≤ Real.sin c then 1 else 0 := by
    let a (n : ℕ) : ℝ≥0 := (c + n * (2 * NNReal.pi))⁻¹
    have ha0 (n : ℕ) : 0 < a n := by positivity
    have ha1 (n : ℕ) : a n ≤ 1 := inv_le_one_of_one_le₀ (hc.trans le_self_add)
    have ha : Tendsto a atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_add_self) ?_)
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (mul_pos two_pos NNReal.pi_pos)
    have ht : Tendsto (fun n ↦ 1 - a n) atTop (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.sub ha,
        .of_forall fun n ↦ tsub_lt_self one_pos (ha0 n)⟩
    refine tendsto_nhds_unique (hL.comp ht) (tendsto_const_nhds.congr fun n ↦ ?_)
    simp only [Function.comp_apply, unitStep_sinFun, tsub_tsub_cancel_of_le (ha1 n)]
    simp [a, Real.sin_add_nat_mul_two_pi]
  have h1 := key (NNReal.pi / 2) (by
    rw [← NNReal.coe_le_coe]; simpa using Real.one_le_pi_div_two)
  have h2 := key (NNReal.pi / 2 + NNReal.pi) (by
    rw [← NNReal.coe_le_coe]
    simpa using Real.one_le_pi_div_two.trans (le_add_of_nonneg_right Real.pi_pos.le))
  rw [h1] at h2
  norm_num [Real.sin_add_pi] at h2

-- For this clock the composition is the junk value, the constant path at `x (y 0)`.
example : (unitStep 1).comp (ofContinuous ⟨sinFun, continuous_sinFun⟩) =
    const (unitStep 1 (sinFun 0)) := by
  rw [comp_of_not_isCadlag _ _ (by simpa using not_isCadlag_unitStep_comp_sinFun)]
  simp

end TauCeti.Examples.SkorokhodComposition
