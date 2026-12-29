/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.SkorokhodSpace.Continuous
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath

/-!
# Examples: first-passage times of càdlàg paths

Worked instances of the continuity criterion `TauCeti.Cadlag.continuousAt_firstPassage_iff` for the
first-passage time above a level, the level `1` unless stated otherwise.

* The path `t ↦ t` passes `1` at time `1`, and the first-passage time is continuous there.
* The path `t ↦ min t 1` reaches `1` but never exceeds it, so its first-passage time is `∞`. The
  paths `t ↦ min t 1 + ε t` converge to it as `ε ↓ 0`, and their first-passage times `1 / (1 + ε)`
  converge to `1`. So the first-passage time is not continuous at `t ↦ min t 1`.
* The constant path at a level `a` never exceeds `a`, while the constant paths at `a + 1 / (n + 1)`
  converge to it and are above `a` from the start. So the first-passage time above `a` is not
  continuous at the constant path `a`, for any level `a`.
* At the path `t ↦ ⌊t⌋`, the first-passage time above `u` is continuous exactly when `u` is not a
  natural number. So the countable set of exceptional levels in
  `AEMeasurable.countable_setOf_not_ae_continuousAt_firstPassage` can be infinite.
* The first time at which a path is at least `1`, rather than strictly above `1`, is not upper
  semicontinuous: it is `1` for `t ↦ min t 1` and `∞` for `t ↦ min t 1 - ε` with `ε > 0`.
-/

public section

open Filter Set TauCeti.Cadlag
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.CadlagFirstPassage

/-- The path `t ↦ t`. -/
noncomputable def linearPath : Cadlag ℝ :=
  ofContinuous ⟨fun t ↦ (t : ℝ), by fun_prop⟩

@[simp] theorem linearPath_apply (t : ℝ≥0) : linearPath t = t := by simp [linearPath]

/-- The path `t ↦ min t 1 + ε t`. -/
noncomputable def tiltedPath (ε : ℝ) : Cadlag ℝ :=
  ofContinuous <| ContinuousMap.curry ⟨fun p : ℝ × ℝ≥0 ↦ min (p.2 : ℝ) 1 + p.1 * p.2, by fun_prop⟩ ε

@[simp] theorem tiltedPath_apply (ε : ℝ) (t : ℝ≥0) :
    tiltedPath ε t = min (t : ℝ) 1 + ε * t := by simp [tiltedPath]

/-- The path `t ↦ min t 1 - ε`. -/
noncomputable def loweredPath (ε : ℝ) : Cadlag ℝ :=
  ofContinuous <| ContinuousMap.curry ⟨fun p : ℝ × ℝ≥0 ↦ min (p.2 : ℝ) 1 - p.1, by fun_prop⟩ ε

@[simp] theorem loweredPath_apply (ε : ℝ) (t : ℝ≥0) :
    loweredPath ε t = min (t : ℝ) 1 - ε := by simp [loweredPath]

/-- The paths `t ↦ min t 1 + ε t` depend continuously on `ε` for the J1 topology. -/
theorem continuous_tiltedPath : Continuous tiltedPath :=
  isClosedEmbedding_ofContinuous.continuous.comp (map_continuous _)

/-- The paths `t ↦ min t 1 - ε` depend continuously on `ε` for the J1 topology. -/
theorem continuous_loweredPath : Continuous loweredPath :=
  isClosedEmbedding_ofContinuous.continuous.comp (map_continuous _)

/-! ### A path at which the first-passage time is continuous -/

/-- The path `t ↦ t` passes the level `1` at time `1`. -/
theorem firstPassage_linearPath : firstPassage 1 linearPath = 1 := by
  simpa using firstPassage_eq_coe_of_forall_lt_apply_iff (a := 1) (x := linearPath) (t := 1)
    fun s ↦ by simp

/-- The first-passage time above `1` is continuous at the path `t ↦ t`. -/
example : ContinuousAt (firstPassage 1) linearPath := by
  refine continuousAt_firstPassage fun s hs ↦ ?_
  rw [firstPassage_linearPath, ENNReal.coe_lt_one_iff] at hs
  exact ((runningSup_le_iff _).2 fun u hu ↦ by simpa using hu).trans_lt (NNReal.coe_lt_one.2 hs)

/-! ### A path that reaches the level without exceeding it -/

/-- The path `t ↦ min t 1` never exceeds `1`. -/
theorem firstPassage_tiltedPath_zero : firstPassage 1 (tiltedPath 0) = ⊤ := by simp

/-- For `ε > 0`, the path `t ↦ min t 1 + ε t` passes the level `1` at time `1 / (1 + ε)`. With
`ε = 1 / n` this is `n / (n + 1)`. -/
theorem firstPassage_tiltedPath {ε : ℝ≥0} (hε : 0 < ε) :
    firstPassage 1 (tiltedPath ε) = ((1 + ε)⁻¹ : ℝ≥0) := by
  refine firstPassage_eq_coe_of_forall_lt_apply_iff fun s ↦ ?_
  have hε' : (0 : ℝ) < ε := hε
  rw [tiltedPath_apply, ← NNReal.coe_lt_coe, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one,
    inv_lt_iff_one_lt_mul₀ (by positivity)]
  rcases le_total (s : ℝ) 1 with hs | hs
  · rw [min_eq_left hs]
    ring_nf
  · rw [min_eq_right hs]
    constructor <;> intro <;> nlinarith

/-- The first-passage times of the paths `t ↦ min t 1 + ε t` converge to `1` as `ε ↓ 0`, although
the limit path never passes the level. -/
example : Tendsto (fun ε : ℝ≥0 ↦ firstPassage 1 (tiltedPath ε)) (𝓝[>] 0) (𝓝 1) := by
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ (1 + ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun ε : ℝ≥0 ↦ (1 + ε)⁻¹) 0 := by fun_prop (disch := simp)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine (ENNReal.tendsto_coe.2 hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using (firstPassage_tiltedPath hε).symm

/-- The supremum of `t ↦ min t 1` over `[0, 1]` is the level `1`, although the path never passes it.
So the first-passage time above `1` is not continuous there. -/
example : ¬ContinuousAt (firstPassage 1) (tiltedPath 0) := by
  rw [continuousAt_firstPassage_iff]
  intro h
  have hlt : ((1 : ℝ≥0) : ℝ≥0∞) < firstPassage 1 (tiltedPath 0) := by
    rw [firstPassage_tiltedPath_zero]
    exact ENNReal.coe_lt_top
  exact (h 1 hlt).not_ge (by simpa using (tiltedPath 0).self_le_runningSup 1)

/-- The constant paths at `a + 1 / (n + 1)` converge to the constant path at `a`. They are above `a`
from the start, while the limit never exceeds `a`. -/
example (a : ℝ) : Tendsto (fun n : ℕ ↦ const (a + 1 / ((n : ℝ) + 1))) atTop (𝓝 (const a)) ∧
    (∀ n : ℕ, firstPassage a (const (a + 1 / ((n : ℝ) + 1))) = 0) ∧
    firstPassage a (const a) = ⊤ :=
  ⟨(Cadlag.continuous_const.tendsto a).comp
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a),
    fun n ↦ firstPassage_const_of_lt (lt_add_of_pos_right a (by positivity)), by simp⟩

/-- The first-passage time above `a` is not continuous at the constant path `a`. -/
example (a : ℝ) : ¬ContinuousAt (firstPassage a) (const a) := by
  rw [continuousAt_firstPassage_iff]
  intro h
  simpa using h 0 (by simp)

/-! ### A path with infinitely many exceptional levels -/

/-- The path `t ↦ ⌊t⌋` stays at every natural number `k` for a unit of time before it passes `k`,
and at no other level. So the first-passage time above `u` is not continuous there exactly when `u`
is a natural number. -/
example : {u : ℝ | ¬ContinuousAt (firstPassage u) (stepPath 1 fun j ↦ (j : ℝ))} =
    range ((↑) : ℕ → ℝ) := by
  have hmono : Monotone (stepPath 1 fun j ↦ (j : ℝ)) := fun s t hst ↦ by
    simpa using Nat.floor_mono hst
  ext u
  simp only [mem_ofPred_eq, continuousAt_firstPassage_iff, (runningSup_eq_self_iff _).2 hmono,
    not_forall, not_lt, mem_range]
  constructor
  · rintro ⟨s, hs, hu⟩
    exact ⟨⌊s⌋₊, by simpa using (apply_le_of_lt_firstPassage hs).antisymm hu⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, by simp⟩
    have hpass : firstPassage k (stepPath 1 fun j ↦ (j : ℝ)) = ((k + 1 : ℕ) : ℝ≥0∞) := by
      simpa using firstPassage_stepPath_eq_div (c := 1) (s := fun j ↦ (j : ℝ)) (a := k)
        (j := k + 1) (by simp) fun i hi ↦ Nat.cast_le.2 (Nat.lt_succ_iff.1 hi)
    rw [hpass]
    exact_mod_cast k.lt_succ_self

/-! ### The first time at which a path is at least the level -/

/-- The path `t ↦ min t 1` first takes a value at least `1` at time `1`. -/
theorem hittingAfter_Ici_loweredPath_zero :
    Function.hittingAfter (loweredPath 0) (Ici 1) 0 = (1 : ℝ≥0) := by
  refine le_antisymm (Function.hittingAfter_le_of_mem zero_le (by simp)) ?_
  exact Function.le_hittingAfter fun s _ hs ↦ WithTop.coe_le_coe.2 (by simpa using hs)

/-- For `ε > 0`, the path `t ↦ min t 1 - ε` never takes a value at least `1`. -/
theorem hittingAfter_Ici_loweredPath {ε : ℝ} (hε : 0 < ε) :
    Function.hittingAfter (loweredPath ε) (Ici 1) 0 = ⊤ := by
  refine Function.hittingAfter_eq_top_iff.2 fun t _ ht ↦ ?_
  rw [mem_Ici, loweredPath_apply] at ht
  linarith [min_le_right (t : ℝ) 1]

/-- The first time at which a path is at least `1` is not upper semicontinuous, in contrast with
`TauCeti.Cadlag.upperSemicontinuous_firstPassage`. -/
example : ¬UpperSemicontinuous fun x : Cadlag ℝ ↦ (Function.hittingAfter x (Ici 1) 0 : ℝ≥0∞) := by
  intro h
  have hlt : (Function.hittingAfter (loweredPath 0) (Ici 1) 0 : ℝ≥0∞) < 2 := by
    rw [hittingAfter_Ici_loweredPath_zero]
    exact ENNReal.coe_lt_coe.2 one_lt_two
  have hev := (continuous_loweredPath.tendsto 0).eventually (h (loweredPath 0) 2 hlt)
  obtain ⟨ε, hε, hpos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  dsimp only at hε
  rw [hittingAfter_Ici_loweredPath hpos] at hε
  exact not_top_lt hε

end TauCeti.Examples.CadlagFirstPassage
