/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The smooth step between two points

`TauCeti.smoothStep a b` is `Real.smoothTransition` rescaled to the interval `[a, b]`: for `a < b`
it is a smooth function on `ℝ` with values in `[0, 1]`, equal to `0` on `(-∞, a]` and to `1` on
`[b, ∞)`. It is an explicit function of `a`, `b` and the variable, so it can be used inside
definitions; `TauCeti.exists_contDiff_step` gives a step with a bound on its derivative instead.

## Main declarations

* `TauCeti.smoothStep`: the smooth step from `0` at `a` to `1` at `b`.
* `TauCeti.contDiff_smoothStep`, `TauCeti.continuous_smoothStep`: the smooth step is smooth.
* `TauCeti.smoothStep_of_le_left`, `TauCeti.smoothStep_of_right_le`: its values outside `(a, b)`.
* `TauCeti.smoothStep_left`, `TauCeti.smoothStep_right`: its values at `a` and `b`.
* `TauCeti.smoothStep_mem_Icc`: its values lie in `[0, 1]`.
* `TauCeti.monotone_smoothStep`: for `a ≤ b` it is monotone.
* `TauCeti.exists_forall_norm_iteratedDeriv_smoothStep_le`: its derivatives up to any finite order
  are bounded.
-/

public section

noncomputable section

open Set

namespace TauCeti

/-- The smooth step between `a` and `b`: for `a < b` it is `0` up to `a`, `1` from `b` on, and runs
smoothly from `0` to `1` in between. -/
def smoothStep (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

/-- The defining formula of the smooth step. -/
theorem smoothStep_def (a b t : ℝ) :
    smoothStep a b t = Real.smoothTransition ((t - a) / (b - a)) :=
  (rfl)

/-- The smooth step is smooth. -/
@[fun_prop]
theorem contDiff_smoothStep {n : ℕ∞} (a b : ℝ) : ContDiff ℝ n (smoothStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The smooth step is continuous. -/
@[fun_prop]
theorem continuous_smoothStep (a b : ℝ) : Continuous (smoothStep a b) :=
  (contDiff_smoothStep (n := 0) a b).continuous

/-- The smooth step between `a` and `b` is `0` up to `a`. -/
@[simp]
theorem smoothStep_of_le_left {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) : smoothStep a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_nonneg.2 hab))

/-- The smooth step between `a` and `b` is `1` from `b` on. -/
@[simp]
theorem smoothStep_of_right_le {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : smoothStep a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right ht a))

/-- The smooth step between `a` and `b` is `0` at `a`, for any `a` and `b`. -/
@[simp]
theorem smoothStep_left (a b : ℝ) : smoothStep a b a = 0 := by
  rw [smoothStep_def, sub_self, zero_div, Real.smoothTransition.zero]

/-- The smooth step between `a` and `b` is `1` at `b`. Not a `simp` lemma, because `simp` proves it
with `smoothStep_of_right_le`. -/
theorem smoothStep_right {a b : ℝ} (hab : a < b) : smoothStep a b b = 1 :=
  smoothStep_of_right_le hab le_rfl

/-- The values of the smooth step lie in `[0, 1]`. -/
theorem smoothStep_mem_Icc (a b t : ℝ) : smoothStep a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The smooth step between `a ≤ b` is monotone. -/
theorem monotone_smoothStep {a b : ℝ} (hab : a ≤ b) : Monotone (smoothStep a b) := fun _ _ hst ↦
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hst a) (sub_nonneg.2 hab))

/-- The derivatives of the smooth step of orders at most `n` have a common bound on `ℝ`. -/
theorem exists_forall_norm_iteratedDeriv_smoothStep_le (a b : ℝ) (n : ℕ) :
    ∃ R, ∀ i ≤ n, ∀ t, ‖iteratedDeriv i (smoothStep a b) t‖ ≤ R := by
  choose C hC using Real.smoothTransition.exists_forall_norm_iteratedDeriv_le
  have hs : smoothStep a b = fun t ↦ Real.smoothTransition ((b - a)⁻¹ * (t - a)) :=
    funext fun t ↦ by rw [smoothStep_def, div_eq_inv_mul]
  obtain ⟨R, hR⟩ := ((Finset.range (n + 1)).image fun i ↦ ‖(b - a)⁻¹ ^ i‖ * C i).exists_le
  refine ⟨R, fun i hi t ↦ le_trans ?_
    (hR _ (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hi)))⟩
  rw [hs, iteratedDeriv_comp_sub_const i (fun t ↦ Real.smoothTransition ((b - a)⁻¹ * t)) a,
    iteratedDeriv_comp_const_mul Real.smoothTransition.contDiff, norm_mul]
  gcongr
  exact hC i _

end TauCeti
