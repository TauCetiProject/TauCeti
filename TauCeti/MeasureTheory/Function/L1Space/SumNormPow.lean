/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Integrability of powers of finite sums of norms

Against a finite measure, if finitely many functions `g j` lie in `Lⁿ`, then the `n`-th power of
the pointwise sum of their norms is integrable, and so is every almost everywhere strongly
measurable function dominated by it (`TauCeti.integrable_of_norm_le_sum_norm_pow`). In
particular, if the `g j` lie in `L^{2m}`, the `m`-th power of the pointwise sum of their squared
norms, which is the `2m`-th power of their square function, is integrable
(`TauCeti.integrable_sum_norm_sq_pow`). Such square-function moments appear on the right-hand
side of moment inequalities for sums of independent random variables, such as those of
Khintchine and of Marcinkiewicz–Zygmund.
-/

public section

open MeasureTheory Finset

namespace TauCeti

variable {α κ F : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup F]

/-- Against a finite measure, an almost everywhere strongly measurable function whose norm is
dominated by the `n`-th power of a finite sum of norms of functions in `Lⁿ` is integrable. -/
theorem integrable_of_norm_le_sum_norm_pow {G : Type*} [NormedAddCommGroup G] {f : α → G}
    (hf : AEStronglyMeasurable f μ) (t : Finset κ) {g : κ → α → F} {n : ℕ}
    (hg : ∀ j ∈ t, MemLp (g j) n μ) (hle : ∀ᵐ a ∂μ, ‖f a‖ ≤ (∑ j ∈ t, ‖g j a‖) ^ n) :
    Integrable f μ :=
  (memLp_finsetSum t fun j hj ↦ (hg j hj).norm).integrable_norm_pow' |>.mono' hf <| by
    filter_upwards [hle] with a ha
    rwa [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]

/-- Against a finite measure, if finitely many functions `g j` lie in `L^{2m}`, then the `m`-th
power of the pointwise sum of their squared norms is integrable. -/
theorem integrable_sum_norm_sq_pow (t : Finset κ) {g : κ → α → F} {m : ℕ}
    (hg : ∀ j ∈ t, MemLp (g j) (2 * m) μ) :
    Integrable (fun a ↦ (∑ j ∈ t, ‖g j a‖ ^ 2) ^ m) μ := by
  refine integrable_of_norm_le_sum_norm_pow
    ((t.aestronglyMeasurable_fun_sum fun j hj ↦ (hg j hj).aestronglyMeasurable.norm.pow 2).pow m)
    t (n := 2 * m) (fun j hj ↦ by exact_mod_cast hg j hj) (.of_forall fun a ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), pow_mul]
  gcongr
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

end TauCeti
