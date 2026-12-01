/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Joint measurability of left-continuous families

A family `f : α → ℝ → β` into a pseudo-metrizable Borel space that is measurable in `α` for each
fixed `t : ℝ` and left-continuous in `ℝ` for each fixed `a : α` is jointly measurable on `α × ℝ`.
Approximating `t` strictly from the left by dyadic step functions `((⌊2^m * t⌋ : ℝ) - 1) / 2^m`
exhibits `Function.uncurry f` as a pointwise limit of measurable functions.

## Main declarations

* `TauCeti.measurable_uncurry_of_isLeftContinuous`: joint measurability on `α × ℝ` from sectionwise
  measurability in `α` and left-continuity in `ℝ`.
-/

public section

open Filter MeasureTheory TopologicalSpace

namespace TauCeti

/-- A family `f : α → ℝ → β` into a pseudo-metrizable Borel space with measurable `t`-sections
and left-continuous `a`-sections is jointly measurable on `α × ℝ`. -/
theorem measurable_uncurry_of_isLeftContinuous {α β : Type*} [MeasurableSpace α]
    [TopologicalSpace β] [PseudoMetrizableSpace β] [MeasurableSpace β] [BorelSpace β]
    {f : α → ℝ → β} (hf_meas : ∀ t, Measurable fun a => f a t)
    (hf_left : ∀ a, IsLeftContinuous (f a)) : Measurable (Function.uncurry f) := by
  let step (m : ℕ) (t : ℝ) : ℝ := ((⌊(2 : ℝ) ^ m * t⌋ : ℝ) - 1) / (2 : ℝ) ^ m
  have hstep_meas (m : ℕ) : Measurable fun p : α × ℝ => f p.1 (step m p.2) :=
    (measurable_from_prod_countable_left (f := fun q : α × ℤ => f q.1 (((q.2 : ℝ) - 1) / 2 ^ m))
      fun j => by dsimp only; exact hf_meas _).comp
      (measurable_fst.prodMk ((measurable_const.mul measurable_id).floor.comp measurable_snd))
  refine measurable_of_tendsto_metrizable hstep_meas (tendsto_pi_nhds.2 fun ⟨a, t⟩ => ?_)
  have hstep_lt (m : ℕ) : step m t < t := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).2
    (by linarith [Int.floor_le ((2 : ℝ) ^ m * t)])
  refine (hf_left a t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hstep_lt⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := t)).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 2))
    tendsto_const_nhds (fun m => ?_) (fun m => (hstep_lt m).le)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiv : t - 2 * ((2 : ℝ) ^ m)⁻¹ = ((2 : ℝ) ^ m * t - 2) / (2 : ℝ) ^ m := by field_simp
  rw [hdiv, div_le_div_iff_of_pos_right hpow]
  linarith [Int.sub_one_lt_floor ((2 : ℝ) ^ m * t)]

end TauCeti
