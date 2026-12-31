/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Data.Int.Cast.Basic

/-!
# Natural casts of bounded count measures

For a measure on natural counts bounded almost surely by `n`, casting and then applying
`x ↦ n - x` agrees with taking the natural complement before casting. This transports native
count-complement identities to additive groups with measurable subtraction. A measure on `ℕ`
without mass at `0` is recovered by shifting it down by one and back up
(`MeasureTheory.Measure.map_add_one_map_sub_one`). An injective cast keeps the atoms
(`MeasureTheory.Measure.map_natCast_singleton`).
-/

public section

namespace MeasureTheory.Measure

/-- Casting a measure on `ℕ` to a type in which distinct natural numbers stay distinct keeps its
atoms. -/
@[simp]
theorem map_natCast_singleton {R : Type*} [AddMonoidWithOne R] [CharZero R] [MeasurableSpace R]
    [MeasurableSingletonClass R] (μ : Measure ℕ) (k : ℕ) :
    μ.map (Nat.cast : ℕ → R) {(k : R)} = μ {k} := by
  rw [map_apply .of_discrete (measurableSet_singleton _)]
  congr 1
  ext
  simp

/-- For counts bounded almost surely by `n`, reflection after casting agrees with casting
the natural complement. -/
theorem map_sub_map_cast_of_ae_le {R : Type*} [AddGroupWithOne R] [MeasurableSpace R]
    [MeasurableSub R] (μ : Measure ℕ) {n : ℕ} (h : ∀ᵐ k ∂μ, k ≤ n) :
    (μ.map (Nat.cast : ℕ → R)).map (fun x ↦ (n : R) - x) =
      (μ.map (fun k ↦ n - k)).map (Nat.cast : ℕ → R) := by
  rw [map_map (measurable_const_sub _) Measurable.of_discrete,
    map_map Measurable.of_discrete Measurable.of_discrete]
  apply map_congr
  filter_upwards [h] with k hk
  exact (Nat.cast_sub hk).symm

/-- A measure on `ℕ` that gives no mass to `0` is recovered by shifting it down by one and back
up. -/
theorem map_add_one_map_sub_one {μ : Measure ℕ} (h : μ {0} = 0) :
    (μ.map (· - 1)).map (· + 1) = μ := by
  rw [map_map (measurable_of_countable _) (measurable_of_countable _)]
  conv_rhs => rw [← map_id (μ := μ)]
  refine map_congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with k hk
  simp only [Set.mem_singleton_iff] at hk
  simp only [Function.comp_apply, id]
  omega

end MeasureTheory.Measure
