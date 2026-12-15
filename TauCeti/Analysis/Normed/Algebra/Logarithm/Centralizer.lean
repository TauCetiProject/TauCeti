/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Ring.Units
import TauCeti.Analysis.Normed.Algebra.Logarithm.Inverse

/-!
# Exponentials and centralizers in complete normed algebras over the rationals

Near zero, an element has the same centralizer as its exponential.
Use the local logarithm and commutation of every term in its series.
-/

public section

open Set Filter Topology NormedSpace

namespace NormedSpace

variable {R : Type*} [NormedRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- The exponential sends every neighborhood of zero to a neighborhood of one. -/
theorem exp_image_mem_nhds {U : Set R} (hu : U ∈ 𝓝 0) : exp '' U ∈ 𝓝 1 := by
  have ht := (analyticAt_log_one ℚ R).continuousAt.tendsto
  rw [log_one] at ht
  filter_upwards [eventually_exp_log R, ht hu] with x he hx
  exact ⟨log x, hx, he⟩

/-- Near zero the exponential is injective and preserves centralizers. -/
theorem exists_exp_neighborhood (R : Type*) [NormedRing R] [NormedAlgebra ℚ R]
    [CompleteSpace R] :
    ∃ U ∈ 𝓝 (0 : R), InjOn exp U ∧ ∀ x ∈ U, ∀ y : R, Commute (exp x) y → Commute x y := by
  refine ⟨_, eventually_log_exp R, ?_, ?_⟩
  · intro x hx y hy he
    exact (show log (exp x) = x from hx).symm.trans ((congrArg log he).trans hy)
  intro x hx y hc
  rw [← show log (exp x) = x from hx, log_eq_tsum ℚ]
  exact Commute.tsum_left _ fun n ↦
    (((hc.sub_left (Commute.one_left _)).pow_left n).smul_left _)

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* Rˣ}

/-- A small logarithm puts the corresponding element in a prescribed neighborhood. -/
theorem exists_exp_preimage_nhds (hρ : IsInducing ρ) {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : R), ∀ x ∈ U, ∀ g : G, (ρ g : R) = exp x → g ∈ V := by
  have h := Units.isOpenEmbedding_val.isInducing.comp hρ
  rw [h.nhds_eq_comap, Function.comp_apply, map_one, Units.val_one] at hV
  obtain ⟨W, hw, hs⟩ := mem_comap.mp hV
  have ht := (exp_hasFPowerSeriesAt_zero (𝕂 := ℚ) (𝔸 := R)).continuousAt.tendsto
  rw [exp_zero] at ht
  exact ⟨exp ⁻¹' W, ht hw, fun _ hx g hg ↦ hs (show (ρ g : R) ∈ W by rw [hg]; exact hx)⟩

/-- Elements sufficiently near the identity have arbitrarily small logarithms. -/
theorem exp_lift_mem_nhds (hρ : ContinuousAt ρ 1) {U : Set R} (hu : U ∈ 𝓝 0) :
    {g : G | (ρ g : R) ∈ exp '' U} ∈ 𝓝 1 := by
  have ht := Units.continuous_val.continuousAt.tendsto.comp hρ.tendsto
  rw [map_one, Units.val_one] at ht
  exact ht (exp_image_mem_nhds hu)

end NormedSpace
