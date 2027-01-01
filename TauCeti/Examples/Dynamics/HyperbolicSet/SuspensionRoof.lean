/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Roof
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Examples: suspension flows with a variable roof

Three checks of `TauCeti.RoofProfile.suspensionFlow`, the suspension of a diffeomorphism `φ` with
roof `R`, the flow of the field with speed `1 / (c + (R x - c) ρ(s))` at `[s, x]`.

* A roof with values `1` and `√2` at two fixed points of `φ` gives closed orbits of least periods
  `1` and `√2`, which generate a dense subgroup of `ℝ`
  (`TauCeti.Examples.SuspensionRoof.dense_addSubgroupClosure_minimalPeriod`). The periods of the
  suspension flow with constant roof `1` are integers.
* For the roof `1` and `c = 1 / 2` the speed is `2 / (1 + ρ(s))`, which is not constant, although
  every return time is `1` (`TauCeti.Examples.SuspensionRoof.speed_mk_of_roof_one`,
  `TauCeti.Examples.SuspensionRoof.exists_speed_mk_ne`, and `TauCeti.RoofProfile.isLeast_return`
  for `R = 1`).
* The condition `c ≤ R` is needed: for `R x = 1` and `c = 2` the denominator `2 - ρ(s)` vanishes
  somewhere when `ρ` is supported in `(1 / 4, 3 / 4)`
  (`TauCeti.Examples.SuspensionRoof.exists_two_add_mul_eq_zero`).
-/

public section

open Function MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.Examples.SuspensionRoof

open SmoothMappingTorus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Speed

variable {m : ℕ∞ω} (φ : M ≃ₘ^m⟮I, I⟯ M) (P : RoofProfile fun _ : M ↦ (1 : ℝ))

/-- For the roof `1` and `c = 1 / 2` the speed at `[s, x]` is `2 / (1 + ρ(s))`. -/
theorem speed_mk_of_roof_one (hP : P.base = 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : M) :
    P.speed φ (SmoothMappingTorus.mk φ s x) = 2 / (1 + P.bump s) := by
  rw [P.speed_mk_of_mem_Icc φ hs, hP,
    show 1 / 2 + (1 - 1 / 2) * P.bump s = (1 + P.bump s) / 2 by ring, inv_div]

/-- For the roof `1` and `c = 1 / 2` the speed is not constant on any vertical segment. -/
theorem exists_speed_mk_ne (hP : P.base = 1 / 2) (x : M) :
    ∃ s ∈ Icc (0 : ℝ) 1, P.speed φ (SmoothMappingTorus.mk φ s x) ≠
      P.speed φ (SmoothMappingTorus.mk φ 0 x) := by
  -- The function `ρ` takes its average `1`, and it vanishes at `0`.
  obtain ⟨s, hs, hs₁⟩ := exists_eq_interval_average (zero_ne_one (α := ℝ))
    P.contDiff_bump.continuous.continuousOn
  rw [interval_average_eq_div, P.integral_bump, sub_zero, div_one] at hs₁
  rw [uIoo_of_le zero_le_one] at hs
  refine ⟨s, Ioo_subset_Icc_self hs, ?_⟩
  rw [speed_mk_of_roof_one φ P hP (Ioo_subset_Icc_self hs),
    speed_mk_of_roof_one φ P hP (by simp), hs₁, P.bump_eq_zero (s := 0) (by simp)]
  norm_num

end Speed

variable [T2Space M] [CompactSpace M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompleteSpace E] (φ : M ≃ₘ⟮I, I⟯ M)

/-- For the roof `1` every first return time is `1`, whatever the profile. -/
example (P : RoofProfile fun _ : M ↦ (1 : ℝ)) (x : M) :
    IsLeast {τ : ℝ | 0 < τ ∧
      P.suspensionFlow φ contMDiff_const τ (SmoothMappingTorus.mk φ 0 x) ∈
        range (SmoothMappingTorus.mk φ 0)} 1 :=
  P.isLeast_return φ contMDiff_const x

/-- A roof with values `1` and `√2` at two fixed points `p` and `q` of `φ` gives closed orbits
through `[0, p]` and `[0, q]` whose least periods generate a dense subgroup of `ℝ`. -/
theorem dense_addSubgroupClosure_minimalPeriod {R : M → ℝ} (P : RoofProfile R)
    (hR : ContMDiff I 𝓘(ℝ) 1 R) {p q : M} (hp : IsFixedPt φ p) (hq : IsFixedPt φ q)
    (hRp : R p = 1) (hRq : R q = √2) :
    Dense (AddSubgroup.closure {(P.suspensionFlow φ hR).minimalPeriod (SmoothMappingTorus.mk φ 0 p),
      (P.suspensionFlow φ hR).minimalPeriod (SmoothMappingTorus.mk φ 0 q)} : Set ℝ) := by
  rw [P.minimalPeriod_suspensionFlow_mk_of_isFixedPt φ hR hp,
    P.minimalPeriod_suspensionFlow_mk_of_isFixedPt φ hR hq, hRp, hRq, pair_comm,
    dense_addSubgroupClosure_pair_iff, div_one]
  exact irrational_sqrt_two

/-- The constant `c = 2` is not allowed for a roof with the value `1`: for every continuous `ρ` with
integral `1` over `[0, 1]` that vanishes outside `(1 / 4, 3 / 4)`, the denominator
`2 + (1 - 2) ρ(s)` vanishes for some `s`. -/
theorem exists_two_add_mul_eq_zero {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hsupp : ∀ s ∉ Ioo (1 / 4 : ℝ) (3 / 4), ρ s = 0) (hint : ∫ s in (0 : ℝ)..1, ρ s = 1) :
    ∃ s, 2 + (1 - 2) * ρ s = 0 := by
  -- The average of `ρ` over `(1 / 4, 3 / 4)` is `2`, and `ρ` takes this value.
  have hhalf : ∫ s in (1 / 4 : ℝ)..(3 / 4), ρ s = 1 := by
    have hIoo : support ρ ⊆ Ioo (1 / 4 : ℝ) (3 / 4) := support_subset_iff'.2 hsupp
    rw [intervalIntegral.integral_eq_integral_of_support_subset
        (hIoo.trans Ioo_subset_Ioc_self), ← hint,
      intervalIntegral.integral_eq_integral_of_support_subset
        (hIoo.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num) (by norm_num))))]
  obtain ⟨s, -, hs⟩ := exists_eq_interval_average (a := 1 / 4) (b := 3 / 4) (by norm_num)
    hρ.continuousOn
  rw [interval_average_eq_div, hhalf] at hs
  exact ⟨s, by rw [hs]; norm_num⟩

end TauCeti.Examples.SuspensionRoof
