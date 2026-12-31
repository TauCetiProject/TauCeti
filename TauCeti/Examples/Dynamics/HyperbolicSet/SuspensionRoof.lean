/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.MappingTorus.Roof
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
  obtain ⟨s, hs, hne⟩ : ∃ s ∈ Icc (0 : ℝ) 1, P.bump s ≠ 0 := by
    by_contra! h
    have h₀ : ∫ s in (0 : ℝ)..1, P.bump s = ∫ _ in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ h s (by rwa [uIcc_of_le zero_le_one] at hs)
    simp [P.integral_bump] at h₀
  refine ⟨s, hs, fun h ↦ hne ?_⟩
  rw [speed_mk_of_roof_one φ P hP hs, speed_mk_of_roof_one φ P hP (by simp),
    P.bump_eq_zero (s := 0) (by simp)] at h
  have := P.bump_nonneg s
  field_simp at h
  linarith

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
  rw [P.minimalPeriod_suspensionFlow_mk_zero_of_isFixedPt φ hR hp,
    P.minimalPeriod_suspensionFlow_mk_zero_of_isFixedPt φ hR hq, hRp, hRq, pair_comm,
    dense_addSubgroupClosure_pair_iff, div_one]
  exact irrational_sqrt_two

/-- The constant `c = 2` is not allowed for a roof with the value `1`: for every continuous `ρ` with
integral `1` over `[0, 1]` that vanishes outside `(1 / 4, 3 / 4)`, the denominator
`2 + (1 - 2) ρ(s)` vanishes for some `s`. -/
theorem exists_two_add_mul_eq_zero {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hsupp : ∀ s ∉ Ioo (1 / 4 : ℝ) (3 / 4), ρ s = 0) (hint : ∫ s in (0 : ℝ)..1, ρ s = 1) :
    ∃ s, 2 + (1 - 2) * ρ s = 0 := by
  -- If `ρ` had no value `≥ 2`, its integral over an interval of length `1 / 2` would be below `1`.
  obtain ⟨a, ha⟩ : ∃ a, 2 ≤ ρ a := by
    by_contra! h
    have hhalf : ∫ s in (1 / 4 : ℝ)..(3 / 4), ρ s = 1 := by
      have hIoo : support ρ ⊆ Ioo (1 / 4 : ℝ) (3 / 4) := support_subset_iff'.2 hsupp
      rw [intervalIntegral.integral_eq_integral_of_support_subset
          (hIoo.trans Ioo_subset_Ioc_self), ← hint,
        intervalIntegral.integral_eq_integral_of_support_subset
          (hIoo.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by norm_num) (by norm_num))))]
    have hlt : ∫ s in (1 / 4 : ℝ)..(3 / 4), ρ s < ∫ _ in (1 / 4 : ℝ)..(3 / 4), (2 : ℝ) :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
        hρ.continuousOn continuousOn_const (fun s _ ↦ (h s).le)
        ⟨1 / 2, by norm_num, h _⟩
    rw [hhalf, intervalIntegral.integral_const] at hlt
    norm_num at hlt
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hρ
    ⟨0, by rw [hsupp 0 (by norm_num)]; exact zero_le_two⟩ ⟨a, ha⟩
  exact ⟨s, by rw [hs]; norm_num⟩

end TauCeti.Examples.SuspensionRoof
