/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
import TauCeti.MeasureTheory.Group.OrbitCutoff.Stages
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# Sums over orbits that vanish by a twist

Let a discrete subgroup `Γ` of a second countable locally compact group `G` act on a countable set
`Y`, and let `k_y` (`y ∈ Y`) be continuous functions on `G` with `k_{γ • y} (γ x) = k_y (x)`. Say
that `y` is *twisted* if left translation by some `u ∈ G` multiplies `k_y` by a constant `c ≠ 1`
with `|c| = 1`. Integrals over `Γ \ G` are integrals against `Γ.cutoffMeasure μ`.

The integral over `Γ \ G` of the sum of the `k_z` over the orbit of a twisted `y` unfolds to the
integral of `k_y` over `Γ_y \ G`, for the stabiliser `Γ_y`, and that integral is zero. So the
twisted points of a `Γ`-stable set can be dropped when the sum of the `k_y` is integrated term by
term. This is how a unipotent period of a theta kernel is reduced to the terms on which the
character of the period is the character of the kernel.

## Main results

* `Subgroup.integral_tsum_orbit_eq_zero_of_twist`: the sum over the orbit of a twisted point has
  integral zero.
* `Subgroup.integral_tsum_eq_zero_of_twist`: so has the sum over a `Γ`-stable set of twisted points.
* `Subgroup.hasSum_integral_of_twist`: if `B \ A` is a `Γ`-stable set of twisted points, the
  integrals of the `k_y` with `y ∈ A` add up to the integral of the sum over `B`.

## References

Adapted from `New.Grading.tsum_integral_classTerm_orbit_eq_zero`,
`New.Grading.integral_tsum_classTerm_eq_zero` and `New.Grading.tsum_integral_eq_of_not_survives`
in `src/Lib/Weil/Periods/Unfolding.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Γ` is the group of rational points of a
Bessel subgroup and `k_y` is a constant term of a theta kernel; here `Γ`, `Y` and `k` are arbitrary.
-/

public section

open MeasureTheory Measure Set MulAction

open scoped ENNReal

namespace Subgroup

variable {G Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [μ.IsHaarMeasure]

variable [MulAction Γ Y] [Countable Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [CompleteSpace V] [SecondCountableTopology V] {k : Y → G → V}

variable (hk : ∀ y, Continuous (k y)) (hk_inv : ∀ (γ : Γ) y x, k (γ • y) (γ * x) = k y x)
include hk hk_inv

/-- **The sum over a twisted orbit has integral zero.** Let the `k_y` be continuous with
`k_{γ • y} (γ x) = k_y (x)`, and let the sum of the norms `‖k_z‖` over the orbit of `y` have finite
integral over `Γ \ G`. If left translation by some `u` multiplies `k_y` by a constant `c ≠ 1` with
`|c| = 1`, then `∫_{Γ\G} ∑_{z ∈ Γ y} k_z = 0`. -/
theorem integral_tsum_orbit_eq_zero_of_twist {y : Y}
    (h_fin : ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂Γ.cutoffMeasure μ < ∞) {u : G} {c : ℂ}
    (hc : ‖c‖ = 1) (hc_ne : c ≠ 1) (hu : ∀ x, k y (u * x) = c • k y x) :
    ∫ x, ∑' z : orbit Γ y, k z x ∂Γ.cutoffMeasure μ = 0 := by
  borelize V
  have hS : (stabilizer Γ y).map Γ.subtype ≤ Γ := by
    simpa using (stabilizer Γ y).map_le_range Γ.subtype
  have : DiscreteTopology ((stabilizer Γ y).map Γ.subtype) :=
    .of_subset (s := (Γ : Set G)) inferInstance hS
  obtain ⟨-, -, -, h⟩ := integral_tsum_orbit_eq_integral_stabilizer (Γ := Γ) (μ := μ) (k := k)
    (y := y) (by intros; exact (hk _).measurable) (by intros; exact hk_inv _ _ _) (.inl h_fin)
  rw [h]
  refine integral_cutoffMeasure_eq_zero_of_twist μ (hk y) ?_ hc hc_ne hu
  rintro _ ⟨γ, hγ, rfl⟩ x
  simpa [mem_stabilizer_iff.1 hγ] using hk_inv γ y x

/-- **The sum over a stable set of twisted points has integral zero.** Let the `k_y` be continuous
with `k_{γ • y} (γ x) = k_y (x)`. Let `A ⊂ Y` be stable under `Γ`, let the sum of the norms `‖k_y‖`
over `A` have finite integral over `Γ \ G`, and for every `y ∈ A` let left translation by some `u`
multiply `k_y` by a constant `c ≠ 1` with `|c| = 1`. Then `∫_{Γ\G} ∑_{y ∈ A} k_y = 0`. -/
theorem integral_tsum_eq_zero_of_twist {A : Set Y} (hA : ∀ γ : Γ, ∀ y ∈ A, γ • y ∈ A)
    (h_fin : ∫⁻ x, ∑' y : A, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞)
    (h_twist : ∀ y ∈ A, ∃ (u : G) (c : ℂ), ‖c‖ = 1 ∧ c ≠ 1 ∧ ∀ x, k y (u * x) = c • k y x) :
    ∫ x, ∑' y : A, k y x ∂Γ.cutoffMeasure μ = 0 := by
  -- Integrate term by term, and group the terms by orbits.
  let p (y : Y) : V := ∫ x, k y x ∂Γ.cutoffMeasure μ
  have h_sum : HasSum (A.indicator p) (∫ x, ∑' y : A, k y x ∂Γ.cutoffMeasure μ) :=
    hasSum_subtype_iff_indicator.1 (hasSum_integral_of_lintegral_tsum_enorm_ne_top
      (fun y ↦ (hk y).aestronglyMeasurable) h_fin.ne)
  refine (h_sum.tsum_fiberwise (Quotient.mk (orbitRel Γ Y))).unique ?_
  convert hasSum_zero with q
  induction q using Quotient.inductionOn with | _ y
  have h_fibre : Quotient.mk (orbitRel Γ Y) ⁻¹' {⟦y⟧} = orbit Γ y := by
    ext z
    rw [mem_preimage, mem_singleton_iff, Quotient.eq, orbitRel_apply]
  rw [h_fibre]
  by_cases hy : y ∈ A
  · have h_sub : orbit Γ y ⊆ A := by
      rintro _ ⟨γ, rfl⟩
      exact hA γ y hy
    have h_orbit : ∫⁻ x, ∑' z : orbit Γ y, ‖k z x‖ₑ ∂Γ.cutoffMeasure μ < ∞ :=
      (lintegral_mono fun x ↦ tsum_mono_subtype (fun z ↦ ‖k z x‖ₑ) h_sub).trans_lt h_fin
    obtain ⟨u, c, hc, hc_ne, hu⟩ := h_twist y hy
    exact (tsum_congr fun z ↦ indicator_of_mem (h_sub z.property) p).trans
      ((hasSum_integral_of_lintegral_tsum_enorm_ne_top
        (fun z : orbit Γ y ↦ (hk z).aestronglyMeasurable) h_orbit.ne).tsum_eq.trans
        (integral_tsum_orbit_eq_zero_of_twist hk hk_inv h_orbit hc hc_ne hu))
  · refine (tsum_congr fun z ↦ indicator_of_notMem (fun hz ↦ hy ?_) p).trans tsum_zero
    obtain ⟨γ, hγ⟩ := mem_orbit_iff.1 z.property
    simpa [← hγ] using hA γ⁻¹ z hz

/-- **Twisted points can be dropped.** Let the `k_y` be continuous with `k_{γ • y} (γ x) = k_y (x)`,
and let the sum of the norms `‖k_y‖` over `B ⊂ Y` have finite integral over `Γ \ G`. Let `A ⊂ B` be
such that `B \ A` is stable under `Γ` and for every `y ∈ B \ A` left translation by some `u`
multiplies `k_y` by a constant `c ≠ 1` with `|c| = 1`. Then the integrals of the `k_y` over
`Γ \ G`, for `y ∈ A`, add up to `∫_{Γ\G} ∑_{y ∈ B} k_y`. -/
theorem hasSum_integral_of_twist {A B : Set Y} (hAB : A ⊆ B)
    (h_stable : ∀ γ : Γ, ∀ y ∈ B \ A, γ • y ∈ B \ A)
    (h_fin : ∫⁻ x, ∑' y : B, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞)
    (h_twist : ∀ y ∈ B \ A, ∃ (u : G) (c : ℂ), ‖c‖ = 1 ∧ c ≠ 1 ∧ ∀ x, k y (u * x) = c • k y x) :
    HasSum (fun y : A ↦ ∫ x, k y x ∂Γ.cutoffMeasure μ)
      (∫ x, ∑' y : B, k y x ∂Γ.cutoffMeasure μ) := by
  let p (y : Y) : V := ∫ x, k y x ∂Γ.cutoffMeasure μ
  have h_sub {C : Set Y} (hC : C ⊆ B) : ∫⁻ x, ∑' y : C, ‖k y x‖ₑ ∂Γ.cutoffMeasure μ < ∞ :=
    (lintegral_mono fun x ↦ tsum_mono_subtype (fun z ↦ ‖k z x‖ₑ) hC).trans_lt h_fin
  have h_int {C : Set Y} (hC : C ⊆ B) :
      HasSum (p ∘ ((↑) : C → Y)) (∫ x, ∑' y : C, k y x ∂Γ.cutoffMeasure μ) :=
    hasSum_integral_of_lintegral_tsum_enorm_ne_top (fun y ↦ (hk y).aestronglyMeasurable)
      (h_sub hC).ne
  have h_diff : HasSum (p ∘ ((↑) : ↥(B \ A) → Y)) 0 :=
    integral_tsum_eq_zero_of_twist hk hk_inv h_stable (h_sub sdiff_subset) h_twist ▸
      h_int sdiff_subset
  have h_B := (h_int hAB).add_disjoint disjoint_sdiff_right h_diff
  rw [union_sdiff_cancel hAB, add_zero] at h_B
  rw [← h_B.unique (h_int Subset.rfl)]
  exact h_int hAB

end Subgroup
