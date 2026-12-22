/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Whitney
import TauCeti.Topology.Order.Interval.Displacement

/-!
# Displacing finite frequency sets off dyadic cube boundaries

An arbitrarily small common translation preserves the membership of finitely many points in
finitely many half-open central dyadic cubes. At the translated points these memberships are
locally constant. Including both endpoints of each scale interval gives the same conclusion
for cubic frequency shells. This permits restriction of sharp frequency projections to lattice
points, including points lying on the original boundaries.
-/

open Filter Set
open scoped Topology

public section

namespace TauCeti

variable {d : Type*}

/-- Away from its coordinate boundary hyperplanes, membership in a central dyadic cube is
locally constant, in Euclidean coordinates. -/
theorem dyadicFrequencyCube_eventually_mem_iff [Finite d] (k : ℤ) {x : EuclideanSpace ℝ d}
    (hx : ∀ i, x i ≠ -(2 : ℝ) ^ k ∧ x i ≠ (2 : ℝ) ^ k) :
    ∀ᶠ y in 𝓝 x, (WithLp.ofLp y ∈ dyadicFrequencyCube k ↔
      WithLp.ofLp x ∈ dyadicFrequencyCube k) := by
  have h (i : d) (a : ℝ) (ha : x i ≠ a) :
      ∀ᶠ y in 𝓝 x, (y i < a ↔ x i < a) := by
    by_cases hlt : x i < a
    · filter_upwards [((PiLp.continuous_apply 2 _ i).continuousAt).eventually
        (eventually_lt_nhds hlt)] with y hy
      exact iff_of_true hy hlt
    · have hgt : a < x i := lt_of_le_of_ne (le_of_not_gt hlt) ha.symm
      filter_upwards [((PiLp.continuous_apply 2 _ i).continuousAt).eventually
        (eventually_gt_nhds hgt)] with y hy
      exact iff_of_false (not_lt.mpr hy.le) hlt
  have hcoord := eventually_all.mpr fun i ↦
    (h i _ (hx i).1).and (h i _ (hx i).2)
  filter_upwards [hcoord] with y hy
  simp only [mem_dyadicFrequencyCube]
  exact forall_congr' fun i ↦ by
    have hl := (hy i).1.not
    simpa only [not_lt] using hl.and (hy i).2

variable [Fintype d]

/-- Finitely many central half-open dyadic cubes can be sampled after an arbitrarily small
common translation, with unchanged memberships and locally constant values at every sample.
The same translation works for every point and scale, including the zero point. -/
theorem exists_dyadicFrequencyCube_boundary_displacement
    (s : Finset (EuclideanSpace ℝ d)) (K : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : EuclideanSpace ℝ d, ‖b‖ < ε ∧ ∀ x ∈ s, ∀ k ∈ K,
      ∀ᶠ y in 𝓝 (x + b), (WithLp.ofLp y ∈ dyadicFrequencyCube k ↔
        WithLp.ofLp x ∈ dyadicFrequencyCube k) := by
  have hcoord : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ s, ∀ k ∈ K, ∀ i : d,
      ((x i + t < -(2 : ℝ) ^ k ↔ x i < -(2 : ℝ) ^ k) ∧
        x i + t ≠ -(2 : ℝ) ^ k) ∧
      ((x i + t < (2 : ℝ) ^ k ↔ x i < (2 : ℝ) ^ k) ∧ x i + t ≠ (2 : ℝ) ^ k) :=
    (s.eventually_all.mpr fun x _ ↦ K.eventually_all.mpr fun k _ ↦
      eventually_all.mpr fun i ↦ (eventually_add_lt_iff_and_ne (x i) _).and
        (eventually_add_lt_iff_and_ne (x i) _))
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖(WithLp.toLp 2 (fun _ : d ↦ t) : EuclideanSpace ℝ d)‖ < ε := by
    have hc : Continuous (fun t : ℝ ↦
        ‖(WithLp.toLp 2 (fun _ : d ↦ t) : EuclideanSpace ℝ d)‖) := by fun_prop
    have hzero : ‖(WithLp.toLp 2 (fun _ : d ↦ (0 : ℝ)) : EuclideanSpace ℝ d)‖ < ε := by
      simpa only [← Pi.zero_def, WithLp.toLp_zero, norm_zero] using hε
    exact (hc.continuousAt.eventually (gt_mem_nhds hzero)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hsmall⟩ := (hcoord.and hsmall).exists
  refine ⟨WithLp.toLp 2 (fun _ : d ↦ t), hsmall, fun x hx k hk ↦ ?_⟩
  have heq : WithLp.ofLp (x + WithLp.toLp 2 (fun _ : d ↦ t)) ∈ dyadicFrequencyCube k ↔
      WithLp.ofLp x ∈ dyadicFrequencyCube k := by
    simp only [mem_dyadicFrequencyCube, PiLp.add_apply]
    exact forall_congr' fun i ↦ by
      have hl := (ht x hx k hk i).1.1.not
      simpa only [not_lt] using hl.and (ht x hx k hk i).2.1
  exact (dyadicFrequencyCube_eventually_mem_iff k (fun i ↦ by
    simpa only [PiLp.add_apply, PiLp.toLp_apply] using
      ⟨(ht x hx k hk i).1.2, (ht x hx k hk i).2.2⟩)).mono fun _ hy ↦ hy.trans heq

/-- A common arbitrarily small translation preserves any finite collection of sharp dyadic
shell memberships and makes each one locally constant at all the sampled frequencies. -/
theorem exists_dyadicFrequencyShell_boundary_displacement
    (s : Finset (EuclideanSpace ℝ d)) (K : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : EuclideanSpace ℝ d, ‖b‖ < ε ∧ ∀ x ∈ s, ∀ k ∈ K,
      ∀ᶠ y in 𝓝 (x + b), (WithLp.ofLp y ∈ dyadicFrequencyShell k ↔
        WithLp.ofLp x ∈ dyadicFrequencyShell k) := by
  classical
  obtain ⟨b, hb, h⟩ := exists_dyadicFrequencyCube_boundary_displacement s
    (K ∪ K.image (· + 1)) hε
  refine ⟨b, hb, fun x hx k hk ↦ ?_⟩
  filter_upwards [h x hx k (Finset.mem_union_left _ hk),
    h x hx (k + 1) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hk))] with y hi ho
  simp only [dyadicFrequencyShell_eq_sdiff, Set.mem_sdiff]
  exact ho.and hi.not

end TauCeti
