/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.TopologicalEntropy.DynamicalDistance
import TauCeti.Dynamics.TopologicalEntropy.NetCover
import TauCeti.MeasureTheory.Function.MeasurableSelection

/-!
# Measurable labels adapted to Bowen balls

Let `T` be a continuous map of a compact pseudometric space. For every `n` and `r > 0` there are
finitely many points `x i` and a measurable label `ℓ` with values in their indices such that the
fiber `ℓ ⁻¹' {i}` contains the Bowen ball `B_n(x i, r)` and lies in the Bowen ball `B_n(x i, 2 r)`
(`TauCeti.exists_measurable_label_ball_dynEntourage`). The points form a maximal
`(n, r)`-separated set: their Bowen balls of radius `r` are pairwise disjoint, and maximality makes
the Bowen balls of radius `2 r` cover the space.

Such a partition is the adapted partition of Climenhaga and Thompson. Its atoms are squeezed
between two Bowen balls, so masses of atoms are controlled by the Gibbs property while the atoms
are small in the dynamical distance `d_n`. This is the partition used to show that the
equilibrium states of an expansive homeomorphism are absolutely continuous with respect to a Gibbs
measure.

Points with the same label stay `4 r`-close for `n` steps (`TauCeti.dist_iterate_lt_of_label_eq`).
So, if points that stay close along an orbit segment are very close in the middle of it, the atoms
that meet `T^[m] ⁻¹' K`, for `K` compact, lie in `T^[m] ⁻¹' U` for a given open `U ⊇ K`
(`TauCeti.exists_iterate_mem_of_label_eq`).

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Definition 6.1 (adapted partitions).
-/

public section

open Dynamics Set
open scoped Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- **Labels adapted to Bowen balls.** For a continuous map `T` of a compact pseudometric space,
`r > 0` and `n : ℕ`, there are finitely many points `x i` and a measurable label `ℓ` with values in
their indices such that each fiber `ℓ ⁻¹' {i}` contains the Bowen ball `B_n(x i, r)` and every
point `y` lies in the Bowen ball `B_n(x (ℓ y), 2 r)`. -/
theorem exists_measurable_label_ball_dynEntourage [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hT : Continuous T) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∃ (N : ℕ) (x : Fin N → X) (ℓ : X → Fin N), Measurable ℓ ∧
      (∀ i, (dynEntourage T {p | dist p.1 p.2 < r} n).ball (x i) ⊆ ℓ ⁻¹' {i}) ∧
      ∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)) := by
  set U : SetRel X X := {p | dist p.1 p.2 < r} with hU
  have hmemU (a b : X) : (a, b) ∈ U ↔ dist a b < r := by simp [hU]
  have : U.IsRefl := ⟨fun a ↦ by simp [hU, hr]⟩
  have : U.IsSymm := ⟨fun a b h ↦ by simpa [hU, dist_comm] using h⟩
  -- A maximal `(n, r)`-separated set `s` exists and is a cover at scale `2 r`.
  have hfin : netMaxcard T univ U n < ⊤ :=
    (netMaxcard_le_coverMincard T univ n).trans_lt
      (coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
        (CompactSpace.uniformContinuous_of_continuous hT) (Metric.dist_mem_uniformity hr) n)
  obtain ⟨s, hnet, hcard⟩ := (netMaxcard_finite_iff T univ U n).1 hfin
  have hcov := hnet.isDynCoverOf_comp hcard
  set B₂ : X → Set X := fun z ↦ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball z with hB₂
  have hopen (V : SetRel X X) (hV : IsOpen V) (z : X) :
      MeasurableSet ((dynEntourage T V n).ball z) :=
    (UniformSpace.isOpen_ball z (isOpen.dynEntourage hT hV n)).measurableSet
  -- Enumerate `s`, and label by the balls of radii `r` and `2 r` about its points.
  set x : Fin s.card → X := fun i ↦ (s.equivFin.symm i : X) with hx
  have hxs (i : Fin s.card) : x i ∈ s := (s.equivFin.symm i).property
  have hxinj : Function.Injective x := Subtype.val_injective.comp s.equivFin.symm.injective
  obtain ⟨ℓ, hℓ, hsub, hmem⟩ := MeasureTheory.exists_measurable_label_of_pairwise_disjoint
    (B := fun i ↦ (dynEntourage T U n).ball (x i)) (B₂ := fun i ↦ B₂ (x i))
    (fun i ↦ hopen U (isOpen_lt continuous_dist continuous_const) _)
    (fun i ↦ hopen _ (isOpen_lt continuous_dist continuous_const) _)
    (fun i ↦ SetRel.ball_mono (dynEntourage_monotone T n fun p hp ↦
      ((hmemU p.1 p.2).1 hp).trans (by linarith)) _)
    (fun i j hij ↦ by
      have := hnet.2 (hxs i) (hxs j) (hxinj.ne hij)
      simpa only [Function.onFun, SetRel.inv_eq_self] using this)
    fun y ↦ by
      obtain ⟨z, hz, hyz⟩ := hcov (mem_univ y)
      refine ⟨s.equivFin ⟨z, hz⟩, ?_⟩
      have hxi : x (s.equivFin ⟨z, hz⟩) = z := by simp [hx]
      simp only [hxi, hB₂, SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
      intro k hk
      obtain ⟨w, hw₁, hw₂⟩ := mem_dynEntourage.1 hyz k hk
      have h₁ : dist (T^[k] y) w < r := (hmemU _ _).1 hw₁
      have h₂ : dist w (T^[k] z) < r := (hmemU _ _).1 hw₂
      linarith [dist_triangle (T^[k] y) w (T^[k] z)]
  exact ⟨s.card, x, ℓ, hℓ, hsub, hmem⟩

/-- Two points with the same label, for a label whose fibers lie in the Bowen balls
`B_n(x i, 2 r)`, stay `4 r`-close during the times `0, …, n - 1`. -/
theorem dist_iterate_lt_of_label_eq {ι : Type*} {r : ℝ} {n : ℕ} {x : ι → X} {ℓ : X → ι}
    (hmem : ∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    {y z : X} (hyz : ℓ y = ℓ z) {k : ℕ} (hk : k < n) : dist (T^[k] y) (T^[k] z) < 4 * r := by
  simp only [ball_dynEntourage_eq_setOf_forall_dist_lt, mem_ofPred_eq] at hmem
  have hy := hmem y k hk
  have hz := hmem z k hk
  rw [hyz] at hy
  linarith [dist_triangle_left (T^[k] y) (T^[k] z) (T^[k] (x (ℓ z)))]

/-- **Unions of fibers inside an open set.** Let `T` be a map for which points that stay `δ`-close
along an orbit segment are close in the middle of the segment (`hw`). For a compact set `K` inside
an open set `U` and `4 r ≤ δ`, there is `m` such that for every label `ℓ` whose fibers lie in Bowen
balls `B_(2m+1)(x i, 2 r)`, a point sharing its label with a point of `T^[m] ⁻¹' K` lies in
`T^[m] ⁻¹' U`. -/
theorem exists_iterate_mem_of_label_eq {δ : ℝ}
    (hw : ∀ ε > 0, ∃ m : ℕ, ∀ x y, (∀ i < 2 * m + 1, dist (T^[i] x) (T^[i] y) ≤ δ) →
      dist (T^[m] x) (T^[m] y) < ε)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {r : ℝ} (hrδ : 4 * r ≤ δ) :
    ∃ m : ℕ, ∀ {ι : Type*} {x : ι → X} {ℓ : X → ι},
      (∀ y, y ∈ (dynEntourage T {p | dist p.1 p.2 < 2 * r} (2 * m + 1)).ball (x (ℓ y))) →
        ∀ y z, ℓ y = ℓ z → T^[m] z ∈ K → T^[m] y ∈ U := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := hw ρ hρ
  exact ⟨m, fun hmem y z hyz hz ↦ hρU (Metric.mem_thickening_iff.2
    ⟨_, hz, hm _ _ fun _ hi ↦ (dist_iterate_lt_of_label_eq hmem hyz hi).le.trans hrδ⟩)⟩

end TauCeti
