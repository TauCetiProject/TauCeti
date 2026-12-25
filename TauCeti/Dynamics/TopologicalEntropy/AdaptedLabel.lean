/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.TopologicalEntropy.NetCover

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
are small in the dynamical distance `d_n`. This is the partition used to show that a Gibbs measure
is the only equilibrium state.

## References

* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), Definition 6.1 (adapted partitions).
-/

public section

open Dynamics Set
open scoped Uniformity

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- The relation `{p | dist p.1 p.2 < r}` is symmetric, so its dynamical ball about `x` is also
its inverse ball. -/
private theorem inv_ball_dynEntourage_dist_lt (T : X → X) (r : ℝ) (n : ℕ) (x : X) :
    (dynEntourage T {p : X × X | dist p.1 p.2 < r} n).inv.ball x =
      (dynEntourage T {p : X × X | dist p.1 p.2 < r} n).ball x := by
  ext y
  simp only [SetRel.mem_ball, SetRel.mem_inv, mem_dynEntourage, mem_ofPred_eq, dist_comm]

/-- **A measurable label refining disjoint sets.** Let `B i ⊆ B₂ i` be measurable sets, the `B i`
pairwise disjoint and the `B₂ i` covering. A point gets the first index whose set `B i` contains
it or, if there is none, the first index whose set `B₂ i` contains it. -/
private theorem exists_measurable_label_of_pairwise_disjoint {α : Type*} [MeasurableSpace α]
    {N : ℕ} {B B₂ : Fin N → Set α} (hB : ∀ i, MeasurableSet (B i))
    (hB₂ : ∀ i, MeasurableSet (B₂ i)) (hBB₂ : ∀ i, B i ⊆ B₂ i)
    (hdisj : Pairwise (Function.onFun Disjoint B))
    (hcov : ∀ y, ∃ i, y ∈ B₂ i) :
    ∃ ℓ : α → Fin N, Measurable ℓ ∧ (∀ i, B i ⊆ ℓ ⁻¹' {i}) ∧ ∀ y, y ∈ B₂ (ℓ y) := by
  classical
  set D : Set α := ⋃ i, B i
  let p : α → ℕ → Prop := fun y k ↦ ∃ h : k < N, y ∈ B ⟨k, h⟩ ∨ (y ∉ D ∧ y ∈ B₂ ⟨k, h⟩)
  have hp (y : α) : ∃ k, p y k := by
    by_cases hy : y ∈ D
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      exact ⟨i, i.isLt, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := hcov y
      exact ⟨i, i.isLt, Or.inr ⟨hy, hi⟩⟩
  have hpm (k : ℕ) : MeasurableSet {y | p y k} := by
    by_cases hk : k < N
    · simp only [p, hk, exists_true_left, ofPred_or]
      exact (hB _).union ((MeasurableSet.iUnion hB).compl.inter (hB₂ _))
    · simp [p, hk]
  let ℓ : α → Fin N := fun y ↦ ⟨Nat.find (hp y), (Nat.find_spec (hp y)).1⟩
  have hℓ : Measurable ℓ := by
    refine measurable_to_countable' fun i ↦ ?_
    have : ℓ ⁻¹' {i} = (fun y ↦ Nat.find (hp y)) ⁻¹' {(i : ℕ)} := by
      ext y
      simp [ℓ, Fin.ext_iff]
    rw [this]
    exact measurable_find hp hpm (measurableSet_singleton _)
  refine ⟨ℓ, hℓ, fun i z hz ↦ ?_, fun y ↦ ?_⟩
  · -- A point of `B i` lies in no other `B j`, so its label is `i`.
    have hzD : z ∈ D := mem_iUnion.2 ⟨i, hz⟩
    refine Fin.ext ((Nat.find_eq_iff (hp z)).2 ⟨⟨i.isLt, Or.inl hz⟩, fun j hj ⟨hjN, hzj⟩ ↦ ?_⟩)
    have hzj : z ∈ B ⟨j, hjN⟩ := hzj.resolve_right fun h ↦ h.1 hzD
    have hne : (⟨j, hjN⟩ : Fin N) ≠ i := fun h ↦ (Fin.ext_iff.1 h ▸ hj).false
    exact (hdisj hne).ne_of_mem hzj hz rfl
  · obtain ⟨hk, hy⟩ := Nat.find_spec (hp y)
    rcases hy with hy | hy
    · exact hBB₂ _ hy
    · exact hy.2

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
  obtain ⟨ℓ, hℓ, hsub, hmem⟩ := exists_measurable_label_of_pairwise_disjoint
    (B := fun i ↦ (dynEntourage T U n).ball (x i)) (B₂ := fun i ↦ B₂ (x i))
    (fun i ↦ hopen U (isOpen_lt continuous_dist continuous_const) _)
    (fun i ↦ hopen _ (isOpen_lt continuous_dist continuous_const) _)
    (fun i ↦ SetRel.ball_mono (dynEntourage_monotone T n fun p hp ↦
      (show dist p.1 p.2 < r from hp).trans (by linarith)) _)
    (fun i j hij ↦ by
      have := hnet.2 (hxs i) (hxs j) (hxinj.ne hij)
      simpa only [Function.onFun, hU, inv_ball_dynEntourage_dist_lt] using this)
    fun y ↦ by
      obtain ⟨z, hz, hyz⟩ := hcov (mem_univ y)
      refine ⟨s.equivFin ⟨z, hz⟩, ?_⟩
      have hxi : x (s.equivFin ⟨z, hz⟩) = z := by simp [hx]
      simp only [hxi, hB₂, SetRel.mem_ball, mem_dynEntourage, mem_ofPred_eq]
      intro k hk
      obtain ⟨w, hw₁, hw₂⟩ := mem_dynEntourage.1 hyz k hk
      have h₁ : dist (T^[k] y) w < r := hw₁
      have h₂ : dist w (T^[k] z) < r := hw₂
      linarith [dist_triangle (T^[k] y) w (T^[k] z)]
  exact ⟨s.card, x, ℓ, hℓ, hsub, hmem⟩

end TauCeti
