/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.NetEntropy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Dynamics.Flow.DynamicalDistance
import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import TauCeti.Dynamics.TopologicalEntropy.NetCover
import TauCeti.MeasureTheory.Function.MeasurableSelection

/-!
# Measurable labels adapted to Bowen balls

Let `T` be a continuous map of a compact pseudometric space. For every `n` and `r > 0` there are
finitely many points `x i` and a measurable label `ℓ` with values in their indices such that the
fiber `ℓ ⁻¹' {i}` contains the Bowen ball `B_n(x i, r)` and lies in the Bowen ball `B_n(x i, 2 r)`
(`TauCeti.exists_measurable_label_ball_dynEntourage`). The points form a maximal
`(n, r)`-separated set: their Bowen balls of radius `r` are pairwise disjoint, and maximality makes
the Bowen balls of radius `2 r` cover the space. Two points with the same label stay `4 r`-close for
`n` steps (`TauCeti.dist_iterate_lt_of_label_eq`).

Suppose that orbit segments staying `δ`-close are very close away from their ends, as they are for
an expansive homeomorphism with constant `δ`. Then unions of fibers of a label whose fibers stay
`δ`-close approximate sets in the middle of the orbit segment: for `K` compact and `U ⊇ K` open some
union of fibers lies between `T^[m] ⁻¹' K` and `T^[m] ⁻¹' U`
(`TauCeti.exists_forall_exists_finset_preimage_subset`).

Such a partition is the adapted partition of Climenhaga and Thompson. Its atoms are squeezed
between two Bowen balls, so masses of atoms are controlled by the Gibbs property while the atoms
are small in the dynamical distance `d_n`. This is the partition used to show that the
equilibrium states of an expansive homeomorphism are absolutely continuous with respect to a Gibbs
measure.

The `Flow` namespace gives the counterparts for continuous real flows and their Bowen balls:
`Flow.exists_measurable_label_ball_flowBowenEntourage`, `Flow.dynamicalDistance_lt_of_label_eq`,
and `Flow.exists_apply_mem_of_label_eq`.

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

/-- **Unions of fibers between a compact and an open set.** Suppose that orbit segments that stay
`δ`-close are very close away from their ends. Let `K` be a compact set inside an open set `U`. For
all large `m` and all `n > 2 m`, every label with finitely many values whose fibers stay `δ`-close
for `n` steps has a union of fibers between `T^[m] ⁻¹' K` and `T^[m] ⁻¹' U`. -/
theorem exists_forall_exists_finset_preimage_subset {δ : ℝ}
    (hwin : ∀ η > 0, ∃ m : ℕ, ∀ (N : ℕ) (x y : X), (∀ i < N, dist (T^[i] x) (T^[i] y) ≤ δ) →
      ∀ i, m ≤ i → i + m < N → dist (T^[i] x) (T^[i] y) < η)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n > 2 * m, ∀ {ι : Type*} [Finite ι] (ℓ : X → ι),
      (∀ y z, ℓ y = ℓ z → ∀ i < n, dist (T^[i] y) (T^[i] z) ≤ δ) →
        ∃ J : Finset ι, T^[m] ⁻¹' K ⊆ ℓ ⁻¹' J ∧ ℓ ⁻¹' J ⊆ T^[m] ⁻¹' U := by
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_thickening_subset_open hU hKU
  obtain ⟨m₀, hm₀⟩ := hwin ρ hρ
  refine ⟨m₀, fun m hm n hn ι _ ℓ hℓ ↦ ?_⟩
  -- Take the fibers that meet `T^[m] ⁻¹' K`.
  refine ⟨(toFinite (ℓ '' (T^[m] ⁻¹' K))).toFinset, ?_⟩
  rw [Finite.coe_toFinset]
  refine ⟨subset_preimage_image _ _, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := hy
  exact hρU (Metric.mem_thickening_iff.2 ⟨_, hz, hm₀ n y z (hℓ y z hzy.symm) m hm (by omega)⟩)

end TauCeti

namespace Flow

open Set

/-- **Labels adapted to flow Bowen balls.** For a continuous real flow `g` on a compact
pseudometric space, `r > 0` and `t ≥ 0`, there are finitely many points `x i` and a measurable
label `ℓ` with values in their indices such that each fiber `ℓ ⁻¹' {i}` contains the open flow
Bowen ball `B_t(x i, r)` and every point `y` lies in `B_t(x (ℓ y), 2 * r)`. -/
theorem exists_measurable_label_ball_flowBowenEntourage {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (g : Flow ℝ X) {r : ℝ}
    (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ∃ (N : ℕ) (x : Fin N → X) (ℓ : X → Fin N), Measurable ℓ ∧
      (∀ i, (g.flowBowenEntourage {p | dist p.1 p.2 < r} t).ball (x i) ⊆ ℓ ⁻¹' {i}) ∧
      ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} t).ball (x (ℓ y)) := by
  have hball (ρ : ℝ) (hρ : 0 < ρ) (a b : X) :
      b ∈ (letI := g.dynamicalPseudoMetricSpace t
           Dynamics.dynEntourage (id : X → X) {p | dist p.1 p.2 < ρ} 1).ball a ↔
        b ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < ρ} t).ball a := by
    simp only [Dynamics.dynEntourage_one, SetRel.mem_ball, mem_ofPred_eq,
      g.dist_dynamicalPseudoMetricSpace, abs_of_nonneg ht,
      g.mem_flowBowenEntourage_iff_dynamicalDistance_lt hρ]
  let := g.dynamicalPseudoMetricSpace t
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ :=
    TauCeti.exists_measurable_label_ball_dynEntourage (T := (id : X → X)) continuous_id hr 1
  exact ⟨N, x, ℓ, hℓ, fun i b hb ↦ hsub i ((hball r hr (x i) b).2 hb),
    fun y ↦ (hball (2 * r) (by positivity) (x (ℓ y)) y).1 (hmem y)⟩

/-- Two points with the same label, for a label whose fibers lie in the flow Bowen balls
`B_t(x i, 2 * r)`, have dynamical distance less than `4 * r` over `[0, t]`. -/
theorem dynamicalDistance_lt_of_label_eq {X : Type*} [PseudoMetricSpace X] {g : Flow ℝ X}
    {r t : ℝ} (hr : 0 < r) {ι : Type*} {x : ι → X} {ℓ : X → ι}
    (hmem : ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} t).ball (x (ℓ y)))
    {y z : X} (hyz : ℓ y = ℓ z) : g.dynamicalDistance t y z < 4 * r := by
  have hy := (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt (by positivity : 0 < 2 * r)).1
    (SetRel.mem_ball.1 (hmem y))
  have hz := (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt (by positivity : 0 < 2 * r)).1
    (SetRel.mem_ball.1 (hmem z))
  rw [hyz] at hy
  rw [g.dynamicalDistance_comm t z (x (ℓ z))] at hz
  linarith [g.dynamicalDistance_triangle t y (x (ℓ z)) z]

/-- **Adapted-label atoms inside a flow-thickened open set.** Let `K` and `K_t` be compact sets
with `g(K_t × K) ⊆ U` for an open set `U`, and suppose the two-sided Bowen balls of radius
`4 * r` lie in orbit segments over `K_t`. Then for some `m : ℕ`, whenever `2 * m ≤ T` and a
label's fibers lie in flow Bowen balls of radius `2 * r` over `[0, T]`, any point sharing its
label with a point of `g m ⁻¹' K` lies in `g m ⁻¹' U`. -/
theorem exists_apply_mem_of_label_eq {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    {g : Flow ℝ X} {K U : Set X} {K_t : Set ℝ} {r : ℝ}
    (hK : IsCompact K) (hKt : IsCompact K_t) (hU : IsOpen U)
    (hKU : (fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K) ⊆ U)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t) :
    ∃ m : ℕ, ∀ {T : ℝ}, 2 * (m : ℝ) ≤ T → ∀ {ι : Type*} {x : ι → X} {ℓ : X → ι},
      (∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} T).ball (x (ℓ y))) →
        ∀ y z, ℓ y = ℓ z → g m z ∈ K → g m y ∈ U := by
  have hS : IsCompact ((fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K)) :=
    (hKt.prod hK).image g.cont'
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := g.exists_forall_exists_mem_dist_lt_of_twoSidedBowenBall_subset hsub_exp hρ
  refine ⟨m, fun {T} hT {ι x ℓ} hmem y z hyz hz ↦ ?_⟩
  have hr : 0 < r := by
    have h0 := g.mem_ball_flowBowenEntourage_dist_lt.1 (hmem y) 0 ⟨le_rfl, by linarith⟩
    linarith [dist_nonneg (x := g 0 y) (y := g 0 (x (ℓ y)))]
  have hdist := g.dynamicalDistance_lt_of_label_eq hr hmem hyz
  obtain ⟨u, hu, huy⟩ := hm (g m z) (g m y) fun t ht ↦ by
    have ht' : t + m ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← g.map_add, ← g.map_add, dist_comm]
    exact (g.dist_apply_le_dynamicalDistance ht' y z).trans hdist.le
  exact hρU (Metric.mem_thickening_iff.2
    ⟨g u (g m z), ⟨(u, g m z), ⟨hu, hz⟩, rfl⟩, huy⟩)

end Flow
