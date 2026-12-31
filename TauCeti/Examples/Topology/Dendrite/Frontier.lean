/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Dendrite.Basic
public import TauCeti.Topology.MengerOrder.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.Dendrite.Frontier
import TauCeti.Topology.JordanCurve.Separation

/-!
# Closures of disjoint connected sets, and frontiers, in dendrites and in the circle

* In a dendrite, the closure of a preconnected set has at most one point in a preconnected set
  disjoint from it.
* In the circle, a half-circle without its ends and the complementary closed half-circle are
  disjoint and connected. The closure of the first meets the second in two points.
* The *infinite star* consists of a centre and infinitely many arms, segments that have only the
  centre in common and shrink to it. It is a dendrite. So the centre has arbitrarily small connected
  open neighbourhoods with finite frontier. But the number of points of these frontiers tends to
  infinity as the neighbourhoods shrink, so the centre has order at most `n` for no `n`.
-/

public section

open Function Set Topology

namespace TauCeti.Examples.Dendrite

/-- In a dendrite, the closure of a preconnected set has at most one point in a preconnected set
disjoint from it. -/
example {X : Type*} [TopologicalSpace X] [DendriteSpace X] {s t : Set X} (hs : IsPreconnected s)
    (ht : IsPreconnected t) (hst : Disjoint s t) : (closure s ∩ t).Subsingleton :=
  (hs.subsingleton_closure_inter_closure ht (hst.inter_eq ▸ finite_empty)).anti
    (inter_subset_inter_right _ subset_closure)

/-- In the circle, a half-circle without its ends `1` and `-1` and the complementary closed
half-circle are disjoint connected sets, and the closure of the first meets the second in two
points. -/
example : ∃ s t : Set Circle, IsConnected s ∧ IsConnected t ∧ Disjoint s t ∧ s ∪ t = univ ∧
    closure s ∩ t = {1, -1} := by
  obtain ⟨σ, τ, hσ, hτ, hu, hi⟩ := (isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩
    ).exists_isArcBetween (mem_univ 1) (mem_univ (-1))
      (Circle.neg_ne_self 1).symm
  refine ⟨σ \ {1, -1}, τ, hσ.isConnected_sdiff, hτ.isConnected, ?_, ?_,
    by rw [hσ.closure_sdiff, hi]⟩
  · rw [← hi, sdiff_self_inter]
    exact disjoint_sdiff_left
  · rw [← hi, sdiff_self_inter, sdiff_union_self, hu]

/-! ### The infinite star -/

/-- The arm with index `n` of the infinite star: the segment from `0` to the `n`-th unit vector. -/
def arm (n : ℕ) : Set (ℕ → ℝ) := segment ℝ 0 (Pi.single n 1)

/-- The infinite star: the union of the segments from `0` to the unit vectors, in the product of
countably many real lines. The unit vectors converge to `0` in the topology of the product. -/
def infiniteStar : Set (ℕ → ℝ) := ⋃ n, arm n

theorem mem_arm_iff {f : ℕ → ℝ} {n : ℕ} : f ∈ arm n ↔ f n ∈ Icc 0 1 ∧ ∀ m ≠ n, f m = 0 := by
  rw [arm, segment_eq_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, fun m hm ↦ by simp [hm]⟩
  · rintro ⟨hn, hm⟩
    refine ⟨f n, hn, funext fun m ↦ ?_⟩
    obtain rfl | hmn := eq_or_ne m n
    · simp
    · simp [hmn, hm m hmn]

theorem mem_infiniteStar_iff {f : ℕ → ℝ} : f ∈ infiniteStar ↔ ∃ n, f ∈ arm n := mem_iUnion

theorem arm_subset (n : ℕ) : arm n ⊆ infiniteStar := subset_iUnion arm n

theorem convex_arm (n : ℕ) : Convex ℝ (arm n) := convex_segment _ _

theorem zero_mem_arm (n : ℕ) : 0 ∈ arm n := left_mem_segment ℝ _ _

theorem single_mem_arm (n : ℕ) : Pi.single n 1 ∈ arm n := right_mem_segment ℝ _ _

theorem mem_arm_of_ne_zero {f : ℕ → ℝ} (hf : f ∈ infiniteStar) {n : ℕ} (hn : f n ≠ 0) :
    f ∈ arm n := by
  obtain ⟨m, hm⟩ := mem_infiniteStar_iff.1 hf
  obtain rfl | hnm := eq_or_ne n m
  · exact hm
  · exact absurd ((mem_arm_iff.1 hm).2 n hnm) hn

/-- The infinite star is compact. -/
theorem isCompact_infiniteStar : IsCompact infiniteStar := by
  -- The unit vectors converge to `0`, so together with `0` they form a compact set.
  have h : Filter.Tendsto (fun n ↦ (Pi.single n 1 : ℕ → ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun m ↦ tendsto_const_nhds.congr' <|
      (Filter.eventually_gt_atTop m).mono fun n hn ↦ by simp [ne_of_lt hn]
  have hs : infiniteStar =
      ⋃ x ∈ insert 0 (range fun n ↦ (Pi.single n 1 : ℕ → ℝ)), segment ℝ 0 x := by
    rw [biUnion_insert, segment_same, biUnion_range]
    exact (union_eq_right.2 (singleton_subset_iff.2 (arm_subset 0 (zero_mem_arm 0)))).symm
  exact hs ▸ h.isCompact_insert_range.biUnion_segment (𝕜 := ℝ) 0

/-- The infinite star is star-convex about its centre. -/
theorem starConvex_infiniteStar : StarConvex ℝ 0 infiniteStar :=
  starConvex_iUnion fun n ↦ (convex_arm n).starConvex (zero_mem_arm n)

/-- The infinite star is locally connected. -/
theorem locallyConnectedSpace_infiniteStar : LocallyConnectedSpace infiniteStar := by
  refine locallyConnectedSpace_subtype_iff_nhdsWithin.2 fun f hf u hu ↦ ?_
  obtain ⟨v, hv, hvu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hu
  by_cases hf0 : f = 0
  · -- The part of the star in a convex neighbourhood of `0` is star-convex.
    subst hf0
    obtain ⟨c, ⟨hc, hcc⟩, hcv⟩ := (LocallyConvexSpace.convex_basis_zero ℝ (ℕ → ℝ)).mem_iff.1 hv
    have h0 := mem_of_mem_nhds hc
    exact ⟨infiniteStar ∩ c, inter_mem_nhdsWithin _ hc,
      fun g hg ↦ ⟨hg.1, hvu ⟨hcv hg.2, hg.1⟩⟩,
      ((starConvex_infiniteStar.inter (hcc.starConvex h0)).isPathConnected
        ⟨hf, h0⟩).isConnected.isPreconnected⟩
  · -- The part of the star in a small convex neighbourhood of any other point lies in one arm.
    obtain ⟨n, hn⟩ := ne_iff.1 hf0
    obtain ⟨c, ⟨hc, hcc⟩, hcv⟩ := (LocallyConvexSpace.convex_basis (𝕜 := ℝ) f).mem_iff.1
      (Filter.inter_mem hv ((continuous_apply n).continuousAt.eventually_ne hn))
    have h : infiniteStar ∩ c = arm n ∩ c :=
      inter_congr_right (fun _ hg ↦ arm_subset n hg.1) fun _ hg ↦
        mem_arm_of_ne_zero hg.1 (hcv hg.2).2
    exact ⟨infiniteStar ∩ c, inter_mem_nhdsWithin _ hc,
      fun g hg ↦ ⟨hg.1, hvu ⟨(hcv hg.2).1, hg.1⟩⟩, h ▸ ((convex_arm n).inter hcc).isPreconnected⟩

/-- The infinite star is a dendrite. -/
instance : DendriteSpace infiniteStar where
  toCompactSpace := isCompact_iff_compactSpace.1 isCompact_infiniteStar
  toConnectedSpace := isConnected_iff_connectedSpace.1
    (starConvex_infiniteStar.isPathConnected (arm_subset 0 (zero_mem_arm 0))).isConnected
  toLocallyConnectedSpace := locallyConnectedSpace_infiniteStar
  not_isJordanCurve C hC := by
    have he (n : ℕ) : Continuous fun f : infiniteStar ↦ (f : ℕ → ℝ) n :=
      (continuous_apply n).comp continuous_subtypeVal
    let o : infiniteStar := ⟨0, arm_subset 0 (zero_mem_arm 0)⟩
    -- Without the centre, `C` is connected, so it lies in one arm.
    have hc := (hC.isPathConnected_sdiff_singleton o).isConnected
    have hne {f : infiniteStar} (hf : f ≠ o) : ∃ n, (f : ℕ → ℝ) n ≠ 0 :=
      Function.ne_iff.1 fun h ↦ hf (Subtype.ext h)
    obtain ⟨f, hfC, hf⟩ := hc.nonempty
    obtain ⟨n, hn⟩ := hne hf
    have hsub : C \ {o} ⊆ {g | (g : ℕ → ℝ) n ≠ 0} := by
      refine hc.isPreconnected.subset_of_subset_iUnion
        (u := fun m ↦ {g : infiniteStar | (g : ℕ → ℝ) m ≠ 0})
        (fun m ↦ isOpen_ne_fun (he m) continuous_const) (fun m k hmk ↦ ?_)
        (fun g hg ↦ mem_iUnion.2 (hne hg.2)) ⟨f, ⟨hfC, hf⟩, hn⟩
      exact disjoint_left.2 fun g hm hk ↦
        hm ((mem_arm_iff.1 (mem_arm_of_ne_zero g.property hk)).2 m hmk)
    have harm : ∀ g ∈ C, (g : ℕ → ℝ) ∈ arm n := fun g hg ↦ by
      by_cases hg0 : g = o
      · exact hg0 ▸ zero_mem_arm n
      · exact mem_arm_of_ne_zero g.property (hsub ⟨hg, hg0⟩)
    -- The `n`-th coordinate embeds this arm in the real line, which contains no Jordan curve.
    refine not_isJordanCurve_of_linearOrder _ (hC.image (he n).continuousOn fun g hg k hk h ↦ ?_)
    refine Subtype.ext (funext fun m ↦ ?_)
    obtain rfl | hmn := eq_or_ne m n
    · exact h
    · rw [(mem_arm_iff.1 (harm g hg)).2 m hmn, (mem_arm_iff.1 (harm k hk)).2 m hmn]

/-- The centre of the infinite star has order at most `n` for no `n`. -/
theorem not_hasMengerOrderLE_of_eq_zero {x : infiniteStar} (hx : (x : ℕ → ℝ) = 0) (n : ℕ) :
    ¬ HasMengerOrderLE x n := by
  intro h
  have hcard := h.enatCard_le (c := fun i ↦ ((↑) ⁻¹' arm i : Set infiniteStar))
    (fun i ↦ IsInducing.subtypeVal.isPreconnected_image.1
      (by simpa [inter_eq_right.2 (arm_subset i)] using (convex_arm i).isPreconnected))
    (fun i ↦ subset_closure (by simpa [hx] using zero_mem_arm i))
    (fun i ↦ ⟨⟨Pi.single i 1, arm_subset i (single_mem_arm i)⟩,
      mem_preimage.2 (single_mem_arm i), fun h ↦ ?_⟩) (fun i j hij g hg ↦ ?_)
  · simp at hcard
  · simpa [hx] using congrFun (congrArg Subtype.val h) i
  · refine Subtype.ext (hx ▸ funext fun m ↦ ?_)
    obtain rfl | hmi := eq_or_ne m i
    · exact (mem_arm_iff.1 hg.2).2 m hij
    · exact (mem_arm_iff.1 hg.1).2 m hmi

/-- In the infinite star, the centre has arbitrarily small connected open neighbourhoods with finite
frontier, and the number of points of the frontiers of its open neighbourhoods tends to infinity as
these shrink. -/
example {x : infiniteStar} (hx : (x : ℕ → ℝ) = 0) :
    (∀ w ∈ 𝓝 x, ∃ v ⊆ w, IsOpen v ∧ IsConnected v ∧ x ∈ v ∧ (frontier v).Finite) ∧
      ∀ n : ℕ, ∃ w ∈ 𝓝 x, ∀ v ⊆ w, IsOpen v → x ∈ v → n < (frontier v).encard := by
  refine ⟨fun w hw ↦ DendriteSpace.exists_isOpen_isConnected_finite_frontier hw, fun n ↦ ?_⟩
  simpa [hasMengerOrderLE_iff] using not_hasMengerOrderLE_of_eq_zero hx n

end TauCeti.Examples.Dendrite
