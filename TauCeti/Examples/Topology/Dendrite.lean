/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Connected
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.Connected.Prod
import TauCeti.Topology.Dendrite.ContinuousImage
import TauCeti.Topology.Dendrite.Separation
import TauCeti.Topology.Dendrite.Subspace
import TauCeti.Topology.Path.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Examples of dendrites

* The space with one point is a dendrite, and the empty space is not.
* The unit interval is a dendrite, so exactly one arc joins its ends.
* The circle is not a dendrite, since it is a simple closed curve itself.
* In the unit interval, the points that separate two distinct points `x` and `y`, together with `x`
  and `y`, form the closed interval between them, which is the arc from `x` to `y`.
* No point of the circle separates two others. So an arc in the circle has more points than its ends
  and the points that separate them: the description of the arcs of a dendrite fails in the circle.
* The circle is a continuous image of the unit interval, and an indiscrete space with two points is
  one under a map with preconnected fibres. So in the theorem on monotone images of dendrites
  neither the assumption on the fibres nor the Hausdorff property of the image can be dropped.
* Two connected subsets of a dendrite can be disjoint, so their intersection is preconnected and
  need not be connected. In the circle, two connected sets can meet in exactly two points.
* A closed connected subset of a dendrite is unicoherent.
* The square `[0, 1]²` contains a comb, a closed connected set that is not locally connected. So
  connected subsets of the square need not be locally connected, and the square is not a dendrite.
-/

public section

open Filter Function Set Topology

namespace TauCeti.Examples.Dendrite

example : DendriteSpace PUnit := inferInstance

example : ¬ DendriteSpace PEmpty := fun _ ↦ IsEmpty.false (Classical.arbitrary PEmpty)

example : ∃! σ : Set unitInterval, IsArcBetween 0 1 σ :=
  DendriteSpace.existsUnique_isArcBetween_iff.2 zero_ne_one

example : ¬ DendriteSpace Circle := fun _ ↦
  DendriteSpace.not_isJordanCurve univ (isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩)

/-- The unit interval contains the arc `[x, y]` between any two distinct points. -/
example {x y : unitInterval} (hxy : x ≠ y) :
    {z | z = x ∨ z = y ∨ ({z} : Set unitInterval).Separates x y} = uIcc x y := by
  have h := isArcBetween_range (Path.injective_subpath (γ := Path.id) injective_id hxy)
  rw [Path.range_subpath] at h
  simpa using h.eq_setOf_separates.symm

/-- No point of the circle separates two others, so an arc in the circle has more points than its
ends and the points that separate them. -/
example {x y : Circle} {σ : Set Circle} (hσ : IsArcBetween x y σ) :
    (∀ z, ¬ ({z} : Set Circle).Separates x y) ∧
      σ ≠ {z | z = x ∨ z = y ∨ ({z} : Set Circle).Separates x y} := by
  have hsep (z : Circle) : ¬ ({z} : Set Circle).Separates x y := fun h ↦
    not_isPreconnected_compl_iff_exists_separates.2 ⟨x, y, h⟩
      (Circle.isPathConnected_compl_singleton z).isConnected.isPreconnected
  refine ⟨hsep, fun h ↦ hσ.infinite ?_⟩
  simp only [hsep, or_false] at h
  exact h ▸ toFinite {x, y}

/-- The map `t ↦ exp (2πit)` from the unit interval onto the circle is continuous. Its image is not
a dendrite, so its fibres are not all preconnected. -/
example : Continuous unitToCircle ∧ Surjective unitToCircle ∧
    ¬ ∀ z, IsPreconnected (unitToCircle ⁻¹' {z}) :=
  ⟨unitToCircle.continuous, unitToCircle_surjective, fun h ↦
    (unitToCircle.continuous.dendriteSpace unitToCircle_surjective h).not_isJordanCurve univ
      (isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩)⟩

/-- The map from the unit interval with fibres `{0}` and `(0, 1]` onto the indiscrete space with two
points is continuous and has preconnected fibres, but its image is not a dendrite. -/
example : ∃ (_ : TopologicalSpace Bool) (f : unitInterval → Bool), IndiscreteTopology Bool ∧
    Continuous f ∧ Surjective f ∧ (∀ y, IsPreconnected (f ⁻¹' {y})) ∧ ¬ DendriteSpace Bool := by
  refine ⟨⊤, fun t ↦ decide (t = 0), inferInstance, continuous_top, ?_, ?_, fun h ↦ ?_⟩
  · exact Bool.forall_bool.2 ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  · refine Bool.forall_bool.2 ⟨?_, ?_⟩
    · convert isPreconnected_Ioi (a := (0 : unitInterval)) using 1
      ext t
      simp [unitInterval.pos_iff_ne_zero]
    · convert isPreconnected_singleton (x := (0 : unitInterval)) using 1
      ext t
      simp
  · let _ : TopologicalSpace Bool := ⊤
    exact not_subsingleton Bool (subsingleton_iff_indiscreteTopology.2 inferInstance)

/-- The intersection of two connected subsets of a dendrite can be empty. -/
example : ∃ s t : Set unitInterval, IsConnected s ∧ IsConnected t ∧ ¬ IsConnected (s ∩ t) :=
  ⟨{0}, {1}, isConnected_singleton, isConnected_singleton, fun h ↦ by simpa using h.nonempty⟩

/-- In the circle, the two closed half-circles between `1` and `-1` are connected and meet in these
two points only, so their intersection is not preconnected. -/
example : ∃ s t : Set Circle, IsConnected s ∧ IsConnected t ∧ s ∩ t = {1, -1} ∧
    ¬ IsPreconnected (s ∩ t) := by
  have h : (1 : Circle) ≠ -1 := (Circle.neg_ne_self 1).symm
  refine ⟨_, _, isConnected_range (Circle.path 1 (-1)).continuous,
    isConnected_range (Circle.path (-1) 1).continuous, Circle.range_path_inter_range_path h, ?_⟩
  rw [Circle.range_path_inter_range_path h]
  exact fun hc ↦ hc.infinite_of_nontrivial (nontrivial_pair h) (toFinite _)

/-- Subcontinua of a dendrite are unicoherent. -/
example {X : Type*} [TopologicalSpace X] [DendriteSpace X] {k : Set X} (hk : IsClosed k)
    (hkc : IsConnected k) : UnicoherentSpace k :=
  have := hk.dendriteSpace hkc
  inferInstance

/-- The square contains a comb: a closed connected set that is not locally connected. -/
theorem exists_isClosed_isConnected_not_locallyConnectedSpace :
    ∃ s : Set (unitInterval × unitInterval),
      IsClosed s ∧ IsConnected s ∧ ¬ LocallyConnectedSpace s := by
  obtain ⟨u, -, hu, hu₀⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := unitInterval))
  -- the comb has the base `[0, 1] × {0}` and the vertical teeth over the points `0` and `u n`
  let K : Set unitInterval := insert 0 (range u)
  have hK : IsTotallyDisconnected K := ((countable_range u).insert 0).isTotallyDisconnected
  let s : Set (unitInterval × unitInterval) := K ×ˢ univ ∪ univ ×ˢ {0}
  refine ⟨s, (hu₀.isCompact_insert_range.isClosed.prod isClosed_univ).union
    (isClosed_univ.prod isClosed_singleton), ⟨⟨(0, 0), by simp [s]⟩, ?_⟩, fun _ ↦ ?_⟩
  · -- over each point the comb is the whole tooth or a point of the base
    refine isPreconnected_of_isPreconnected_preimage_prodMk_of_continuous (f := fun _ ↦ 0)
      continuous_const (fun x ↦ by simp [s]) fun x ↦ ?_
    by_cases hx : x ∈ K
    · simpa [s, hx] using isPreconnected_univ
    · simpa [s, hx] using isPreconnected_singleton
  · -- a connected neighbourhood of `(0, 1)` off the base lies in the tooth over `0`
    have hmem {x : unitInterval} (hx : x ∈ K) : (x, 1) ∈ s := Or.inl ⟨hx, mem_univ _⟩
    have hU : {p : s | 0 < p.val.snd} ∈ 𝓝 (⟨(0, 1), hmem (mem_insert _ _)⟩ : s) :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds zero_lt_one
    obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 ‹_› _ _ hU
    have hVK := hK _ (image_subset_iff.2 fun p hp ↦
      (p.property.resolve_right fun h ↦ (hVU hp).ne' h.right).left)
      (hVc.image (fun p : s ↦ p.val.fst) (by fun_prop))
    have hlim : Tendsto (fun n ↦ (⟨(u n, 1), hmem (mem_insert_of_mem _ (mem_range_self n))⟩ : s))
        atTop (𝓝 ⟨(0, 1), hmem (mem_insert _ _)⟩) :=
      tendsto_subtype_rng.2 (hu₀.prodMk_nhds tendsto_const_nhds)
    obtain ⟨n, hn⟩ := (hlim.eventually_mem hV).exists
    exact (hu n).left.ne' (hVK ⟨_, hn, rfl⟩ ⟨_, mem_of_mem_nhds hV, rfl⟩)

/-- The square is not a dendrite, since the comb in it is not one. -/
example : ¬ DendriteSpace (unitInterval × unitInterval) := fun _ ↦
  have ⟨_, _, hsc, hs⟩ := exists_isClosed_isConnected_not_locallyConnectedSpace
  hs hsc.isPreconnected.locallyConnectedSpace

end TauCeti.Examples.Dendrite
