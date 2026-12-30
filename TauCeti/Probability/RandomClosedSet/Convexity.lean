/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Hit
public import TauCeti.Geometry.Euclidean.IntegralGeometry.IntrinsicVolume
public import TauCeti.Probability.RandomClosedSet.Capacity
import Mathlib.MeasureTheory.Measure.Support

/-!
# Convexity of random closed sets from the capacity functional

In a proper real normed space, the capacity functional of a random closed set determines
whether it is almost surely convex.
The criterion is additivity on compact convex sets with convex union
(`TauCeti.RandomClosedSet.ae_convex_iff_capacity`).

For each such pair, additivity rules out hitting both sets but missing their intersection,
up to a null event. To handle all pairs simultaneously, work in the support of the law for
the Fell topology. A nonconvex closed set admits a pair hit in both interiors with the
intersection missed. These conditions persist on a Fell neighbourhood, which would therefore
have positive measure if the closed set belonged to the support.

## Reference

R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008,
Theorem 2.4.6 (a) ⇔ (c), pp. 41–42.
-/

public section

open MeasureTheory Set TopologicalSpace

attribute [local instance] TauCeti.fellMeasurableSpace

namespace TauCeti.RandomClosedSet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- For an almost surely convex random closed set, additivity of the capacity on two
compact sets requires only that their union be convex. -/
theorem capacity_union_add_inter_eq_of_ae_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]
    {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) (h : ∀ᵐ ω ∂P, Convex ℝ (Z ω : Set E))
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) (hKL : Convex ℝ (K ∪ L)) :
    capacity P Z (K ∪ L) + capacity P Z (K ∩ L) = capacity P Z K + capacity P Z L := by
  apply (capacity_union_add_inter_eq_iff hZ hK hL).mpr
  filter_upwards [h] with ω hω using
    hω.inter_inter_nonempty_of_convex_union hK.isClosed hL.isClosed hKL

/-- **Capacity criterion for almost sure convexity.** In a proper real normed space a random
closed set is almost surely convex exactly when its capacity functional is additive on compact
convex sets whose union is convex. -/
theorem ae_convex_iff_capacity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {Z : Ω → Closeds E} (hZ : AEMeasurable Z P) :
    (∀ᵐ ω ∂P, Convex ℝ (Z ω : Set E)) ↔ IsConvexValuation (capacity P Z) := by
  rw [isConvexValuation_def]
  constructor
  · exact fun h _ _ hK _ hL _ hKL ↦ capacity_union_add_inter_eq_of_ae_convex hZ h hK hL hKL
  · intro h
    let := fellTopology E
    have := secondCountableTopology_fell (X := E)
    have : BorelSpace (Closeds E) := ⟨fellMeasurableSpace_eq.1⟩
    apply ae_of_ae_map hZ (p := fun F ↦ Convex ℝ (F : Set E))
    filter_upwards [Measure.support_mem_ae] with F hF
    by_contra hn
    obtain ⟨K, L, hK, hcK, hL, hcL, hc, h₁, h₂, h₃⟩ :=
      F.isClosed.exists_isCompact_convex_of_not_convex hn
    let U := {G : Closeds E | ((G : Set E) ∩ interior K).Nonempty} ∩
      {G : Closeds E | ((G : Set E) ∩ interior L).Nonempty} ∩
      {G : Closeds E | Disjoint (G : Set E) (K ∩ L)}
    have ho : IsOpen U :=
      ((isOpen_fell_setOf_inter_nonempty isOpen_interior).inter
        (isOpen_fell_setOf_inter_nonempty isOpen_interior)).inter
          (isOpen_fell_setOf_disjoint (hK.inter hL))
    have hp := (Measure.mem_support_iff_forall F).mp hF U (ho.mem_nhds ⟨⟨h₁, h₂⟩, h₃⟩)
    rw [Measure.map_apply_of_aemeasurable hZ ho.measurableSet] at hp
    apply hp.ne'
    have ha := (capacity_union_add_inter_eq_iff hZ hK hL).mp (h K L hK hcK hL hcL hc)
    refine measure_mono_null ?_ (ae_iff.mp ha)
    rintro ω ⟨⟨hx, hy⟩, hd⟩ hh
    exact (not_disjoint_iff_nonempty_inter.mpr (hh
      (hx.mono (inter_subset_inter_right _ interior_subset))
      (hy.mono (inter_subset_inter_right _ interior_subset)))) hd

end TauCeti.RandomClosedSet
