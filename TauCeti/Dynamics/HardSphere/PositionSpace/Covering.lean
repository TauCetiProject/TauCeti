/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus

/-!
# The Euclidean cover of a flat position space

The cover `π : ℝ^d → X` of a flat position space is a covering map: its kernel is discrete, and `X`
is the quotient of `ℝ^d` by the translations in the kernel. The injectivity radius `ρ` measures how
evenly it covers. For `r ≤ ρ` the preimage of the ball `B(π a, r)` is the union of the balls
`B(a + k, r)`, `k ∈ ker π`, which are pairwise disjoint, and `π` maps each of them onto
`B(π a, r)`. As an image of `ℝ^d`, a flat position space is path connected.

For a lattice torus `ℝ^d / L` the kernel is `L`, so the projection is the quotient covering map for
translation by `L`, and the torus is path connected, in particular connected.

## Main results

* `TauCeti.HardSphere.FlatPositionSpace.isAddQuotientCoveringMap_cover` and
  `TauCeti.HardSphere.FlatPositionSpace.isCoveringMap_cover`: the cover is a covering map.
* `TauCeti.HardSphere.FlatPositionSpace.preimage_cover_eball` and
  `TauCeti.HardSphere.FlatPositionSpace.pairwise_disjoint_eball_add_ker`: balls of radius at most
  the injectivity radius are evenly covered by balls.
* `TauCeti.HardSphere.FlatPositionSpace.pathConnectedSpace_of_cover`: flat position spaces are path
  connected.
* `TauCeti.HardSphere.LatticeTorus.isAddQuotientCoveringMap_mk` and
  `TauCeti.HardSphere.LatticeTorus.isCoveringMap_mk`: the projection onto a lattice torus is a
  covering map.
* `TauCeti.HardSphere.LatticeTorus.instPathConnectedSpace`: lattice tori are path connected.
-/

public section

open Function Metric Set Topology
open scoped ENNReal Topology

namespace TauCeti.HardSphere

namespace FlatPositionSpace

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
  [MeasureTheory.MeasureSpace X] [BorelSpace X] [flat : FlatPositionSpace d X]

/-- The Euclidean cover of a flat position space is an open quotient map. -/
theorem isOpenQuotientMap_cover : IsOpenQuotientMap (cover (d := d) (X := X)) :=
  ⟨surjective_cover, lipschitzWith_cover.continuous, isOpenMap_cover⟩

/-- A vector of the kernel of the cover shorter than the injectivity radius is zero. -/
theorem eq_zero_of_mem_ker_cover {k : EuclideanSpace ℝ (Fin d)}
    (hk : k ∈ (cover (d := d) (X := X)).ker) (h : ‖k‖ₑ < radius d X) : k = 0 := by
  rw [← shortLift_cover (X := X) h, AddMonoidHom.mem_ker.mp hk, shortLift_zero]

/-- The kernel of the cover of a flat position space is discrete. -/
theorem isDiscrete_ker_cover :
    IsDiscrete ((cover (d := d) (X := X)).ker : Set (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_⟩
  convert (isOpen_eball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := radius d X)).preimage
    (continuous_subtypeVal (p := (· ∈ (cover (d := d) (X := X)).ker)))
  ext k
  rw [mem_singleton_iff, mem_preimage, mem_eball, eDist_eq_eNorm_sub, sub_zero]
  refine ⟨?_, fun hk ↦ Subtype.ext (eq_zero_of_mem_ker_cover k.property hk)⟩
  rintro rfl
  simpa using radius_pos (d := d) (X := X)

/-- **The Euclidean cover of a flat position space is a covering map**, the quotient by the
translations in its kernel. -/
theorem isAddQuotientCoveringMap_cover :
    IsAddQuotientCoveringMap (cover (d := d) (X := X)) (cover (d := d) (X := X)).ker :=
  isOpenQuotientMap_cover.isQuotientMap.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    isDiscrete_ker_cover

/-- **The Euclidean cover of a flat position space is a covering map.** -/
theorem isCoveringMap_cover : IsCoveringMap (cover (d := d) (X := X)) :=
  isAddQuotientCoveringMap_cover.isCoveringMap

/-- For `r` at most the injectivity radius, the preimage of the ball of radius `r` about `π a` is
the union of the balls of radius `r` about the lifts `a + k` of `π a`. These balls are pairwise
disjoint (`TauCeti.HardSphere.FlatPositionSpace.pairwise_disjoint_eball_add_ker`). -/
theorem preimage_cover_eball (a : EuclideanSpace ℝ (Fin d)) {r : ℝ≥0∞} (hr : r ≤ radius d X) :
    cover (X := X) ⁻¹' eball (cover a) r =
      ⋃ k : (cover (d := d) (X := X)).ker, eball (a + k) r := by
  ext b
  simp only [mem_preimage, mem_iUnion]
  constructor
  · intro hb
    rw [← image_eball_cover a hr] at hb
    obtain ⟨c, hc, hcb⟩ := hb
    refine ⟨⟨b - c, by rw [AddMonoidHom.mem_ker, map_sub, hcb, sub_self]⟩, ?_⟩
    rw [mem_eball, eDist_eq_eNorm_sub] at hc ⊢
    rwa [show b - (a + (b - c)) = c - a by abel]
  · rintro ⟨k, hk⟩
    rw [← image_eball_cover a hr]
    refine ⟨b - k, ?_, by rw [map_sub, AddMonoidHom.mem_ker.mp k.property, sub_zero]⟩
    rw [mem_eball, eDist_eq_eNorm_sub] at hk ⊢
    rwa [show b - k - a = b - (a + k) by abel]

/-- For `r` at most the injectivity radius, the balls of radius `r` about the lifts `a + k` of a
position are pairwise disjoint. -/
theorem pairwise_disjoint_eball_add_ker (a : EuclideanSpace ℝ (Fin d)) {r : ℝ≥0∞}
    (hr : r ≤ radius d X) :
    Pairwise (Disjoint on fun k : (cover (d := d) (X := X)).ker ↦ eball (a + k) r) := by
  intro k l hkl
  refine disjoint_left.mpr fun b hbk hbl ↦ hkl (Subtype.ext ?_)
  have hmem {m : (cover (d := d) (X := X)).ker} (hm : b ∈ eball (a + m) r) :
      b - (a + m) ∈ {c | ENNReal.ofReal ‖c‖ < radius d X} := by
    rw [mem_eball, eDist_eq_eNorm_sub, ← ofReal_norm] at hm
    exact hm.trans_le hr
  have hmap (m : (cover (d := d) (X := X)).ker) :
      cover (X := X) (b - (a + (m : EuclideanSpace ℝ (Fin d)))) = cover b - cover a := by
    rw [map_sub, map_add, AddMonoidHom.mem_ker.mp m.property, add_zero]
  simpa using injOn_cover (hmem hbk) (hmem hbl) ((hmap k).trans (hmap l).symm)

include flat in
/-- A flat position space is path connected, as an image of Euclidean space. -/
theorem pathConnectedSpace_of_cover : PathConnectedSpace X :=
  (surjective_cover (d := d) (X := X)).pathConnectedSpace lipschitzWith_cover.continuous

end FlatPositionSpace

namespace LatticeTorus

variable {d : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin d)))

/-- **A lattice torus is path connected**, and in particular connected. -/
instance instPathConnectedSpace : PathConnectedSpace (LatticeTorus L) :=
  Surjective.pathConnectedSpace (f := mk L) (by rw [coe_mk]; exact QuotientAddGroup.mk_surjective)
    (continuous_mk L)

variable [DiscreteTopology L]

/-- **The projection of Euclidean space onto a lattice torus is a covering map**, the quotient by
the translations in the lattice. -/
theorem isAddQuotientCoveringMap_mk : IsAddQuotientCoveringMap (mk L) L.toAddSubgroup := by
  rw [coe_mk]
  exact L.toAddSubgroup.isAddQuotientCoveringMap_of_comm ⟨‹_›⟩

/-- **The projection of Euclidean space onto a lattice torus is a covering map.** -/
theorem isCoveringMap_mk : IsCoveringMap (mk L) :=
  (isAddQuotientCoveringMap_mk L).isCoveringMap

end LatticeTorus

end TauCeti.HardSphere
