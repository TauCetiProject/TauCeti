/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic

/-!
# Rational points of stabilizers and the dimension of orbits

Let a group scheme `G` of finite type over an algebraically closed field act on `X` and on `Y`, and
let `x` and `y` be rational points of `X` and `Y`. The stabilizer of `x` is a closed subset of `G`,
and its rational points determine it. So if each rational point of `G` that fixes `x` also fixes
`y`, then the stabilizer of `x` lies in the stabilizer of `y`, and the orbit of `y` has at most the
dimension of the orbit of `x`. The points `x` and `y` can lie on different schemes, and no
equivariant morphism between these schemes is necessary.

The stabilizer is not assumed to be reduced: only its underlying closed subset is used.

## Main declarations

* `TauCeti.SchemeAction.left_apply_mem_range_stabilizer_incl_iff`: a rational point of `G` lies in
  the stabilizer of `x` exactly when it fixes `x`.
* `TauCeti.SchemeAction.range_stabilizer_incl_subset_iff`: inclusions of stabilizers are tested on
  rational points.
* `TauCeti.SchemeAction.topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le`: over
  any field, a stabilizer of at most the same dimension gives an orbit of at least the same
  dimension.
* `TauCeti.SchemeAction.topologicalKrullDim_orbit_le_of_forall_smul_eq`: the same comparison with a
  test on rational points.
* `TauCeti.SchemeAction.topologicalKrullDim_orbit_comp_le`: over any field, an equivariant morphism
  does not increase the dimension of an orbit.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 1, §1.e and Chapter 7, §7.a.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Topology

namespace TauCeti.SchemeAction

universe u

section Field

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X Y : Over (Spec (.of k))} [GrpObj G]
  [ModObj G X] [ModObj G Y]

/-- A rational point of `G` lies in the stabilizer of the rational point `x` exactly when it
fixes `x`. -/
theorem left_apply_mem_range_stabilizer_incl_iff (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (a : (𝟙_ (Over (Spec (.of k)))).left) :
    g.left a ∈ Set.range (stabilizer.incl G x).left ↔ g • x = x := by
  rw [range_stabilizer_incl, Set.mem_preimage, ← Scheme.Hom.comp_apply, left_comp_orbitMap_left]
  refine ⟨fun ⟨b, hb⟩ ↦ Over.OverMorphism.ext ?_, fun h ↦ ⟨a, by rw [h]⟩⟩
  -- The unit object is the spectrum of the field `k`, so it has only one point.
  obtain rfl : b = a := Subsingleton.elim (α := Spec (.of k)) _ _
  simpa only [Category.id_comp] using
    (TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section (Over.w (g • x)) (Over.w x) (𝟙 _)
      b).mpr hb.symm

/-- A rational point is a closed immersion, so the inclusion of its stabilizer, which is a base
change of it, is a closed immersion too. -/
private theorem isClosedImmersion_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosedImmersion (stabilizer.incl G x).left := by
  have : IsClosedImmersion x.left :=
    isClosedImmersion_of_comp_eq_id (Y := Spec (.of k)) X.hom x.left (Over.w x)
  infer_instance

/-- The stabilizer of a rational point is closed. -/
theorem isClosed_range_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosed (Set.range (stabilizer.incl G x).left) :=
  have := isClosedImmersion_stabilizer_incl G x
  (stabilizer.incl G x).left.isClosedEmbedding.isClosed_range

variable [LocallyOfFiniteType G.hom] [CompactSpace G.left] [LocallyOfFiniteType X.hom]
  [CompactSpace X.left]

/-- The dimension of an orbit and the dimension of the closed subset that underlies the stabilizer
add up to the dimension of the group. -/
theorem topologicalKrullDim_orbit_add_range_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    topologicalKrullDim (orbit G x) + topologicalKrullDim (Set.range (stabilizer.incl G x).left) =
      topologicalKrullDim G.left := by
  have := isClosedImmersion_stabilizer_incl G x
  rw [← range_orbitι, TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    topologicalKrullDim_orbitScheme_add_stabilizer]

variable [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]

/-- If the stabilizer of `x` has at most the dimension of the stabilizer of `y`, then the orbit of
`y` has at most the dimension of the orbit of `x`. The two points can lie on different schemes. -/
theorem topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : topologicalKrullDim (Set.range (stabilizer.incl G x).left) ≤
      topologicalKrullDim (Set.range (stabilizer.incl G y).left)) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) := by
  have : Nonempty (Set.range (stabilizer.incl G x).left) :=
    ⟨⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ G).left (IsLocalRing.closedPoint k),
      (left_apply_mem_range_stabilizer_incl_iff G x 1 _).mpr (one_smul _ x)⟩⟩
  -- The stabilizer has finite dimension, so it cancels in the two sums.
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast (ne_top_of_le_ne_top
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType G.hom)
    (topologicalKrullDim_subspace_le G.left (Set.range (stabilizer.incl G x).left)))
  rw [← ENat.WithBot.add_le_add_natCast_right_iff (c := n), ← hn,
    topologicalKrullDim_orbit_add_range_stabilizer_incl G x,
    ← topologicalKrullDim_orbit_add_range_stabilizer_incl G y]
  exact add_le_add_right h _

/-- An equivariant morphism does not increase the dimension of an orbit. -/
theorem topologicalKrullDim_orbit_comp_le (p : Y ⟶ X) [IsModHom G p]
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    topologicalKrullDim (orbit G (y ≫ p)) ≤ topologicalKrullDim (orbit G y) := by
  refine topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le G y (y ≫ p)
    (IsEmbedding.inclusion ?_).isInducing.topologicalKrullDim_le
  rw [range_stabilizer_incl, range_stabilizer_incl, ← orbitMap_comp]
  rintro c ⟨b, hb⟩
  exact ⟨b, by simp only [Over.comp_left, Scheme.Hom.comp_apply, hb]⟩

end Field

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] (G : Over (Spec (.of k)))
  {X Y : Over (Spec (.of k))} [GrpObj G] [ModObj G X] [ModObj G Y] [LocallyOfFiniteType G.hom]

/-- The stabilizer of `x` lies in the stabilizer of `y` exactly when each rational point of `G`
that fixes `x` also fixes `y`. The two points can lie on different schemes. -/
theorem range_stabilizer_incl_subset_iff (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y) :
    Set.range (stabilizer.incl G x).left ⊆ Set.range (stabilizer.incl G y).left ↔
      ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = x → g • y = y := by
  refine ⟨fun h g hg ↦ (left_apply_mem_range_stabilizer_incl_iff G y g
    (IsLocalRing.closedPoint k)).mp (h ((left_apply_mem_range_stabilizer_incl_iff G x g _).mpr hg)),
    fun h ↦ ?_⟩
  have := isClosedImmersion_stabilizer_incl G x
  have := isClosedImmersion_stabilizer_incl G y
  refine ((stabilizer.incl G x).left.range_subset_range_iff_forall_rationalPoint G.hom
    (stabilizer.incl G y).left).mpr fun p hp hx ↦ ?_
  rw [Scheme.Hom.exists_comp_eq_iff_mem_range] at hx ⊢
  let g : 𝟙_ (Over (Spec (.of k))) ⟶ G := Over.homMk p hp
  exact (left_apply_mem_range_stabilizer_incl_iff G y g _).mpr
    (h g ((left_apply_mem_range_stabilizer_incl_iff G x g _).mp hx))

/-- If each rational point of `G` that fixes `x` also fixes `y`, then the orbit of `y` has at most
the dimension of the orbit of `x`. -/
theorem topologicalKrullDim_orbit_le_of_forall_smul_eq [CompactSpace G.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [LocallyOfFiniteType Y.hom]
    [CompactSpace Y.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = x → g • y = y) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) :=
  topologicalKrullDim_orbit_le_of_topologicalKrullDim_stabilizer_le G x y (IsEmbedding.inclusion
    ((range_stabilizer_incl_subset_iff G x y).mpr h)).isInducing.topologicalKrullDim_le

end AlgClosed

end TauCeti.SchemeAction
