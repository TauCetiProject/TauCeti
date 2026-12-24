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
* `TauCeti.SchemeAction.topologicalKrullDim_orbit_le_of_forall_smul_eq`: if each rational point that
  fixes `x` also fixes `y`, then the orbit of `y` has at most the dimension of the orbit of `x`.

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
  have := isClosedImmersion_section x
  infer_instance

/-- The stabilizer of a rational point is closed. -/
theorem isClosed_range_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosed (Set.range (stabilizer.incl G x).left) :=
  have := isClosedImmersion_stabilizer_incl G x
  (stabilizer.incl G x).left.isClosedEmbedding.isClosed_range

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
