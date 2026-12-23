/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.LocallyClosed
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Dimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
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

* `TauCeti.SchemeAction.range_stabilizer_incl`: the points of the stabilizer of `x` are the points
  that the orbit morphism sends to `x`.
* `TauCeti.SchemeAction.left_apply_mem_range_stabilizer_incl_iff`: a rational point of `G` lies in
  the stabilizer of `x` exactly when it fixes `x`.
* `TauCeti.SchemeAction.range_stabilizer_incl_subset_iff`: inclusions of stabilizers are tested on
  rational points.
* `TauCeti.SchemeAction.topologicalKrullDim_orbit_le_of_forall_smul_eq`: the comparison of
  dimensions.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 1, §1.e and Chapter 7, §7.a.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Topology

namespace TauCeti.SchemeAction

universe u

/-- The points of the stabilizer of `x` are the points of `G` that the orbit morphism sends to the
image of `x`. -/
theorem range_stabilizer_incl {S : Scheme.{u}} (G : Over S) {X : Over S} [GrpObj G] [ModObj G X]
    (x : 𝟙_ (Over S) ⟶ X) :
    Set.range (stabilizer.incl G x).left = (orbitMap G x).left ⁻¹' Set.range x.left := by
  have h : IsPullback (stabilizer.incl G x).left (toUnit (stabilizer G x)).left
      (orbitMap G x).left x.left := (orbitFiber.isPullback G x x).map (Over.forget S)
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    h.isoPullback.hom.surjective.range_comp, Scheme.Pullback.range_fst]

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

/-- The stabilizer of a rational point is closed. -/
theorem isClosed_range_stabilizer_incl (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    IsClosed (Set.range (stabilizer.incl G x).left) := by
  rw [range_stabilizer_incl]
  refine IsClosed.preimage (orbitMap G x).left.continuous ?_
  have h : Set.range x.left = {x.left (IsLocalRing.closedPoint k)} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact congrArg _ (Subsingleton.elim (α := Spec (.of k)) _ _)
  exact h ▸ TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (Over.w x)

/-- The dimension of an orbit and the dimension of the closed subset that underlies the stabilizer
add up to the dimension of the group. -/
theorem topologicalKrullDim_orbit_add_range_stabilizer_incl [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) :
    topologicalKrullDim (orbit G x) + topologicalKrullDim (Set.range (stabilizer.incl G x).left) =
      topologicalKrullDim G.left := by
  have : IsImmersion (x.left ≫ X.hom) := by
    rw [Over.w x]
    exact inferInstanceAs (IsImmersion (𝟙 _))
  have : IsImmersion x.left := .of_comp x.left X.hom
  have : IsImmersion (stabilizer.incl G x).left :=
    MorphismProperty.of_isPullback
      ((orbitFiber.isPullback G x x).map (Over.forget (Spec (.of k)))).flip this
  rw [← range_orbitι, TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    TauCeti.AlgebraicGeometry.topologicalKrullDim_range_of_isPreimmersion,
    topologicalKrullDim_orbitScheme_add_stabilizer]

/-- A point with a smaller stabilizer has a larger orbit. The two points can lie on different
schemes. -/
theorem topologicalKrullDim_orbit_le_of_stabilizer_le [LocallyOfFiniteType G.hom]
    [CompactSpace G.left] [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : topologicalKrullDim (Set.range (stabilizer.incl G x).left) ≤
      topologicalKrullDim (Set.range (stabilizer.incl G y).left)) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) := by
  have hx := topologicalKrullDim_orbit_add_range_stabilizer_incl G x
  have hy := topologicalKrullDim_orbit_add_range_stabilizer_incl G y
  -- The stabilizer has finite dimension, so it cancels in the two sums.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim (Set.range (stabilizer.incl G x).left) = n := by
    have ht : topologicalKrullDim (Set.range (stabilizer.incl G x).left) ≠ ⊤ := fun h' ↦
      TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType G.hom <|
        top_le_iff.mp (h' ▸ IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le)
    have h0 : 0 ≤ topologicalKrullDim (Set.range (stabilizer.incl G x).left) :=
      topologicalKrullDim_nonneg_iff.mpr
        ⟨⟨(1 : 𝟙_ (Over (Spec (.of k))) ⟶ G).left (IsLocalRing.closedPoint k),
        (left_apply_mem_range_stabilizer_incl_iff G x 1 _).mpr (one_smul _ x)⟩⟩
    generalize topologicalKrullDim (Set.range (stabilizer.incl G x).left) = d at ht h0
    induction d using WithBot.recBotCoe with
    | bot => simp at h0
    | coe d =>
      obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp fun h ↦ ht (congrArg WithBot.some h)
      exact ⟨n, rfl⟩
  rw [← ENat.WithBot.add_le_add_natCast_right_iff (c := n), ← hn, hx, ← hy]
  exact add_le_add_right h _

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
  -- The group is a Jacobson space, so the closed points are dense in the stabilizer of `x`.
  have : JacobsonSpace G.left := LocallyOfFiniteType.jacobsonSpace G.hom
  rw [← (isClosed_range_stabilizer_incl G x).closure_eq,
    ← JacobsonSpace.closure_inter_closedPoints_eq_closure
      (isClosed_range_stabilizer_incl G x).isLocallyClosed,
    (isClosed_range_stabilizer_incl G y).closure_subset_iff]
  rintro c ⟨hc, hc'⟩
  obtain ⟨g, rfl⟩ : ∃ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g.left (IsLocalRing.closedPoint k) = c :=
    ⟨_, TauCeti.RationalPoint.pointOfClosedPoint_apply (A := G) c (mem_closedPoints_iff.mp hc') _⟩
  exact (left_apply_mem_range_stabilizer_incl_iff G y g _).mpr
    (h g ((left_apply_mem_range_stabilizer_incl_iff G x g _).mp hc))

/-- If each rational point of `G` that fixes `x` also fixes `y`, then the orbit of `y` has at most
the dimension of the orbit of `x`. -/
theorem topologicalKrullDim_orbit_le_of_forall_smul_eq [CompactSpace G.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] [LocallyOfFiniteType Y.hom]
    [CompactSpace Y.left] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (y : 𝟙_ (Over (Spec (.of k))) ⟶ Y)
    (h : ∀ g : 𝟙_ (Over (Spec (.of k))) ⟶ G, g • x = x → g • y = y) :
    topologicalKrullDim (orbit G y) ≤ topologicalKrullDim (orbit G x) :=
  topologicalKrullDim_orbit_le_of_stabilizer_le G x y (IsEmbedding.inclusion
    ((range_stabilizer_incl_subset_iff G x y).mpr h)).isInducing.topologicalKrullDim_le

end AlgClosed

end TauCeti.SchemeAction
