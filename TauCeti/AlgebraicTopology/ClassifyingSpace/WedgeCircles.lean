/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Cellular
public import TauCeti.AlgebraicTopology.ClassifyingSpace.FirstHomology
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Uniqueness
public import TauCeti.AlgebraicTopology.EilenbergMacLane.OneDimensional
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectedUnion
import Mathlib.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.EilenbergMacLane.HomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# A wedge of circles is a classifying space of a free group

A wedge of circles indexed by `S` is a `K(F, 1)` for the free group `F = FreeGroup S`
(`TauCeti.WedgeSum.isEilenbergMacLaneSpaceOne_circle`), and it is a CW complex. By the uniqueness
of `K(G, 1)` spaces of CW type it is homotopy equivalent to Milnor's classifying space
`classifyingSpace (FreeGroup S)`, by a homotopy equivalence
`TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace S` which induces the identity of `F` under the
two identifications of fundamental groups: the loop around the `i`-th circle goes to the
generator `i` (`TauCeti.classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCircles_expLoop`).

The equivalence need not preserve the base point; the path
`TauCeti.wedgeCirclesClassifyingSpaceBasepointPath` from the image of the wedge point to the base
point of the classifying space supplies the change of base point.

The wedge of circles is also homotopy equivalent to the cellular model of the free group. For the
presentation of `FreeGroup S` with no relators the presentation complex is the wedge of circles
itself (`TauCeti.TwoCellAttachment.inclHomeomorphOfIsEmpty`), and since it is already aspherical,
the cells of dimension at least `3` which build the cellular classifying space out of it change
nothing up to homotopy. So the inclusion of the wedge of circles into
`cellularClassifyingSpace (∅ : Set (FreeGroup S))` is a homotopy equivalence
`TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace S`, which is pointed and induces the
quotient map `PresentedGroup.mk ∅` on fundamental groups
(`TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq_wedgeCircles`).

Through Milnor's model, the singular homology of the wedge of circles with coefficients in a
commutative ring `k` is the group homology of the free group with trivial coefficients `k`, in
every degree (`TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology`). Although the equivalence
need not be pointed, this is exactly the comparison
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` of the wedge, based at the wedge point and
with its fundamental group identified with the free group by the loops around the circles
(`TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology`). In
particular it sends the class of a loop to the class of the inverse of the element of the free
group the loop represents
(`TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology_hom_loopClass`), as for every such
comparison (`TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_loopClass`): it uses the
convention of the bar resolution, so its sign is opposite to that of the Hurewicz-normalised
degree-one identification below. The wedge has no cells of
dimension at least `2`, so its homology vanishes in those degrees
(`TauCeti.WedgeSum.isZero_singularHomology_circle`). Therefore so does the singular homology of
`classifyingSpace (FreeGroup S)`, with coefficients in any abelian category with exact coproducts
(`TauCeti.isZero_classifyingSpace_singularHomology_freeGroup`), and the group homology
`Hₙ(FreeGroup S, k)` for `n ≥ 2` (`TauCeti.isZero_groupHomology_freeGroup`). The same holds for
an infinite cyclic subgroup of any group (`TauCeti.isZero_groupHomology_res_zpowers`), and hence,
since every class of a directed union of subgroups comes from a member, for a group which is the
directed union of infinite cyclic subgroups (`TauCeti.isZero_groupHomology_of_directed_zpowers`).
In degree one, under `TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, which is
normalised by the Hurewicz theorem rather than by the bar resolution, the Hurewicz class of a loop
corresponds to the class of the element of the free group it represents, both in the
abelianization of the free group and in its first group homology
(`FundamentalGroup.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles`); in
particular the loop around the `i`-th circle corresponds to the generator `i`
(`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles_expLoop`). The
index set `S`, the coefficient ring `k` and the group `G` live in an arbitrary universe, except in
these degree-one comparisons with the integers, which are for `S : Type`.

## Main definitions

* `TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace`: the homotopy equivalence from the wedge of
  circles indexed by `S` to `classifyingSpace (FreeGroup S)`.
* `TauCeti.wedgeCirclesClassifyingSpaceBasepointPath`: the change of base point it requires.
* `TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace`: the inclusion of the wedge of
  circles into the cellular classifying space of the free presentation, as a homotopy
  equivalence.
* `TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology`: the isomorphism
  `Hₙ(⋁ S¹; k) ≅ Hₙ(FreeGroup S, k)`.

## Main results

* `TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology`: the
  isomorphism `Hₙ(⋁ S¹; k) ≅ Hₙ(FreeGroup S, k)` is the comparison of the `K(FreeGroup S, 1)`
  space `⋁ S¹` with the group homology of its fundamental group.
* `TauCeti.classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace`:
  the equivalence induces the identification of both fundamental groups with `FreeGroup S`.
* `TauCeti.classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCircles_expLoop`: it sends the loop
  around the `i`-th circle to the generator `i`.
* `TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq_wedgeCircles`: the inclusion
  of the wedge of circles into the cellular model induces the quotient map from the free group to
  the presented group without relators.
* `TauCeti.isZero_classifyingSpace_singularHomology_freeGroup`: the singular homology of the
  classifying space of a free group vanishes in every degree at least `2`.
* `TauCeti.isZero_groupHomology_freeGroup`: the group homology of a free group with trivial
  coefficients in a commutative ring vanishes in every degree at least `2`.
* `TauCeti.isZero_groupHomology_of_directed_zpowers`: so does that of a directed union of
  infinite cyclic subgroups.
* `TauCeti.classifyingSpaceFirstHomologyAddEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace`,
  `FundamentalGroup.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles`: on first
  homology, the equivalence sends the class of a loop to the class of the element of the free
  group it represents.
* `TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles_expLoop`: the loop
  around the `i`-th circle goes to the class of the generator `i` in `H₁(FreeGroup S, ℤ)`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 1.B, Theorem 1B.8.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Section II.4.
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430--436.
-/

public section

noncomputable section

open scoped ContinuousMap
open CategoryTheory Limits FundamentalGroup Set TauCeti.HurewiczOne

universe u

namespace TauCeti

open WedgeSum

variable (S : Type u)

private theorem exists_wedgeCirclesHomotopyEquivClassifyingSpace :
    ∃ (e : (WedgeSum fun _ : S ↦ (1 : Circle)) ≃ₕ classifyingSpace (FreeGroup S))
      (γ : Path (e.toFun (base _)) (classifyingSpaceBasepoint (FreeGroup S))),
      ∀ a, classifyingSpaceFundamentalGroupMulEquiv (FreeGroup S)
        (fundamentalGroupMulEquivOfPath γ (map e.toFun (base _) a)) =
          circleFundamentalGroupMulEquiv S a :=
  (isEilenbergMacLaneSpaceOne_circle S).isAspherical.exists_homotopyEquiv_classifyingSpace
    (circleFundamentalGroupMulEquiv S)

/-- **A wedge of circles is homotopy equivalent to Milnor's classifying space of the free group
on its circles.** The equivalence induces the identity of `FreeGroup S` under the identifications
of both fundamental groups, after the change of base point along
`TauCeti.wedgeCirclesClassifyingSpaceBasepointPath`. -/
def wedgeCirclesHomotopyEquivClassifyingSpace :
    (WedgeSum fun _ : S ↦ (1 : Circle)) ≃ₕ classifyingSpace (FreeGroup S) :=
  (exists_wedgeCirclesHomotopyEquivClassifyingSpace S).choose

/-- The path from the image of the wedge point under
`TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` to the base point of the classifying space,
along which it induces the identity of `FreeGroup S`. -/
def wedgeCirclesClassifyingSpaceBasepointPath :
    Path ((wedgeCirclesHomotopyEquivClassifyingSpace S).toFun (base _))
      (classifyingSpaceBasepoint (FreeGroup S)) :=
  (exists_wedgeCirclesHomotopyEquivClassifyingSpace S).choose_spec.choose

/-- The homotopy equivalence `TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` induces the
identity of `FreeGroup S` under the identification `TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`
of the fundamental group of the wedge of circles and the identification
`TauCeti.classifyingSpaceFundamentalGroupMulEquiv` of that of the classifying space. -/
theorem classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace
    (a : FundamentalGroup (WedgeSum fun _ : S ↦ (1 : Circle)) (base _)) :
    classifyingSpaceFundamentalGroupMulEquiv (FreeGroup S)
      (fundamentalGroupMulEquivOfPath (wedgeCirclesClassifyingSpaceBasepointPath S)
        (map (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun (base _) a)) =
      circleFundamentalGroupMulEquiv S a :=
  (exists_wedgeCirclesHomotopyEquivClassifyingSpace S).choose_spec.choose_spec a

/-- The homotopy equivalence `TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` sends the loop
going once around the `i`-th circle to the generator `i` of the free group, under the
identification `TauCeti.classifyingSpaceFundamentalGroupMulEquiv`. -/
theorem classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCircles_expLoop (i : S) :
    classifyingSpaceFundamentalGroupMulEquiv (FreeGroup S)
      (fundamentalGroupMulEquivOfPath (wedgeCirclesClassifyingSpaceBasepointPath S)
        (map (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun (base _)
          (mapOfEq (incl (fun _ : S ↦ (1 : Circle)) i) (incl_apply_self i)
            (fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))))) =
      FreeGroup.of i := by
  rw [classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace,
    circleFundamentalGroupMulEquiv_expLoop]

/-! ### The cellular model of a free group -/

/-- **The cellular classifying space of a free group is homotopy equivalent to a wedge of
circles.** For the presentation of `FreeGroup S` with generators `S` and no relators, the
presentation complex is the wedge of circles indexed by `S`
(`TauCeti.TwoCellAttachment.inclHomeomorphOfIsEmpty`), which is already aspherical, so the cells of
dimension at least `3` attached to it change nothing up to homotopy: the inclusion of the wedge of
circles into the cellular classifying space is a homotopy equivalence
(`TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace_apply`). -/
def wedgeCirclesHomotopyEquivCellularClassifyingSpace :
    (WedgeSum fun _ : S ↦ (1 : Circle)) ≃ₕ cellularClassifyingSpace (∅ : Set (FreeGroup S)) :=
  let e := TwoCellAttachment.inclHomeomorphOfIsEmpty
    fun r : (∅ : Set (FreeGroup S)) ↦ PresentationComplex.attachingLoop r.val
  e.toHomotopyEquiv.trans <| PresentationComplex.homotopyEquivCellularClassifyingSpace <|
    (isEilenbergMacLaneSpaceOne_circle S).isAspherical.of_homotopyEquiv e.toHomotopyEquiv _

/-- The homotopy equivalence `TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace` is the
inclusion of the wedge of circles, through the presentation complex. -/
@[simp]
theorem wedgeCirclesHomotopyEquivCellularClassifyingSpace_apply
    (y : WedgeSum fun _ : S ↦ (1 : Circle)) :
    (wedgeCirclesHomotopyEquivCellularClassifyingSpace S).toFun y =
      killHomotopyGroupsIncl 2 _ _ (PresentationComplex.incl (∅ : Set (FreeGroup S)) y) := by
  simp [wedgeCirclesHomotopyEquivCellularClassifyingSpace]

/-- The homotopy equivalence `TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace` sends the
wedge point to the base point of the cellular classifying space. -/
theorem wedgeCirclesHomotopyEquivCellularClassifyingSpace_base :
    (wedgeCirclesHomotopyEquivCellularClassifyingSpace S).toFun (base _) =
      cellularClassifyingSpaceBasepoint (∅ : Set (FreeGroup S)) :=
  wedgeCirclesHomotopyEquivCellularClassifyingSpace_apply S _

/-- The homotopy equivalence `TauCeti.wedgeCirclesHomotopyEquivCellularClassifyingSpace` induces
the quotient map `PresentedGroup.mk ∅` from the free group to the presented group without
relators, under the identification `TauCeti.WedgeSum.circleFundamentalGroupMulEquiv` of the
fundamental group of the wedge of circles and the identification
`TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv` of that of the cellular classifying
space. -/
@[simp]
theorem cellularClassifyingSpaceFundamentalGroupMulEquiv_mapOfEq_wedgeCircles
    (a : FundamentalGroup (WedgeSum fun _ : S ↦ (1 : Circle)) (base _)) :
    cellularClassifyingSpaceFundamentalGroupMulEquiv (∅ : Set (FreeGroup S))
      (mapOfEq (wedgeCirclesHomotopyEquivCellularClassifyingSpace S).toFun
        (wedgeCirclesHomotopyEquivCellularClassifyingSpace_base S) a) =
      PresentedGroup.mk ∅ (circleFundamentalGroupMulEquiv S a) := by
  let R : Set (FreeGroup S) := ∅
  let i := killHomotopyGroupsIncl 2 (TopCat.of (PresentationComplex R))
    (PresentationComplex.basepoint R)
  -- The equivalence is the inclusion of the wedge into the presentation complex followed by the
  -- inclusion `i` of the presentation complex into the cellular classifying space.
  rw [mapOfEq_congr (f₂ := i.hom.comp (PresentationComplex.incl R))
      (ContinuousMap.ext (wedgeCirclesHomotopyEquivCellularClassifyingSpace_apply S)) _ rfl,
    ← mapOfEq_comp _ _ rfl rfl, mapOfEq_rfl,
    mapOfEq_rfl,
    cellularClassifyingSpaceFundamentalGroupMulEquiv_map_killHomotopyGroupsIncl,
    PresentationComplex.fundamentalGroupMulEquiv_map_incl]

/-! ### Homology -/

/-- **The homology of a wedge of circles is the group homology of the free group.** For every
commutative ring `k`, the singular homology `Hₙ(⋁ S¹; k)` of the wedge of circles indexed by `S`
is Mathlib's group homology `Hₙ(FreeGroup S, k)` of the trivial representation: the map induced by
`TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` followed by
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
def wedgeCirclesSingularHomologyIsoGroupHomology (k : Type u) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle)))).homology n ≅
      groupHomology (Rep.trivial k (FreeGroup S) k) n :=
  (wedgeCirclesHomotopyEquivClassifyingSpace S).singularHomologyIso (ModuleCat.of k k) n ≪≫
    classifyingSpaceSingularHomologyIsoGroupHomology k (FreeGroup S) n

/-- The identification `TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology` is the map induced
on homology by `TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace`, followed by
`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology`. -/
theorem wedgeCirclesSingularHomologyIsoGroupHomology_hom (k : Type u) [CommRing k] (n : ℕ) :
    (wedgeCirclesSingularHomologyIsoGroupHomology S k n).hom =
      HomologicalComplex.homologyMap ((singularChains k).map
          (TopCat.ofHom (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun)) n ≫
        (classifyingSpaceSingularHomologyIsoGroupHomology k (FreeGroup S) n).hom :=
  -- `Iso.trans_hom` does not rewrite here: the two isomorphisms are composed along a
  -- definitional equality of `singularHomologyFunctor` with the homology of `singularChains`.
  congrArg (· ≫ (classifyingSpaceSingularHomologyIsoGroupHomology k (FreeGroup S) n).hom)
    ((wedgeCirclesHomotopyEquivClassifyingSpace S).singularHomologyIso_hom (ModuleCat.of k k) n)

/-- **The homology isomorphism of the wedge of circles is its comparison as a `K(G, 1)`.** The
isomorphism `TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology` is the comparison
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology` of the wedge of circles, based at the wedge
point, with its fundamental group identified with `FreeGroup S` by
`TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`, although
`TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` need not send the wedge point to the base point
of the classifying space. This holds for any CW structure on the wedge. -/
@[simp ←]
theorem wedgeCirclesSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology
    [Topology.CWComplex (Set.univ : Set (WedgeSum fun _ : S ↦ (1 : Circle)))]
    (k : Type u) [CommRing k] (n : ℕ) :
    wedgeCirclesSingularHomologyIsoGroupHomology S k n =
      (isEilenbergMacLaneSpaceOne_circle S).isAspherical.singularHomologyIsoGroupHomology
        (circleFundamentalGroupMulEquiv S) k n := by
  ext1
  rw [wedgeCirclesSingularHomologyIsoGroupHomology_hom,
    IsAspherical.singularHomologyIsoGroupHomology_hom_eq_of_path _ _ k n
      (wedgeCirclesClassifyingSpaceBasepointPath S)
      (classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace S)]

/-- For every commutative ring `k`, the isomorphism
`TauCeti.wedgeCirclesSingularHomologyIsoGroupHomology` sends the class of a loop `γ` at the wedge
point to the class in `H₁(FreeGroup S, k)` of the `1`-cycle, with coefficient `1`, at the inverse
of the element of the free group that `γ` represents under
`TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`. -/
theorem wedgeCirclesSingularHomologyIsoGroupHomology_hom_loopClass (k : Type u) [CommRing k]
    (γ : Path (base fun _ : S ↦ (1 : Circle)) (base _)) :
    (wedgeCirclesSingularHomologyIsoGroupHomology S k 1).hom
        (H₁AddEquivHomology k (TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle))) (loopClass k γ)) =
      groupHomology.H1π (Rep.trivial k (FreeGroup S) k)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k (FreeGroup S) k)).inv
          (Finsupp.single (circleFundamentalGroupMulEquiv S (fromPath (.mk γ)))⁻¹ 1)) := by
  rw [wedgeCirclesSingularHomologyIsoGroupHomology_eq_singularHomologyIsoGroupHomology]
  exact IsAspherical.singularHomologyIsoGroupHomology_hom_loopClass _ _ k γ

/-- **The homology of the classifying space of a free group vanishes in degrees at least `2`.**
Milnor's classifying space of `FreeGroup S` is homotopy equivalent to the wedge of circles indexed
by `S`, so its singular homology vanishes in every degree `n ≥ 2`, with coefficients in any
abelian category with exact coproducts. -/
theorem isZero_classifyingSpace_singularHomology_freeGroup {A : Type w} [Category.{v} A]
    [HasCoproducts.{u} A] [Abelian A] [AB4OfSize.{u} A] (R : A) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor.{u} A n).obj R).obj
      (TopCat.of (classifyingSpace (FreeGroup S)))) :=
  (WedgeSum.isZero_singularHomology_circle S R hn).of_iso
    ((wedgeCirclesHomotopyEquivClassifyingSpace S).singularHomologyIso R n).symm

/-- **The group homology of a free group vanishes in degrees at least `2`**, with trivial
coefficients in any commutative ring `k`: it is the homology of a wedge of circles. -/
theorem isZero_groupHomology_freeGroup (k : Type u) [CommRing k] {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupHomology (Rep.trivial k (FreeGroup S) k) n) :=
  (isZero_classifyingSpace_singularHomology_freeGroup S (ModuleCat.of k k) hn).of_iso
    (classifyingSpaceSingularHomologyIsoGroupHomology k (FreeGroup S) n).symm

/-- An infinite cyclic subgroup has no group homology with trivial coefficients in degrees
`n ≥ 2`, since it is free on one generator. -/
theorem isZero_groupHomology_res_zpowers (k : Type u) [CommRing k] {G : Type u} [Group G] {g : G}
    (hg : ¬IsOfFinOrder g) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupHomology (Rep.res (Subgroup.zpowers g).subtype (Rep.trivial k G k)) n) := by
  have hinj : Function.Injective (zpowersHom G g) :=
    injective_zpow_iff_not_isOfFinOrder.2 hg
  let e : FreeGroup PUnit.{u + 1} ≃* Subgroup.zpowers g :=
    FreeGroup.mulEquivIntOfUnique.trans (MonoidHom.ofInjective hinj)
  refine (isZero_groupHomology_freeGroup PUnit.{u + 1} k hn).of_iso
    (groupHomology.mapIso e (LinearEquiv.refl k k) (fun _ ↦ ?_) n).symm
  ext
  simp

/-- **Homology of a directed union of infinite cyclic subgroups.** If `G` is the union of a
directed family of infinite cyclic subgroups, then its group homology with trivial coefficients
vanishes in degrees `n ≥ 2`. For an empty family `G` is trivial, and the statement is the vanishing
of the homology of a trivial group in positive degrees. -/
theorem isZero_groupHomology_of_directed_zpowers (k : Type u) [CommRing k] {G : Type u} [Group G]
    {ι : Type*} {g : ι → G} (hg : ∀ i, ¬IsOfFinOrder (g i))
    (hS : Directed (· ≤ ·) fun i ↦ Subgroup.zpowers (g i))
    (hG : ⨆ i, Subgroup.zpowers (g i) = ⊤) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (groupHomology (Rep.trivial k G k) n) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hone (x : G) : x = 1 := by
      have hx : x ∈ (⊤ : Subgroup G) := trivial
      rw [← hG, iSup_of_empty] at hx
      exact Subgroup.mem_bot.1 hx
    have : Subsingleton G := ⟨fun x y ↦ (hone x).trans (hone y).symm⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact isZero_groupHomology_succ_of_subsingleton (Rep.trivial k G k) m
  · exact groupHomology.isZero_groupHomology_of_directed hS hG fun i ↦
      isZero_groupHomology_res_zpowers k (hg i) hn

/-! ### First homology with integer coefficients -/

variable {S : Type}

/-- On integral first homology, `TauCeti.wedgeCirclesHomotopyEquivClassifyingSpace` sends the
Hurewicz class of a loop at the wedge point to the class in `(FreeGroup S)ᵃᵇ` of the element of
the free group it represents under `TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`. -/
theorem classifyingSpaceFirstHomologyAddEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace
    (a : FundamentalGroup (WedgeSum fun _ : S ↦ (1 : Circle)) (base _)) :
    classifyingSpaceFirstHomologyAddEquiv (FreeGroup S)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle))) (base _)
            (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of a)))) =
      Additive.ofMul (Group.Abelianization.of (circleFundamentalGroupMulEquiv S a)) := by
  rw [classifyingSpaceFirstHomologyAddEquiv_homologyMap_hurewiczHomologyAddEquiv _
      (wedgeCirclesClassifyingSpaceBasepointPath S),
    classifyingSpaceFundamentalGroupMulEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace]

/-- **The first homology of a wedge of circles agrees with the first group homology of the free
group.** Under `TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, the Hurewicz class of
a loop `a` at the wedge point is the class in `H₁(FreeGroup S, ℤ)` of the `1`-cycle, with
coefficient `1`, at the element of the free group that `a` represents under
`TauCeti.WedgeSum.circleFundamentalGroupMulEquiv`. -/
-- Not a simp lemma: singularChainComplexFunctor_obj_map rewrites the chain map first.
theorem _root_.FundamentalGroup.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles
    (a : FundamentalGroup (WedgeSum fun _ : S ↦ (1 : Circle)) (base _)) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology (FreeGroup S)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle))) (base _)
            (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of a)))) =
      groupHomology.H1π (Rep.trivial ℤ (FreeGroup S) ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ (FreeGroup S) ℤ)).inv
          (Finsupp.single (circleFundamentalGroupMulEquiv S a) 1)) := by
  rw [classifyingSpaceFirstHomologyAddEquivGroupHomology_apply,
    classifyingSpaceFirstHomologyAddEquiv_map_wedgeCirclesHomotopyEquivClassifyingSpace]
  exact groupHomology.H1AddEquivOfIsTrivial_symm_tmul
    (A := Rep.trivial ℤ (FreeGroup S) ℤ) _ 1

/-- The loop going once around the `i`-th circle of the wedge corresponds, under
`TauCeti.classifyingSpaceFirstHomologyAddEquivGroupHomology`, to the class in `H₁(FreeGroup S, ℤ)`
of the `1`-cycle at the generator `i` with coefficient `1`. -/
theorem classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles_expLoop (i : S) :
    classifyingSpaceFirstHomologyAddEquivGroupHomology (FreeGroup S)
      ((HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (wedgeCirclesHomotopyEquivClassifyingSpace S).toFun)) 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of (WedgeSum fun _ : S ↦ (1 : Circle))) (base _)
            (.refl ℤ)
            (Additive.ofMul (Group.Abelianization.of
              (mapOfEq (incl (fun _ : S ↦ (1 : Circle)) i) (incl_apply_self i)
                (fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))))))) =
      groupHomology.H1π (Rep.trivial ℤ (FreeGroup S) ℤ)
        ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial ℤ (FreeGroup S) ℤ)).inv
          (Finsupp.single (FreeGroup.of i) 1)) := by
  rw [FundamentalGroup.classifyingSpaceFirstHomologyAddEquivGroupHomology_map_wedgeCircles,
    circleFundamentalGroupMulEquiv_expLoop]

end TauCeti
