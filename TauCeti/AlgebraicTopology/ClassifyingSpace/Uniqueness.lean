/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Comparison
public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.Topology.CWComplex.Classical.CWType
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.ClassifyingSpace.MapsToAspherical
import TauCeti.AlgebraicTopology.EilenbergMacLane.Homotopic
import TauCeti.AlgebraicTopology.EilenbergMacLane.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.FundamentalGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.Topology.Homotopy.Extension.Basepoint
import TauCeti.Topology.Homotopy.Extension.CWComplex

/-!
# Uniqueness of `K(G, 1)` spaces of CW type

Two aspherical spaces of CW type with isomorphic fundamental groups are homotopy equivalent, and
the homotopy equivalence can be chosen to realize any prescribed isomorphism
`φ : π₁(X, x) ≃* π₁(Y, y)` (`TauCeti.IsAspherical.exists_homotopyEquiv`). A homotopy equivalence
`e` need not send `x` to `y`, so realizing `φ` means: there is a path `γ` from `e x` to `y` such
that the map induced by `e` on fundamental groups, followed by basepoint change along `γ`, is `φ`.
In particular any two `K(G, 1)` spaces of CW type are homotopy equivalent
(`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`), and every `K(G, 1)` space of CW
type is homotopy equivalent to Milnor's classifying space `TauCeti.classifyingSpace G`, compatibly
with the identifications of both fundamental groups with `G`
(`TauCeti.IsAspherical.exists_homotopyEquiv_classifyingSpace`). So the classifying space is well
defined up to homotopy equivalence among spaces of CW type.

When `X` and `Y` carry actual Hausdorff CW structures (possibly in different universes), Hatcher's
Proposition 1B.9 (`TauCeti.exists_mapOfEq_of_cwType` and
`TauCeti.homotopicRel_of_mapOfEq_eq_of_cwComplex`) strengthens this to a *based* homotopy
equivalence (`TauCeti.IsAspherical.exists_basedHomotopyEquiv`): `φ` and `φ⁻¹` are realized on the
nose by basepoint-preserving maps whose two composites are homotopic to the identity relative to
`{x}` and `{y}` (in particular giving a homotopy equivalence whose forward map sends `x` to `y` and
induces `φ`, `TauCeti.exists_homotopyEquiv_of_isAspherical`). Specializing `Y` to
`classifyingSpace G` gives a based homotopy equivalence between any aspherical Hausdorff CW complex
and Milnor's classifying space (`TauCeti.IsAspherical.exists_basedHomotopyEquiv_classifyingSpace`).
A choice of it is fixed as `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`; its forward map is
the unique pointed map inducing the given identification of the fundamental group, up to homotopy
relative to the base point (`TauCeti.IsAspherical.homotopicRel_classifyingSpaceHomotopyEquiv`), so
invariants transported along it depend only on that identification. A map that is not pointed but
induces the identification after a change of base point along a path is still homotopic to it
(`TauCeti.IsAspherical.homotopic_classifyingSpaceHomotopyEquiv`), since the homotopy extension
property of the base point moves the map along the path. In particular, for a pointed
map `f : X → Y` of aspherical Hausdorff CW complexes compatible with a homomorphism `φ` of their
identified fundamental groups, the two composites `X → classifyingSpace H` through `f` and through
`MonoidHom.classifyingSpaceMap φ` are homotopic relative to the base point
(`TauCeti.IsAspherical.homotopicRel_classifyingSpaceMap_comp_classifyingSpaceHomotopyEquiv`), which
is the naturality of invariants transported along these comparisons. This uniqueness holds for all
pointed maps from a path-connected Hausdorff CW complex to `classifyingSpace G`: they are determined
by the homomorphism they induce on fundamental groups, up to homotopy relative to the base point
(`TauCeti.homotopicRel_of_classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_eq`).

Aspherical Hausdorff CW complexes are compared with the cellular model in the same way. For a
presentation `e : PresentedGroup R ≃* G`, the cellular classifying space
`TauCeti.cellularClassifyingSpace R` is an aspherical Hausdorff CW complex, and a choice of a
based homotopy equivalence with it is fixed as
`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace`. Its forward map is pointed and
induces `Ψ` under `e` and `TauCeti.cellularClassifyingSpaceFundamentalGroupMulEquiv R`, and it is
the unique such map up to homotopy relative to the base point
(`TauCeti.IsAspherical.homotopicRel_homotopyEquivCellularClassifyingSpace`). Followed by the
comparison `TauCeti.cellularHomotopyEquivClassifyingSpace R e` of the two models, it is the
comparison with Milnor's model up to homotopy relative to the base point
(`TauCeti.IsAspherical.
homotopicRel_classifyingSpaceHomotopyEquiv_cellularHomotopyEquivClassifyingSpace_comp`).

For spaces merely of CW type, the cellular classifying space `C` of a presentation of `π₁(X, x)` is
homotopy equivalent to both spaces by homotopy equivalences `f : C ≃ₕ X` and `g : C ≃ₕ Y` whose
forward maps are pointed and realize an identification `ψ` and `φ ∘ ψ`
(`TauCeti.cellularClassifyingSpaceHomotopyEquiv`). The composite `g ∘ f⁻¹` is the required homotopy
equivalence. The homotopy from `f ∘ f⁻¹` to the identity moves the base point, which is why the
realization of `φ` involves a change of base point
(`ContinuousMap.Homotopy.exists_path_fundamentalGroupMulEquivOfPath_map_comp`).

The hypothesis of CW type on both spaces cannot be dropped: a point and the Warsaw circle are both
path connected with trivial homotopy groups, but they are not homotopy equivalent.

Without it, the classifying space still maps to every aspherical space by a weak homotopy
equivalence realizing a prescribed identification of the fundamental group with `G`
(`TauCeti.IsAspherical.exists_isWeakHomotopyEquivalence_classifyingSpace`). The map factors through
the CW approximation of the target, which is an aspherical space of CW type and hence homotopy
equivalent to `classifyingSpace G` by the uniqueness of `K(G, 1)` spaces of CW type (Hatcher,
Theorem 1B.8). So `classifyingSpace G` computes every weak homotopy invariant, for instance
the singular homology, of an arbitrary `K(G, 1)` space, such as the loop space of a `K(G, 2)` space
for abelian `G`, which need not have CW type.

## Main results

* `TauCeti.IsAspherical.exists_homotopyEquiv`: **aspherical spaces of CW type are homotopy
  equivalent by a homotopy equivalence realizing any prescribed isomorphism of fundamental
  groups.**
* `TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv`: two `K(G, 1)` spaces of CW type are
  homotopy equivalent.
* `TauCeti.IsAspherical.exists_homotopyEquiv_classifyingSpace`: an aspherical space of CW type
  with fundamental group identified with `G` is homotopy equivalent to `classifyingSpace G`,
  compatibly with the identifications of fundamental groups.
* `TauCeti.IsAspherical.exists_basedHomotopyEquiv`: **based homotopy equivalence of aspherical
  Hausdorff CW complexes** realizing any prescribed isomorphism of fundamental groups (with pointed
  inverse and homotopies relative to `{x}` and `{y}`).
* `TauCeti.exists_homotopyEquiv_of_isAspherical`: homotopy equivalence of aspherical Hausdorff CW
  complexes whose forward map sends `x` to `y` and induces `φ`.
* `TauCeti.IsAspherical.exists_basedHomotopyEquiv_classifyingSpace`: based homotopy equivalence of
  an aspherical Hausdorff CW complex with `classifyingSpace G`.
* `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`: a fixed choice of that equivalence, whose
  forward map is unique up to pointed homotopy
  (`TauCeti.IsAspherical.homotopicRel_classifyingSpaceHomotopyEquiv`), and up to free homotopy
  among the maps inducing the identification after a change of base point
  (`TauCeti.IsAspherical.homotopic_classifyingSpaceHomotopyEquiv`).
* `TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace`: a fixed based homotopy equivalence
  with the cellular classifying space of a presentation of `G`, unique up to pointed homotopy
  (`TauCeti.IsAspherical.homotopicRel_homotopyEquivCellularClassifyingSpace`) and, followed by
  `TauCeti.cellularHomotopyEquivClassifyingSpace`, homotopic relative to the base point to
  `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B, Theorem 1B.8
  and Proposition 1B.9, and Section 4.1, Theorem 4.5 and Proposition 4.22.
* E. Schwamberger and R. M. Vogt, *Dold spaces in homotopy theory*, Algebr. Geom. Topol. 9
  (2009), 1585--1622, for the Warsaw circle.
-/

public section

open scoped Topology Topology.Homotopy ContinuousMap

open FundamentalGroup

universe u v w

namespace TauCeti

/-- **Uniqueness of aspherical spaces of CW type.** Two aspherical spaces of CW type are homotopy
equivalent by a homotopy equivalence realizing any prescribed isomorphism `φ` of their fundamental
groups: there is a homotopy equivalence `e` and a path `γ` from `e x` to `y` such that the map
induced by `e` on fundamental groups, followed by basepoint change along `γ`, is `φ`.

The hypothesis of CW type on both spaces cannot be dropped: a point and the Warsaw circle are
aspherical with trivial fundamental groups, but they are not homotopy equivalent. -/
theorem IsAspherical.exists_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [CWType X] [CWType Y] {x : X} {y : Y} (hX : IsAspherical X x)
    (hY : IsAspherical Y y) (φ : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    ∃ (e : X ≃ₕ Y) (γ : Path (e.toFun x) y),
      ∀ a, fundamentalGroupMulEquivOfPath γ (map e.toFun x a) = φ a := by
  obtain ⟨R, -, -, hC⟩ :=
    exists_isEilenbergMacLaneSpaceOne_cellularClassifyingSpace (FundamentalGroup X x)
  obtain ⟨ψ⟩ := hC.nonempty_fundamentalGroupMulEquiv
  have : PathConnectedSpace (cellularClassifyingSpace R) := hC.isAspherical.pathConnectedSpace
  -- Pointed homotopy equivalences from the cellular classifying space realizing `ψ` and `φ ∘ ψ`.
  set f := cellularClassifyingSpaceHomotopyEquiv R hX ψ
  set g := cellularClassifyingSpaceHomotopyEquiv R hY (ψ.trans φ)
  -- `f⁻¹` is a homotopy right inverse of `f`, so `g ∘ f⁻¹` realizes `φ` up to basepoint change.
  refine ⟨f.symm.trans g, f.right_inv.some.exists_path_fundamentalGroupMulEquivOfPath_map_comp
    (cellularClassifyingSpaceHomotopyEquiv_toFun_basepoint R hX ψ)
    (cellularClassifyingSpaceHomotopyEquiv_toFun_basepoint R hY (ψ.trans φ)) φ.toMonoidHom
    (MonoidHom.ext fun a ↦ by simp [f])⟩

/-- **Two `K(G, 1)` spaces of CW type are homotopy equivalent.** See
`TauCeti.IsAspherical.exists_homotopyEquiv` for a homotopy equivalence realizing a prescribed
isomorphism of fundamental groups. -/
theorem IsEilenbergMacLaneSpaceOne.nonempty_homotopyEquiv {G : Type v} [Group G]
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWType X] [CWType Y] {x : X} {y : Y}
    (hX : IsEilenbergMacLaneSpaceOne G X x) (hY : IsEilenbergMacLaneSpaceOne G Y y) :
    Nonempty (X ≃ₕ Y) := by
  obtain ⟨eX⟩ := hX.nonempty_fundamentalGroupMulEquiv
  obtain ⟨eY⟩ := hY.nonempty_fundamentalGroupMulEquiv
  obtain ⟨e, -⟩ := IsAspherical.exists_homotopyEquiv hX.isAspherical hY.isAspherical
    (eX.trans eY.symm)
  exact ⟨e⟩

/-- **Milnor's classifying space is the unique `K(G, 1)` of CW type.** An aspherical space `X` of
CW type whose fundamental group is identified with `G` by `eX` is homotopy equivalent to
`classifyingSpace G`, by a homotopy equivalence `e` compatible with the identifications: for a
suitable path `γ` from `e x` to the base point, the map induced by `e`, followed by basepoint
change along `γ` and the identification `classifyingSpaceFundamentalGroupMulEquiv G`, is `eX`. -/
theorem IsAspherical.exists_homotopyEquiv_classifyingSpace {G : Type u} [Group G] {X : Type u}
    [TopologicalSpace X] [CWType X] {x : X} (hX : IsAspherical X x)
    (eX : FundamentalGroup X x ≃* G) :
    ∃ (e : X ≃ₕ classifyingSpace G) (γ : Path (e.toFun x) (classifyingSpaceBasepoint G)),
      ∀ a, classifyingSpaceFundamentalGroupMulEquiv G
        (fundamentalGroupMulEquivOfPath γ (map e.toFun x a)) = eX a := by
  obtain ⟨e, γ, h⟩ := hX.exists_homotopyEquiv
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical
    (eX.trans (classifyingSpaceFundamentalGroupMulEquiv G).symm)
  exact ⟨e, γ, fun a ↦ by rw [h, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]⟩

/-- For a weak homotopy equivalence `c : W → X` from a space of CW type to an aspherical space `X`,
a homotopy equivalence from `classifyingSpace G` to `W` followed by `c` is a weak homotopy
equivalence realizing a prescribed identification of the fundamental group of `X` with `G`. -/
private theorem exists_isWeakHomotopyEquivalence_classifyingSpace_of_cwType {G : Type u}
    [Group G] {W X : Type u} [TopologicalSpace W] [CWType W] [TopologicalSpace X] {w : W} {x : X}
    {c : C(W, X)} (hc : c.IsWeakHomotopyEquivalence) (hcw : c w = x) (hX : IsAspherical X x)
    (eX : FundamentalGroup X x ≃* G) :
    ∃ (f : C(classifyingSpace G, X)) (γ : Path (f (classifyingSpaceBasepoint G)) x),
      f.IsWeakHomotopyEquivalence ∧
        ∀ a, eX (fundamentalGroupMulEquivOfPath γ (map f _ a)) =
          classifyingSpaceFundamentalGroupMulEquiv G a := by
  subst hcw
  -- `W` is aspherical, and `c` identifies its fundamental group with that of `X`.
  have hW : IsAspherical W w := (hc.isAspherical_iff w).2 hX
  let ψ := MulEquiv.ofBijective (map c w) (hc.fundamentalGroup_map_bijective w)
  obtain ⟨e, γ, he⟩ :=
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical.exists_homotopyEquiv hW
      ((classifyingSpaceFundamentalGroupMulEquiv G).trans (eX.symm.trans ψ.symm))
  refine ⟨c.comp e.toFun, γ.map c.continuous, hc.comp e.isWeakHomotopyEquivalence, fun a ↦ ?_⟩
  rw [map_comp, MonoidHom.comp_apply, ← map_fundamentalGroupMulEquivOfPath, he]
  simp [ψ, MulEquiv.ofBijective_apply_symm_apply]

/-- **Every aspherical space receives a weak homotopy equivalence from the classifying space.**
For an aspherical space `X`, of any kind, whose fundamental group is identified with `G` by `eX`,
there is a weak homotopy equivalence
`f : classifyingSpace G → X` compatible with the identifications: for a suitable path `γ` from
`f` of the base point to `x`, the map induced by `f`, followed by basepoint change along `γ` and
`eX`, is `classifyingSpaceFundamentalGroupMulEquiv G`.

The map is the composite of a homotopy equivalence from `classifyingSpace G` to the CW
approximation of `X` with the approximating map. Unlike
`TauCeti.IsAspherical.exists_homotopyEquiv_classifyingSpace`, no hypothesis of CW type is made on
`X`, and a weak homotopy equivalence is the most one can ask for: the Warsaw circle is aspherical
with trivial fundamental group, and it is not homotopy equivalent to a point. -/
theorem IsAspherical.exists_isWeakHomotopyEquivalence_classifyingSpace {G : Type u} [Group G]
    {X : Type u} [TopologicalSpace X] {x : X} (hX : IsAspherical X x)
    (eX : FundamentalGroup X x ≃* G) :
    ∃ (f : C(classifyingSpace G, X)) (γ : Path (f (classifyingSpaceBasepoint G)) x),
      f.IsWeakHomotopyEquivalence ∧
        ∀ a, eX (fundamentalGroupMulEquivOfPath γ (map f _ a)) =
          classifyingSpaceFundamentalGroupMulEquiv G a :=
  have : PathConnectedSpace X := hX.pathConnectedSpace
  exists_isWeakHomotopyEquivalence_classifyingSpace_of_cwType
    (isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of X) x)
    (cwApproximationMap_cwApproximationBasepoint (TopCat.of X) x) hX eX

/-- **Every `K(G, 1)` space receives a weak homotopy equivalence from the classifying space.**
See `TauCeti.IsAspherical.exists_isWeakHomotopyEquivalence_classifyingSpace` for a weak homotopy
equivalence realizing a prescribed identification of the fundamental group with `G`. -/
theorem IsEilenbergMacLaneSpaceOne.exists_isWeakHomotopyEquivalence_classifyingSpace
    {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] {x : X}
    (hX : IsEilenbergMacLaneSpaceOne G X x) :
    ∃ f : C(classifyingSpace G, X), f.IsWeakHomotopyEquivalence := by
  obtain ⟨eX⟩ := hX.nonempty_fundamentalGroupMulEquiv
  obtain ⟨f, -, hf, -⟩ := hX.isAspherical.exists_isWeakHomotopyEquivalence_classifyingSpace eX
  exact ⟨f, hf⟩

/-- **Based homotopy equivalence of aspherical CW complexes (Hatcher, Theorem 1B.8 and
Proposition 1B.9).** For Hausdorff CW complexes `X` and `Y` (in arbitrary universes) that are
aspherical at `x` and `y`, every isomorphism `φ : π₁(X, x) ≃* π₁(Y, y)` is induced by a homotopy
equivalence `F : X ≃ₕ Y` sending `x` to `y` whose homotopy inverse sends `y` to `x`, with both
compositions homotopic to the identity *relative to the base points* and `F.invFun` inducing
`φ.symm`. -/
theorem IsAspherical.exists_basedHomotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {x : X} {y : Y} (hX : IsAspherical X x) (hY : IsAspherical Y y)
    (φ : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    ∃ (F : X ≃ₕ Y) (hF : F.toFun x = y) (hFinv : F.invFun y = x),
      (F.invFun.comp F.toFun).HomotopicRel (.id X) {x} ∧
      (F.toFun.comp F.invFun).HomotopicRel (.id Y) {y} ∧
      mapOfEq F.toFun hF = φ.toMonoidHom ∧
      mapOfEq F.invFun hFinv = φ.symm.toMonoidHom := by
  have : PathConnectedSpace X := hX.pathConnectedSpace
  have : PathConnectedSpace Y := hY.pathConnectedSpace
  obtain ⟨f, hf, hfφ⟩ := exists_mapOfEq_of_cwType hY.subsingleton_homotopyGroup φ.toMonoidHom
  obtain ⟨g, hg, hgφ⟩ :=
    exists_mapOfEq_of_cwType hX.subsingleton_homotopyGroup φ.symm.toMonoidHom
  have hgf₀ : (g.comp f) x = x := (congrArg g hf).trans hg
  have hfg₀ : (f.comp g) y = y := (congrArg f hg).trans hf
  have hgf_rel : (g.comp f).HomotopicRel (.id X) {x} :=
    homotopicRel_of_mapOfEq_eq_of_cwComplex hX.subsingleton_homotopyGroup hgf₀
      (rfl : ContinuousMap.id X x = x) <| MonoidHom.ext fun a ↦ by
        rw [← mapOfEq_comp g f hf hg, hgφ, hfφ]
        exact (φ.symm_apply_apply a).trans (mapOfEq_id _ a).symm
  have hfg_rel : (f.comp g).HomotopicRel (.id Y) {y} :=
    homotopicRel_of_mapOfEq_eq_of_cwComplex hY.subsingleton_homotopyGroup hfg₀
      (rfl : ContinuousMap.id Y y = y) <| MonoidHom.ext fun b ↦ by
        rw [← mapOfEq_comp f g hg hf, hfφ, hgφ]
        exact (φ.apply_symm_apply b).trans (mapOfEq_id _ b).symm
  exact ⟨⟨f, g, hgf_rel.homotopic, hfg_rel.homotopic⟩, hf, hg, hgf_rel, hfg_rel, hfφ, hgφ⟩

/-- **Homotopy equivalence of aspherical CW complexes realizing a prescribed `π₁`-isomorphism
(Hatcher, Theorem 1B.8).** Two aspherical Hausdorff CW complexes with isomorphic fundamental groups
are homotopy equivalent by a homotopy equivalence whose forward map is basepoint-preserving and
induces any prescribed isomorphism `φ` on fundamental groups; see
`TauCeti.IsAspherical.exists_basedHomotopyEquiv` for the pointed homotopy inverse and
basepoint-relative homotopies, and `TauCeti.homotopicRel_of_mapOfEq_eq_of_cwComplex` for uniqueness
of the forward map up to pointed homotopy. -/
theorem exists_homotopyEquiv_of_isAspherical {X : Type u} {Y : Type v}
    [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)]
    {x : X} {y : Y} (hX : IsAspherical X x) (hY : IsAspherical Y y)
    (φ : FundamentalGroup X x ≃* FundamentalGroup Y y) :
    ∃ (F : X ≃ₕ Y) (hF : F.toFun x = y), mapOfEq F.toFun hF = φ.toMonoidHom := by
  obtain ⟨F, hF, -, -, -, hFφ, -⟩ := hX.exists_basedHomotopyEquiv hY φ
  exact ⟨F, hF, hFφ⟩

/-- **Based homotopy equivalence of an aspherical CW complex with Milnor's classifying space.** An
aspherical Hausdorff CW complex `X` whose fundamental group at `x` is identified with `G` (in any
universe) by `eX` is homotopy equivalent to `classifyingSpace G` via a based homotopy equivalence
whose forward map sends `x` to `classifyingSpaceBasepoint G` and realizes `eX`, with both
compositions homotopic to the identity relative to the base points. -/
theorem IsAspherical.exists_basedHomotopyEquiv_classifyingSpace {G : Type v} [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    {x : X} (hX : IsAspherical X x) (eX : FundamentalGroup X x ≃* G) :
    ∃ (e : X ≃ₕ classifyingSpace G) (he : e.toFun x = classifyingSpaceBasepoint G),
      e.invFun (classifyingSpaceBasepoint G) = x ∧
      (e.invFun.comp e.toFun).HomotopicRel (.id X) {x} ∧
      (e.toFun.comp e.invFun).HomotopicRel (.id (classifyingSpace G))
        {classifyingSpaceBasepoint G} ∧
      ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq e.toFun he a) = eX a := by
  obtain ⟨e, he, he_inv, hleft, hright, heφ, -⟩ := hX.exists_basedHomotopyEquiv
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical
    (eX.trans (classifyingSpaceFundamentalGroupMulEquiv G).symm)
  refine ⟨e, he, he_inv, hleft, hright, fun a ↦ ?_⟩
  rw [heφ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- **Pointed maps to the classifying space are determined by `π₁` up to pointed homotopy.** Two
maps `c, c' : X → classifyingSpace G` from a path-connected Hausdorff CW complex, sending `x` to the
base point and inducing the same homomorphism `π₁(X, x) →* G` under
`classifyingSpaceFundamentalGroupMulEquiv G`, are homotopic relative to `{x}`. -/
theorem homotopicRel_of_classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_eq {G : Type v} [Group G]
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
    [PathConnectedSpace X] {x : X} {c c' : C(X, classifyingSpace G)}
    (hc : c x = classifyingSpaceBasepoint G) (hc' : c' x = classifyingSpaceBasepoint G)
    (h : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) =
      classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c' hc' a)) :
    c.HomotopicRel c' {x} :=
  homotopicRel_of_mapOfEq_eq_of_cwComplex
    (isEilenbergMacLaneSpaceOne_classifyingSpace G).isAspherical.subsingleton_homotopyGroup
    hc hc' <| MonoidHom.ext fun a ↦ (classifyingSpaceFundamentalGroupMulEquiv G).injective (h a)

namespace IsAspherical

section ClassifyingSpaceHomotopyEquiv

variable {G : Type v} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G)

/-- **The comparison of an aspherical CW complex with Milnor's classifying space.** For an
aspherical Hausdorff CW complex `X` whose fundamental group at `x` is identified with `G` by `Ψ`,
this is a homotopy equivalence `X ≃ₕ classifyingSpace G` whose forward map sends `x` to
`classifyingSpaceBasepoint G` (`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv_toFun_basepoint`)
and induces `Ψ` under `classifyingSpaceFundamentalGroupMulEquiv G` (`TauCeti.IsAspherical.
classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv`).

It is chosen by `TauCeti.IsAspherical.exists_basedHomotopyEquiv_classifyingSpace`, but its forward
map is determined up to homotopy relative to `{x}` by these two properties
(`TauCeti.IsAspherical.homotopicRel_classifyingSpaceHomotopyEquiv`), so every homotopy invariant
built from it depends only on `(X, x, Ψ)`. -/
noncomputable def classifyingSpaceHomotopyEquiv : X ≃ₕ classifyingSpace G :=
  (hX.exists_basedHomotopyEquiv_classifyingSpace Ψ).choose

/-- The comparison `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` is pointed. -/
@[simp]
theorem classifyingSpaceHomotopyEquiv_toFun_basepoint :
    (hX.classifyingSpaceHomotopyEquiv Ψ).toFun x = classifyingSpaceBasepoint G :=
  (hX.exists_basedHomotopyEquiv_classifyingSpace Ψ).choose_spec.choose

/-- The comparison `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` induces the chosen
identification `Ψ` on fundamental groups, read through
`classifyingSpaceFundamentalGroupMulEquiv`. -/
@[simp]
theorem classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv
    (a : FundamentalGroup X x) :
    classifyingSpaceFundamentalGroupMulEquiv G
      (mapOfEq (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
        (hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ) a) = Ψ a :=
  (hX.exists_basedHomotopyEquiv_classifyingSpace Ψ).choose_spec.choose_spec.2.2.2 a

/-- **The comparison with the classifying space is unique up to pointed homotopy.** Every pointed
map `c : X → classifyingSpace G` inducing `Ψ` on fundamental groups is homotopic relative to `{x}`
to the forward map of `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`. -/
theorem homotopicRel_classifyingSpaceHomotopyEquiv {c : C(X, classifyingSpace G)}
    (hc : c x = classifyingSpaceBasepoint G)
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G (mapOfEq c hc a) = Ψ a) :
    (hX.classifyingSpaceHomotopyEquiv Ψ).toFun.HomotopicRel c {x} :=
  have : PathConnectedSpace X := hX.pathConnectedSpace
  homotopicRel_of_classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_eq
    (hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ) hc fun a ↦ by
      rw [classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv, hcΨ]

/-- **A map inducing `Ψ` after a change of base point is homotopic to the comparison.** Let
`c : X → classifyingSpace G` be a map, not necessarily pointed, and `γ` a path from `c x` to the
base point of the classifying space such that `c` followed by the change of base point along `γ`
induces `Ψ` on fundamental groups. Then `c` is homotopic to the forward map of
`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`. -/
theorem homotopic_classifyingSpaceHomotopyEquiv {c : C(X, classifyingSpace G)}
    (γ : Path (c x) (classifyingSpaceBasepoint G))
    (hcΨ : ∀ a, classifyingSpaceFundamentalGroupMulEquiv G
      (fundamentalGroupMulEquivOfPath γ (map c x a)) = Ψ a) :
    (hX.classifyingSpaceHomotopyEquiv Ψ).toFun.Homotopic c := by
  -- Move `c` along `γ` to a pointed map `c'` inducing `Ψ`, which is unique up to pointed homotopy.
  obtain ⟨c', hc', F, -, hc'Ψ⟩ := (hasHomotopyExtensionProperty_singleton_of_cwComplex
    x).exists_mapOfEq_eq_fundamentalGroupMulEquivOfPath_map isClosed_singleton c γ
  exact (hX.homotopicRel_classifyingSpaceHomotopyEquiv Ψ hc' fun a ↦ by
    rw [hc'Ψ, hcΨ]).homotopic.trans ⟨F.symm⟩

/-- **The comparisons with the classifying spaces are natural up to pointed homotopy.** Let `X` and
`Y` be aspherical Hausdorff CW complexes with fundamental groups identified with `G` and `H` by `Ψ`
and `Ψ'`, `f : X → Y` a pointed map and `φ : G →* H` a homomorphism with `Ψ' ∘ π₁(f) = φ ∘ Ψ`.
Then `MonoidHom.classifyingSpaceMap φ` after the comparison
`TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv` for `X` is homotopic relative to `{x}` to the
comparison for `Y` after `f`: both are pointed maps `X → classifyingSpace H` inducing `φ ∘ Ψ`. -/
theorem homotopicRel_classifyingSpaceMap_comp_classifyingSpaceHomotopyEquiv {H : Type*} [Group H]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (Set.univ : Set Y)] {y : Y}
    (hY : IsAspherical Y y) (Ψ' : FundamentalGroup Y y ≃* H) {f : C(X, Y)} (hf : f x = y)
    {φ : G →* H} (hφ : ∀ a, Ψ' (mapOfEq f hf a) = φ (Ψ a)) :
    (φ.classifyingSpaceMap.comp (hX.classifyingSpaceHomotopyEquiv Ψ).toFun).HomotopicRel
      ((hY.classifyingSpaceHomotopyEquiv Ψ').toFun.comp f) {x} :=
  have : PathConnectedSpace X := hX.pathConnectedSpace
  have hcX := hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ
  have hcY := hY.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ'
  homotopicRel_of_classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_eq
    (by rw [ContinuousMap.comp_apply, hcX, φ.classifyingSpaceMap_basepoint])
    (by rw [ContinuousMap.comp_apply, hf, hcY]) fun a ↦ by
      rw [← mapOfEq_comp _ _ hcX φ.classifyingSpaceMap_basepoint, ← mapOfEq_comp _ _ hf hcY,
        MonoidHom.classifyingSpaceFundamentalGroupMulEquiv_mapOfEq,
        classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv,
        classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv, hφ]

end ClassifyingSpaceHomotopyEquiv

section HomotopyEquivCellularClassifyingSpace

variable {G : Type v} [Group G] {S : Type w} (R : Set (FreeGroup S)) (e : PresentedGroup R ≃* G)
  {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)] {x : X}
  (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G)

include hX in
/-- **Based homotopy equivalence of an aspherical CW complex with the cellular classifying space.**
An aspherical Hausdorff CW complex `X` whose fundamental group at `x` is identified with `G` by `Ψ`
is homotopy equivalent to `cellularClassifyingSpace R`, for a presentation
`e : PresentedGroup R ≃* G`, via a based homotopy equivalence: its forward map sends `x` to
`cellularClassifyingSpaceBasepoint R` and induces `Ψ` under `e` and
`cellularClassifyingSpaceFundamentalGroupMulEquiv R`, its homotopy inverse sends the base point
back to `x` and induces the inverse identification, and both compositions are homotopic to the
identity relative to the base points. -/
theorem exists_basedHomotopyEquiv_cellularClassifyingSpace :
    ∃ (F : X ≃ₕ cellularClassifyingSpace R) (hF : F.toFun x = cellularClassifyingSpaceBasepoint R)
      (hFinv : F.invFun (cellularClassifyingSpaceBasepoint R) = x),
      (F.invFun.comp F.toFun).HomotopicRel (.id X) {x} ∧
      (F.toFun.comp F.invFun).HomotopicRel (.id (cellularClassifyingSpace R))
        {cellularClassifyingSpaceBasepoint R} ∧
      (∀ a, mapOfEq F.toFun hF a =
        (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm (e.symm (Ψ a))) ∧
      ∀ b, mapOfEq F.invFun hFinv b =
        Ψ.symm (e (cellularClassifyingSpaceFundamentalGroupMulEquiv R b)) := by
  obtain ⟨F, hF, hFinv, hleft, hright, hFφ, hFinvφ⟩ := hX.exists_basedHomotopyEquiv
    (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical
    (Ψ.trans (e.symm.trans (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm))
  refine ⟨F, hF, hFinv, hleft, hright, fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [hFφ, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, MulEquiv.trans_apply]
  · rw [hFinvφ, MulEquiv.coe_toMonoidHom, MulEquiv.symm_trans_apply, MulEquiv.symm_trans_apply,
      MulEquiv.symm_symm, MulEquiv.symm_symm]

/-- **The comparison of an aspherical CW complex with the cellular classifying space.** For an
aspherical Hausdorff CW complex `X` whose fundamental group at `x` is identified with `G` by `Ψ`,
and a presentation `e : PresentedGroup R ≃* G`, this is a homotopy equivalence
`X ≃ₕ cellularClassifyingSpace R` whose forward map sends `x` to
`cellularClassifyingSpaceBasepoint R`
(`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace_toFun_basepoint`) and induces `Ψ`
under `e` and `cellularClassifyingSpaceFundamentalGroupMulEquiv R`
(`TauCeti.IsAspherical.mapOfEq_homotopyEquivCellularClassifyingSpace_toFun_apply`). It is a based
homotopy equivalence: its inverse is pointed
(`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace_invFun_basepoint`) and induces the
inverse identification
(`TauCeti.IsAspherical.mapOfEq_homotopyEquivCellularClassifyingSpace_invFun_apply`), and both
compositions are homotopic to the identity relative to the base points.

It is chosen by `TauCeti.IsAspherical.exists_basedHomotopyEquiv_cellularClassifyingSpace`, but its
forward map is determined up to homotopy relative to `{x}` by its first two properties
(`TauCeti.IsAspherical.homotopicRel_homotopyEquivCellularClassifyingSpace`). It goes in the
opposite direction to `TauCeti.cellularClassifyingSpaceHomotopyEquiv`, whose inverse need not be
pointed. -/
noncomputable def homotopyEquivCellularClassifyingSpace : X ≃ₕ cellularClassifyingSpace R :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose

/-- The comparison `TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` is pointed. -/
@[simp]
theorem homotopyEquivCellularClassifyingSpace_toFun_basepoint :
    (hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun x =
      cellularClassifyingSpaceBasepoint R :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose

/-- The homotopy inverse of the comparison
`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` is pointed. -/
@[simp]
theorem homotopyEquivCellularClassifyingSpace_invFun_basepoint :
    (hX.homotopyEquivCellularClassifyingSpace R e Ψ).invFun (cellularClassifyingSpaceBasepoint R) =
      x :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose_spec.choose

/-- The comparison `TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` followed by its
homotopy inverse is homotopic to the identity relative to the base point. -/
theorem homotopyEquivCellularClassifyingSpace_invFun_comp_toFun_homotopicRel :
    ((hX.homotopyEquivCellularClassifyingSpace R e Ψ).invFun.comp
      (hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun).HomotopicRel (.id X) {x} :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose_spec
    |>.choose_spec.1

/-- The homotopy inverse of the comparison
`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` followed by the comparison is
homotopic to the identity relative to the base point. -/
theorem homotopyEquivCellularClassifyingSpace_toFun_comp_invFun_homotopicRel :
    ((hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun.comp
      (hX.homotopyEquivCellularClassifyingSpace R e Ψ).invFun).HomotopicRel
      (.id (cellularClassifyingSpace R)) {cellularClassifyingSpaceBasepoint R} :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose_spec
    |>.choose_spec.2.1

/-- The comparison `TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` induces the chosen
identification `Ψ` on fundamental groups, read through `e` and
`cellularClassifyingSpaceFundamentalGroupMulEquiv R`. -/
@[simp]
theorem mapOfEq_homotopyEquivCellularClassifyingSpace_toFun_apply (a : FundamentalGroup X x) :
    mapOfEq (hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun
        (hX.homotopyEquivCellularClassifyingSpace_toFun_basepoint R e Ψ) a =
      (cellularClassifyingSpaceFundamentalGroupMulEquiv R).symm (e.symm (Ψ a)) :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose_spec
    |>.choose_spec.2.2.1 a

/-- The homotopy inverse of the comparison
`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` induces the inverse of the chosen
identification on fundamental groups. -/
@[simp]
theorem mapOfEq_homotopyEquivCellularClassifyingSpace_invFun_apply
    (b : FundamentalGroup (cellularClassifyingSpace R) (cellularClassifyingSpaceBasepoint R)) :
    mapOfEq (hX.homotopyEquivCellularClassifyingSpace R e Ψ).invFun
        (hX.homotopyEquivCellularClassifyingSpace_invFun_basepoint R e Ψ) b =
      Ψ.symm (e (cellularClassifyingSpaceFundamentalGroupMulEquiv R b)) :=
  (hX.exists_basedHomotopyEquiv_cellularClassifyingSpace R e Ψ).choose_spec.choose_spec
    |>.choose_spec.2.2.2 b

/-- **The comparison with the cellular classifying space is unique up to pointed homotopy.** Every
pointed map `c : X → cellularClassifyingSpace R` inducing `Ψ` on fundamental groups, read through
`e` and `cellularClassifyingSpaceFundamentalGroupMulEquiv R`, is homotopic relative to `{x}` to the
forward map of `TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace`. -/
theorem homotopicRel_homotopyEquivCellularClassifyingSpace {c : C(X, cellularClassifyingSpace R)}
    (hc : c x = cellularClassifyingSpaceBasepoint R)
    (hcΨ : ∀ a, e (cellularClassifyingSpaceFundamentalGroupMulEquiv R (mapOfEq c hc a)) = Ψ a) :
    (hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun.HomotopicRel c {x} :=
  have : PathConnectedSpace X := hX.pathConnectedSpace
  homotopicRel_of_mapOfEq_eq_of_cwComplex
    (isEilenbergMacLaneSpaceOne_cellularClassifyingSpace R).isAspherical.subsingleton_homotopyGroup
    (hX.homotopyEquivCellularClassifyingSpace_toFun_basepoint R e Ψ) hc <| MonoidHom.ext fun a ↦ by
      rw [mapOfEq_homotopyEquivCellularClassifyingSpace_toFun_apply, ← hcΨ,
        MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

end HomotopyEquivCellularClassifyingSpace

/-- **The comparisons with the two models are compatible.** For an aspherical Hausdorff CW complex
`X` whose fundamental group is identified with `G` by `Ψ`, and a presentation
`e : PresentedGroup R ≃* G`, the comparison `TauCeti.IsAspherical.classifyingSpaceHomotopyEquiv`
with Milnor's model is homotopic relative to `{x}` to the comparison
`TauCeti.IsAspherical.homotopyEquivCellularClassifyingSpace` with the cellular model followed by
the comparison `TauCeti.cellularHomotopyEquivClassifyingSpace R e` of the two models: both are
pointed maps `X → classifyingSpace G` inducing `Ψ`. -/
theorem homotopicRel_classifyingSpaceHomotopyEquiv_cellularHomotopyEquivClassifyingSpace_comp
    {G : Type v} [Group G] {S : Type v} (R : Set (FreeGroup S)) (e : PresentedGroup R ≃* G)
    {X : Type u} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)] {x : X}
    (hX : IsAspherical X x) (Ψ : FundamentalGroup X x ≃* G) :
    (hX.classifyingSpaceHomotopyEquiv Ψ).toFun.HomotopicRel
      ((cellularHomotopyEquivClassifyingSpace R e).toFun.comp
        (hX.homotopyEquivCellularClassifyingSpace R e Ψ).toFun) {x} :=
  have hc := hX.homotopyEquivCellularClassifyingSpace_toFun_basepoint R e Ψ
  hX.homotopicRel_classifyingSpaceHomotopyEquiv Ψ
    (by rw [ContinuousMap.comp_apply, hc, cellularHomotopyEquivClassifyingSpace_toFun_basepoint])
    fun a ↦ by
      rw [← mapOfEq_comp _ _ hc (cellularHomotopyEquivClassifyingSpace_toFun_basepoint R e),
        classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_cellularHomotopyEquivClassifyingSpace,
        mapOfEq_homotopyEquivCellularClassifyingSpace_toFun_apply, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]

end IsAspherical

end TauCeti
