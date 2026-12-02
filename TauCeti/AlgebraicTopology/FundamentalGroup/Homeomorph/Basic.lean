/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Category.Grp.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# The fundamental group is a homeomorphism invariant

Mathlib records the homomorphism `FundamentalGroup.map` induced by a continuous map and the
variant `FundamentalGroup.mapOfEq` that adjusts the target basepoint along an equality, but it
stops short of packaging a homeomorphism as an *isomorphism* of fundamental groups. This file
supplies that: a homeomorphism `e : X ≃ₜ Y` induces a group isomorphism
`π₁(X, x) ≃* π₁(Y, e x)`, and more generally `π₁(X, x) ≃* π₁(Y, y)` whenever `e x = y`.

The forward map is the basepoint-adjusted induced map `FundamentalGroup.mapOfEq` of `e` and the
inverse is that of `e.symm`. `TauCeti.AlgebraicTopology.FundamentalGroup.Basic` records the
composition and identity transport laws for `mapOfEq`, which also serve as the general transport
facts for basepoint-adjusted induced maps.

For a subspace `S` of a subspace `C` of `X`, the canonical homeomorphism between the preimage of
`S` in `C` and `S` itself commutes, on fundamental groups, with the inclusions of nested subspaces
and with the inclusion into `C`. These two naturality squares let a fundamental-group diagram of
subspaces of `C` be transported to the corresponding subspaces of `X`.

Transporting a fundamental-group computation across a homeomorphism computes the fundamental
group of a space identified with an already-known one: for example the fundamental group of the
unit circle `Circle ⊆ ℂ` is read off from the additive-circle computation through Mathlib's
`AddCircle.homeomorphCircle`, and that of the real projective line from the circle.

## Main declarations

* `FundamentalGroup.homeomorphMulEquivOfEq`: `π₁(X, x) ≃* π₁(Y, y)` from `e : X ≃ₜ Y`
  with `e x = y`.
* `FundamentalGroup.homeomorphMulEquiv`: `π₁(X, x) ≃* π₁(Y, e x)`.
* `TauCeti.basedHomeomorphAction`: the action on the fundamental group of homeomorphisms
  fixing its basepoint.
* `TauCeti.FundamentalGroup.subspace_inclusion_square`: naturality for nested inclusions.
* `TauCeti.FundamentalGroup.subspace_subtypeVal_square`: naturality for subtype inclusion.
-/

public section

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- A homeomorphism `e : X ≃ₜ Y` carrying `x` to `y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, y)`. The forward map is `FundamentalGroup.mapOfEq` of `e`; the inverse is
`FundamentalGroup.mapOfEq` of `e.symm`. -/
noncomputable def homeomorphMulEquivOfEq (e : X ≃ₜ Y) (h : e x = y) :
    FundamentalGroup X x ≃* FundamentalGroup Y y where
  __ := mapOfEq e.toContinuousMap h
  invFun := mapOfEq e.symm.toContinuousMap (e.symm_apply_eq.mpr h.symm)
  left_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ h _ e.symm_comp_toContinuousMap
  right_inv := mapOfEq_mapOfEq_of_comp_eq_id _ _ _ h e.toContinuousMap_comp_symm

@[simp]
theorem homeomorphMulEquivOfEq_apply (e : X ≃ₜ Y) (h : e x = y) (p : FundamentalGroup X x) :
    homeomorphMulEquivOfEq e h p = mapOfEq e.toContinuousMap h p :=
  (rfl)

@[simp]
theorem homeomorphMulEquivOfEq_symm_apply (e : X ≃ₜ Y) (h : e x = y)
    (q : FundamentalGroup Y y) : (homeomorphMulEquivOfEq e h).symm q =
      mapOfEq e.symm.toContinuousMap (e.symm_apply_eq.mpr h.symm) q :=
  (rfl)

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism of fundamental groups
`π₁(X, x) ≃* π₁(Y, e x)`. -/
noncomputable def homeomorphMulEquiv (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  homeomorphMulEquivOfEq e rfl

@[simp]
theorem homeomorphMulEquiv_apply (e : X ≃ₜ Y) (x : X) (p : FundamentalGroup X x) :
    homeomorphMulEquiv e x p = mapOfEq e.toContinuousMap rfl p :=
  (rfl)

@[simp]
theorem homeomorphMulEquiv_symm_apply (e : X ≃ₜ Y) (x : X) (q : FundamentalGroup Y (e x)) :
    (homeomorphMulEquiv e x).symm q =
      mapOfEq e.symm.toContinuousMap (e.symm_apply_apply x) q :=
  (rfl)

/-- The fundamental group action of self-homeomorphisms fixing the basepoint. -/
noncomputable def _root_.TauCeti.basedHomeomorphAction (x : X) :
    MulAction.stabilizer (X ≃ₜ X) x →* MulAut (FundamentalGroup X x) where
  toFun f := homeomorphMulEquivOfEq f.val (f.property : f.val x = x)
  map_one' := by
    refine MulEquiv.ext fun a ↦ ?_
    exact (homeomorphMulEquivOfEq_apply (1 : X ≃ₜ X) (rfl : (1 : X ≃ₜ X) x = x) a).trans
      (mapOfEq_id rfl a)
  map_mul' f g := by
    refine MulEquiv.ext fun a ↦ ?_
    let F := f.val.toContinuousMap
    let G := g.val.toContinuousMap
    have hf : F x = x := f.property
    have hg : G x = x := g.property
    have hfg : (F.comp G) x = x := (congrArg F hg).trans hf
    calc
      _ = mapOfEq (F.comp G) hfg a := homeomorphMulEquivOfEq_apply (f.val * g.val) hfg a
      _ = mapOfEq F hf (mapOfEq G hg a) := (mapOfEq_comp F G hg hf a).symm
      _ = _ := ((congrArg (mapOfEq F hf)
        (homeomorphMulEquivOfEq_apply g.val hg a).symm).trans
        (homeomorphMulEquivOfEq_apply f.val hf _).symm)

/-- The based action is the map induced on loops by the given homeomorphism. -/
theorem _root_.TauCeti.basedHomeomorphAction_apply (x : X) (f : MulAction.stabilizer (X ≃ₜ X) x)
    (a : FundamentalGroup X x) :
    TauCeti.basedHomeomorphAction x f a =
      mapOfEq f.val.toContinuousMap (f.property : f.val x = x) a :=
  homeomorphMulEquivOfEq_apply _ _ _

end FundamentalGroup

namespace TauCeti

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

section Subspace

open CategoryTheory Set

/-- Inclusions between nested subspaces commute on fundamental groups after the canonical
homeomorphisms that forget the containing subspace. -/
theorem subspace_inclusion_square {C S T : Set X}
    (hTC : T ⊆ C) (hST : S ⊆ T) (x : X) (hxS : x ∈ S) :
    let S' : Set C := Subtype.val ⁻¹' S
    let T' : Set C := Subtype.val ⁻¹' T
    let eS : S' ≃ₜ S := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun s hs => ⟨⟨s, hTC (hST hs)⟩, rfl⟩)
    let eT : T' ≃ₜ T := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun t ht => ⟨⟨t, hTC ht⟩, rfl⟩)
    let x' : C := ⟨x, hTC (hST hxS)⟩
    GrpCat.ofHom (FundamentalGroup.map
        (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')) ⟨x', hxS⟩) ≫
        (FundamentalGroup.homeomorphMulEquivOfEq eT rfl).toGrpIso.hom =
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl).toGrpIso.hom ≫
        GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion hST) ⟨x, hxS⟩) := by
  intro S' T' eS eT x'
  apply GrpCat.ext
  intro p
  -- Pin the group carriers before unfolding the categorical wrappers: composition simp
  -- cannot infer them through the homeomorphism-induced isomorphisms at nested subtypes.
  change FundamentalGroup.homeomorphMulEquivOfEq eT rfl
      (FundamentalGroup.map (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T'))
        (⟨x', hxS⟩ : S') p) =
    FundamentalGroup.map (ContinuousMap.inclusion hST) ⟨x, hxS⟩
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl p)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    FundamentalGroup.homeomorphMulEquivOfEq_apply,
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')),
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion hST)]
  exact (FundamentalGroup.mapOfEq_comp eT.toContinuousMap
    (ContinuousMap.inclusion (preimage_mono hST : S' ⊆ T')) rfl rfl p).trans
    ((FundamentalGroup.mapOfEq_congr
      (f₂ := (ContinuousMap.inclusion hST).comp eS.toContinuousMap)
      (by ext z; rfl) _ _ p).trans
      (FundamentalGroup.mapOfEq_comp (ContinuousMap.inclusion hST)
        eS.toContinuousMap rfl rfl p).symm)

/-- Inclusion of a nested subspace into its ambient subspace factors through the canonical
homeomorphism that forgets one subtype layer. -/
theorem subspace_subtypeVal_square {C S : Set X}
    (hSC : S ⊆ C) (x : X) (hxS : x ∈ S) :
    let S' : Set C := Subtype.val ⁻¹' S
    let eS : S' ≃ₜ S := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
      (fun s hs => ⟨⟨s, hSC hs⟩, rfl⟩)
    let x' : C := ⟨x, hSC hxS⟩
    GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.subtypeVal S') ⟨x', hxS⟩) =
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl).toGrpIso.hom ≫
        GrpCat.ofHom (FundamentalGroup.map (ContinuousMap.inclusion hSC) ⟨x, hxS⟩) := by
  intro S' eS x'
  apply GrpCat.ext
  intro p
  -- As in the overlap square, expose the induced maps after fixing their group carriers.
  change FundamentalGroup.map (ContinuousMap.subtypeVal S') ⟨x', hxS⟩ p =
    FundamentalGroup.map (ContinuousMap.inclusion hSC) ⟨x, hxS⟩
      (FundamentalGroup.homeomorphMulEquivOfEq eS rfl p)
  rw [FundamentalGroup.homeomorphMulEquivOfEq_apply,
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.inclusion hSC),
    ← FundamentalGroup.mapOfEq_rfl (ContinuousMap.subtypeVal S')]
  -- The canonical homeomorphism forgets the outer subtype, so composing it with
  -- inclusion is definitionally the subtype-value map.
  exact (FundamentalGroup.mapOfEq_comp (ContinuousMap.inclusion hSC)
    eS.toContinuousMap rfl rfl p).symm

end Subspace

end FundamentalGroup

end TauCeti
