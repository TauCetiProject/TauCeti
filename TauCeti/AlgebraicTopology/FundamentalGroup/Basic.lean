/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Basic
public import TauCeti.Topology.Homeomorph.Cast

import TauCeti.CategoryTheory.Groupoid.SingleObj
import TauCeti.Topology.Homotopy.Path

/-!
# Basic results on fundamental groups

This file records the general transport facts about the basepoint-adjusted induced map
`FundamentalGroup.mapOfEq`, and when a map induced on fundamental groups is trivial: a
characterization of trivial range loop by loop, and the basic consequences of triviality of the
*source* fundamental group.

`TauCeti.FundamentalGroup.map_range_eq_bot_iff` was extracted from the proof of
`semilocallySimplyConnectedAt_iff_range_eq_bot` in
`TauCeti/AlgebraicTopology/SemilocallySimplyConnected/On.lean`, which is adapted from the Mathlib
drafts [#31449](https://github.com/leanprover-community/mathlib4/pull/31449),
[#31576](https://github.com/leanprover-community/mathlib4/pull/31576), and
[#38292](https://github.com/leanprover-community/mathlib4/pull/38292) by Kim Morrison.

## Main declarations

* `FundamentalGroup.map_id`: the identity induces the identity homomorphism.
* `FundamentalGroup.map_comp`: induced maps preserve composition.
* `FundamentalGroup.ker_map_le_ker_map_comp`, `FundamentalGroup.ker_map_comp_of_injective`: the
  kernel of an induced map grows under composition with a further map, and it does not change if
  that map is injective on fundamental groups.
* `FundamentalGroup.toPath_fromPath`: converting a loop homotopy class to `FundamentalGroup` and
  back is the identity.
* `Path.Homotopic.Quotient.asHom_fromPath` identifies the underlying groupoid arrow of a loop
  class in the fundamental group.
* `FundamentalGroup.fromPath_mk_out`: every element of the fundamental group is the class of a
  chosen representative loop.
* `Subgroup.loops`: loops representing the nontrivial elements of a subgroup of `π₁(X, x)`.
* `FundamentalGroup.fromPath_mk_eq_one_iff`: the class of a loop is trivial exactly when the loop
  is nullhomotopic.
* `FundamentalGroup.mapOfEq_comp`: the induced map of a composite is the composite of the
  induced maps.
* `FundamentalGroup.mapOfEq_rfl`: along the reflexivity proof, `mapOfEq` is `map`.
* `FundamentalGroup.ker_mapOfEq`: `mapOfEq` and `map` have the same kernel.
* `FundamentalGroup.mapOfEq_id`: the identity map induces the identity under `mapOfEq`.
* `FundamentalGroup.mapOfEq_congr`: `mapOfEq` depends only on the underlying continuous map.
* `FundamentalGroup.mulEquivCast_apply_eq_mapOfEq`: transport along an equality of indices of a
  family of pointed spaces is induced by the cast homeomorphism.
* `ContinuousMap.mapOfEq_fromPath_mk`: the induced map sends the class of a loop to the class
  of its image.
* `FundamentalGroup.mapOfEq_fromPath_eq_one_iff`: the induced map kills the class of a loop
  exactly when the image of the loop is nullhomotopic.
* `FundamentalGroup.mapOfEq_fromPath_trans_symm`: the induced map on the class of a loop which runs
  along two paths and back along a third.
* `FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id`: the induced map of a map whose composite
  with `f` is the identity undoes the induced map of `f`.
* `FundamentalGroup.fromPath_cast_map_refl`: the image of a constant path class is the trivial
  loop class.
* `TauCeti.FundamentalGroup.map_range_eq_bot_iff`: the induced map has trivial range exactly
  when every loop at the basepoint becomes nullhomotopic in the target.
* `TauCeti.FundamentalGroup.map_range_eq_bot_of_subsingleton`: if the source fundamental group
  is subsingleton, the range of any induced map from it is trivial.
* `TauCeti.FundamentalGroup.map_range_le_of_subsingleton`: if the source fundamental group is
  subsingleton, any induced-map range lies in any target subgroup.
* `TauCeti.FundamentalGroup.map_range_le_of_simplyConnectedSpace`: a simply connected domain has
  induced-map range contained in any target subgroup.
* `TauCeti.FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton`: the same triviality for the
  basepoint-transported induced map `FundamentalGroup.mapOfEq`.
* `TauCeti.FundamentalGroup.mapOfEq_range_eq_of_subsingleton`: two such transported induced maps
  into the same `π₁(X, x)` have the same range.
* `TauCeti.FundamentalGroup.mapOfEq_comp_eq_of_mapOfEq_eq`: maps inducing the same homomorphism
  on fundamental groups still do after precomposition with any pointed map.
* `TauCeti.FundamentalGroup.mk_map_comp_eq_of_mapOfEq_eq`: two maps inducing the same
  homomorphism on fundamental groups agree, in the fundamental groupoid of the target, on the
  class of every path `α₀ · p · α₁⁻¹` through the basepoint.
* `TauCeti.subsingleton_fundamentalGroup_iff`: the fundamental group at a basepoint is trivial
  exactly when every loop there is nullhomotopic.
* `Path.homotopic_refl_of_forall_mem_of_subsingleton`: a loop lying in a set whose fundamental
  group at the basepoint is trivial is nullhomotopic.
* `TauCeti.exists_functor_map_asHom_eq`: a homomorphism out of the fundamental group at a
  basepoint extends to a functor from the fundamental groupoid.
* `TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup`: a path-connected space whose
  fundamental group at one basepoint is trivial is simply connected.
* `ContinuousMap.simplyConnectedSpace_of_surjective_fundamentalGroupMap`: simple connectedness
  descends along a continuous surjection that is surjective on fundamental groups.
* `TauCeti.nontrivial_fundamentalGroup_of_not_simplyConnectedSpace`: a path-connected space that is
  not simply connected has a nontrivial fundamental group at every basepoint.
-/

public section

open CategoryTheory

namespace FundamentalGroup

/-- The identity map induces the identity homomorphism on fundamental groups. -/
@[simp]
theorem map_id {X : Type*} [TopologicalSpace X] (x : X) :
    map (ContinuousMap.id X) x = MonoidHom.id _ := by
  ext ⟨p⟩ : 1
  -- Mapping a representative path by the identity preserves the path and its endpoints.
  induction p using Path.Homotopic.Quotient.ind
  rfl

/-- The map on fundamental groups induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    map (g.comp f) x = (map g (f x)).comp (map f x) :=
  MonoidHom.ext fun p ↦ End.ext (FundamentalGroupoid.map_comp_map g f p.asHom)

/-- A loop killed by `f` is killed by every composite `g ∘ f`. -/
theorem ker_map_le_ker_map_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    (map f x).ker ≤ (map (g.comp f) x).ker := by
  rw [map_comp, ← MonoidHom.comap_ker]
  exact MonoidHom.ker_le_comap _ _

/-- If `g` is injective on fundamental groups at `f x`, then `g ∘ f` and `f` kill the same loops
at `x`. -/
theorem ker_map_comp_of_injective {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {g : C(Y, Z)} {f : C(X, Y)} {x : X}
    (hg : Function.Injective (map g (f x))) :
    (map (g.comp f) x).ker = (map f x).ker := by
  rw [map_comp, MonoidHom.ker_comp_of_injective _ _ hg]

/-- Converting a path-homotopy class of loops to the fundamental group and back is the identity. -/
@[simp]
theorem toPath_fromPath {X : Type*} [TopologicalSpace X] {x : X}
    (q : Path.Homotopic.Quotient x x) :
    toPath (fromPath q) = q :=
  rfl

end FundamentalGroup

/-- A loop class gives the same arrow in the fundamental groupoid whether read directly or
through the fundamental group. -/
@[simp]
theorem Path.Homotopic.Quotient.asHom_fromPath {X : Type*} [TopologicalSpace X] {x : X}
    (q : Path.Homotopic.Quotient x x) :
    (FundamentalGroup.fromPath q).asHom = FundamentalGroupoid.fromPath q :=
  congrArg FundamentalGroupoid.fromPath (FundamentalGroup.toPath_fromPath q)

namespace FundamentalGroup

/-- Every element of the fundamental group is the class of a chosen representative loop. -/
@[simp]
theorem fromPath_mk_out {X : Type*} [TopologicalSpace X] {x : X} (g : FundamentalGroup X x) :
    fromPath (Path.Homotopic.Quotient.mk (Quotient.out (toPath g))) = g :=
  congrArg End.of (Quotient.out_eq _)

/-- Loops representing the nontrivial elements of a subgroup `P` of `π₁(X, x)`. For the trivial
subgroup there are none. -/
noncomputable def _root_.Subgroup.loops {X : Type*} [TopologicalSpace X] {x : X}
    (P : Subgroup (FundamentalGroup X x)) (g : {g : FundamentalGroup X x // g ∈ P ∧ g ≠ 1}) :
    Path x x :=
  Quotient.out (toPath g.val)

/-- The loop `P.loops g` represents `g`. -/
@[simp]
theorem _root_.Subgroup.fromPath_loops {X : Type*} [TopologicalSpace X] {x : X}
    (P : Subgroup (FundamentalGroup X x)) (g : {g : FundamentalGroup X x // g ∈ P ∧ g ≠ 1}) :
    fromPath (Path.Homotopic.Quotient.mk (P.loops g)) = g.val :=
  fromPath_mk_out _

/-- **A loop class is trivial exactly when the loop is nullhomotopic.** The class of a loop `q`
in the fundamental group is `1` if and only if `q` is homotopic, relative to its endpoints, to
the constant path. -/
theorem fromPath_mk_eq_one_iff {X : Type*} [TopologicalSpace X] {x : X} (q : Path x x) :
    fromPath (Path.Homotopic.Quotient.mk q) = 1 ↔ q.Homotopic (Path.refl x) := by
  rw [one_def, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.eq]
  exact ⟨congrArg toPath, congrArg fromPath⟩

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y} {z : Z}

/-- The maps induced on fundamental groups by two continuous maps compose to the map induced by
their composite: `mapOfEq g hg (mapOfEq f hf p) = mapOfEq (g.comp f) _ p`. -/
theorem mapOfEq_comp (g : C(Y, Z)) (f : C(X, Y)) (hf : f x = y) (hg : g y = z)
    (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) =
      -- `mapOfEq` takes the basepoint equality as an explicit parameter, so the `show` must
      -- spell out the composite equality `(g.comp f) x = z`, which `hf` and `hg` state only
      -- after routing through the intermediate basepoint `y`.
      FundamentalGroup.mapOfEq (g.comp f)
        (show (g.comp f) x = z by rw [ContinuousMap.comp_apply, hf, hg]) p := by
  simp only [FundamentalGroup.mapOfEq_apply]
  rw [Path.Homotopic.Quotient.map_cast, Path.Homotopic.Quotient.cast_cast,
    ← Path.Homotopic.Quotient.map_comp]

/-- Transporting the target basepoint along the reflexivity proof does nothing: `mapOfEq f rfl`
is Mathlib's `FundamentalGroup.map f x`.

This is the comparison needed whenever a statement phrased with a general basepoint equation
`f x = y` is applied to a lifting criterion phrased at the basepoint `f x` itself. -/
@[simp]
theorem mapOfEq_rfl (f : C(X, Y)) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  ext γ
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl _

/-- Transporting the target basepoint does not change the kernel of the induced map. -/
@[simp]
theorem ker_mapOfEq (f : C(X, Y)) (h : f x = y) :
    (FundamentalGroup.mapOfEq f h).ker = (FundamentalGroup.map f x).ker := by
  subst h
  rw [mapOfEq_rfl]

/-- The map induced on fundamental groups by the identity continuous map is the identity. -/
@[simp]
theorem mapOfEq_id (h : (ContinuousMap.id X) x = x) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq (ContinuousMap.id X) h p = p := by
  have h1 : FundamentalGroup.mapOfEq (ContinuousMap.id X) h p =
      FundamentalGroup.mapOfEq (ContinuousMap.id X)
        (rfl : (ContinuousMap.id X) x = (ContinuousMap.id X) x) p := by
    rfl
  have h2 : FundamentalGroup.mapOfEq (ContinuousMap.id X)
      (rfl : (ContinuousMap.id X) x = (ContinuousMap.id X) x) p = p := by
    rw [mapOfEq_rfl (f := ContinuousMap.id X), map_id]
    rfl
  exact h1.trans h2

/-- The induced map `mapOfEq` depends only on the underlying continuous map, not on the chosen
proof of the basepoint equation: two equal continuous maps induce the same map. -/
theorem mapOfEq_congr {f₁ f₂ : C(X, Y)} (hfe : f₁ = f₂) (h₁ : f₁ x = y) (h₂ : f₂ x = y)
    (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f₁ h₁ p = FundamentalGroup.mapOfEq f₂ h₂ p := by
  subst hfe
  rfl

/-- For a family of pointed spaces, transporting a fundamental group along an equality of indices
is the map induced by the homeomorphism `Homeomorph.cast` between the members. -/
theorem mulEquivCast_apply_eq_mapOfEq {ι : Type*} (W : ι → Type*) [∀ i, TopologicalSpace (W i)]
    (w : ∀ i, W i) {i j : ι} (h : i = j) (g : FundamentalGroup (W i) (w i)) :
    MulEquiv.cast (M := fun i => FundamentalGroup (W i) (w i)) h g =
      mapOfEq (Homeomorph.cast W h).toContinuousMap
        (by simpa using Homeomorph.cast_apply_pi W w h) g := by
  subst h
  exact ((mapOfEq_congr (f₂ := ContinuousMap.id _) (by ext; simp) _ rfl g).trans
    (mapOfEq_id rfl g)).symm

/-- Two factorizations of the same composite induce the same map on fundamental groups. -/
theorem mapOfEq_mapOfEq_eq_mapOfEq {A B D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace D] {a : A} {b : B} {d : D} {f : C(A, B)}
    {g : C(B, D)} {k : C(A, D)} (h : g.comp f = k) (hf : f a = b) (hg : g b = d) (hk : k a = d)
    (p : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) =
      FundamentalGroup.mapOfEq k hk p := by
  rw [FundamentalGroup.mapOfEq_comp]
  exact FundamentalGroup.mapOfEq_congr h _ _ p

/-- **Functoriality of the image**: if `k` factors as `g ∘ f`, the image of `π₁` under `k` lies in
the image under `g`. No hypothesis beyond continuity is needed. -/
theorem range_mapOfEq_le_of_comp_eq {A B D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace D] {a : A} {b : B} {d : D} {f : C(A, B)} {g : C(B, D)} {k : C(A, D)}
    (h : g.comp f = k) (hf : f a = b) (hg : g b = d) (hk : k a = d) :
    (FundamentalGroup.mapOfEq k hk).range ≤ (FundamentalGroup.mapOfEq g hg).range := by
  rintro _ ⟨γ, rfl⟩
  exact ⟨FundamentalGroup.mapOfEq f hf γ, mapOfEq_mapOfEq_eq_mapOfEq h hf hg hk γ⟩

/-- Two factorizations of the same map through different spaces induce the same map on
fundamental groups. -/
theorem mapOfEq_mapOfEq_eq_mapOfEq_mapOfEq {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] {a : A} {b : B} {c : C}
    {d : D} {f₁ : C(A, B)} {g₁ : C(B, D)} {f₂ : C(A, C)} {g₂ : C(C, D)}
    (h : g₁.comp f₁ = g₂.comp f₂) (hf₁ : f₁ a = b) (hg₁ : g₁ b = d)
    (hf₂ : f₂ a = c) (hg₂ : g₂ c = d) (p : FundamentalGroup A a) :
    FundamentalGroup.mapOfEq g₁ hg₁ (FundamentalGroup.mapOfEq f₁ hf₁ p) =
      FundamentalGroup.mapOfEq g₂ hg₂ (FundamentalGroup.mapOfEq f₂ hf₂ p) := by
  rw [FundamentalGroup.mapOfEq_comp, FundamentalGroup.mapOfEq_comp]
  exact FundamentalGroup.mapOfEq_congr h _ _ p

/-- The induced map `mapOfEq f h` sends the class of a loop `q` at `x` to the class of the image of
`q` under `f`, read as a loop at `y` along `h : f x = y`. -/
theorem _root_.ContinuousMap.mapOfEq_fromPath_mk (f : C(X, Y)) (h : f x = y) (q : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((q.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.asHom_fromPath,
    Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]

/-- **A loop is killed exactly when its image is nullhomotopic.** The induced map `mapOfEq f h`
sends the class of a loop `q` to `1` if and only if the image of `q` under `f` is homotopic,
relative to its endpoints, to the constant path. -/
theorem mapOfEq_fromPath_eq_one_iff (f : C(X, Y)) (h : f x = y) (q : Path x x) :
    FundamentalGroup.mapOfEq f h
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) = 1 ↔
      (q.map f.continuous).Homotopic (Path.refl (f x)) := by
  subst h
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl,
    ← Path.Homotopic.Quotient.mk_map]
  exact fromPath_mk_eq_one_iff _

/-- The homomorphism induced by a pointed map on the class of a loop written as `p · q · r⁻¹`. -/
theorem mapOfEq_fromPath_trans_symm (f : C(X, Y)) {a₁ a₂ : X} (hf : f x = y)
    (p : Path.Homotopic.Quotient x a₁) (q : Path.Homotopic.Quotient a₁ a₂)
    (r : Path.Homotopic.Quotient x a₂) :
    mapOfEq f hf (fromPath (p.trans (q.trans r.symm))) =
      fromPath (((p.map f).cast hf.symm rfl).trans
        ((q.map f).trans ((r.map f).cast hf.symm rfl).symm)) := by
  subst hf
  induction p, q using Path.Homotopic.Quotient.ind₂ with | mk p q => ?_
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  rw [mapOfEq_apply]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map, Path.map_trans,
    Path.map_symm]

/-- If `g ∘ f` is the identity, then the induced map of `g` undoes the induced map of `f`. -/
theorem mapOfEq_mapOfEq_of_comp_eq_id (g : C(Y, X)) (f : C(X, Y)) (hf : f x = y) (hg : g y = x)
    (hgf : g.comp f = ContinuousMap.id X) (p : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq g hg (FundamentalGroup.mapOfEq f hf p) = p := by
  rw [mapOfEq_comp g f hf hg]
  exact (mapOfEq_congr hgf _ rfl p).trans (mapOfEq_id rfl p)

/-- The image of a constant path class, read as a loop at the image of its point, is trivial. -/
@[simp]
theorem fromPath_cast_map_refl (f : C(X, Y)) (h : y = f x) :
    fromPath (((Path.Homotopic.Quotient.refl x).map f).cast h h) = 1 := by
  subst h
  rfl

end FundamentalGroup

namespace TauCeti

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
variable {A : Type*} [TopologicalSpace A]

/-- The induced homomorphism sends a loop in the fundamental groupoid to its image
under the induced functor. -/
@[simp]
theorem _root_.ContinuousMap.fundamentalGroupMap_of {Y : Type*} [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (p : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x) :
    FundamentalGroup.map f x (.of p) =
      End.of (X := FundamentalGroupoid.mk (f x)) ((FundamentalGroupoid.map f).map p) :=
  End.ext ((FundamentalGroup.map_apply_asHom _ _ _).trans
    (FundamentalGroupoid.map_map _ p).symm)

/-- Mapping a loop class represented by a path is represented by mapping that path. -/
theorem FundamentalGroup.map_fromPath {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (base : X)
    (q : Path base base) :
    _root_.FundamentalGroup.map f base
        (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map f.continuous)) := by
  simp only [← Path.Homotopic.Quotient.mk''_eq_mk]
  rfl

/-- **The induced map is trivial exactly loop by loop.** The map on fundamental groups induced by
`f` has trivial range if and only if every loop at the basepoint becomes nullhomotopic after
applying `f`. -/
theorem FundamentalGroup.map_range_eq_bot_iff {Y : Type*} [TopologicalSpace Y] (f : C(X, Y))
    (base : X) :
    (_root_.FundamentalGroup.map f base).range = ⊥ ↔
      ∀ γ : Path base base, (γ.map f.continuous).Homotopic (Path.refl (f base)) := by
  rw [MonoidHom.range_eq_bot_iff]
  constructor
  · intro h γ
    have h_map : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ := by
      simp only [Path.Homotopic.Quotient.mk''_eq_mk]
      rw [← FundamentalGroup.map_fromPath f base γ, h]
      simp only [one_apply, _root_.FundamentalGroup.one_def,
        Path.Homotopic.Quotient.mk_refl]
    exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mp (congrArg End.asHom h_map)
  · intro h
    ext ⟨p⟩ : 1
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep p
    have hnull : _root_.FundamentalGroup.fromPath ⟦γ.map f.continuous⟧ =
        _root_.FundamentalGroup.fromPath ⟦Path.refl (f base)⟧ :=
      congrArg End.of ((FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mpr (h γ))
    simp only [Path.Homotopic.Quotient.mk''_eq_mk] at hnull ⊢
    rw [FundamentalGroup.map_fromPath f base γ, hnull]
    simp only [one_apply, _root_.FundamentalGroup.one_def,
      Path.Homotopic.Quotient.mk_refl]

/-- If the source fundamental group is subsingleton, the range of any induced map from it is
trivial. -/
@[simp]
theorem FundamentalGroup.map_range_eq_bot_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) :
    (_root_.FundamentalGroup.map f a₀).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.map f a₀).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.map f a₀).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _

/-- A simply connected domain has trivial induced fundamental-group range. -/
theorem FundamentalGroup.map_range_eq_bot_of_simplyConnectedSpace [SimplyConnectedSpace A]
    (f : C(A, X)) (a₀ : A) : (_root_.FundamentalGroup.map f a₀).range = ⊥ :=
  FundamentalGroup.map_range_eq_bot_of_subsingleton f

/-- If the source fundamental group is subsingleton, its induced-map range lies in any target
subgroup. -/
theorem FundamentalGroup.map_range_le_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X))
    (H : Subgroup (_root_.FundamentalGroup X (f a₀))) :
    (_root_.FundamentalGroup.map f a₀).range ≤ H := by
  rw [FundamentalGroup.map_range_eq_bot_of_subsingleton f]
  exact bot_le

/-- If the source fundamental group is subsingleton, the range of the induced map transported to
a prescribed target basepoint is trivial. -/
@[simp]
theorem FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] (f : C(A, X)) {x : X} (h : f a₀ = x) :
    (_root_.FundamentalGroup.mapOfEq f h).range = ⊥ := by
  have : Subsingleton ((_root_.FundamentalGroup.mapOfEq f h).range) :=
    (Set.subsingleton_coe _).mpr ((_root_.FundamentalGroup.mapOfEq f h).subsingleton_coe_range)
  exact Subgroup.eq_bot_of_subsingleton _

/-- Two maps into `X` from spaces whose fundamental groups are subsingletons, transported to a
common basepoint `x`, have the same (trivial) range in `π₁(X, x)`. For instance two simply
connected covers of `X` recover the same subgroup. -/
theorem FundamentalGroup.mapOfEq_range_eq_of_subsingleton
    [Subsingleton (_root_.FundamentalGroup A a₀)] [Subsingleton (_root_.FundamentalGroup E e₀)]
    (f : C(A, X)) (g : C(E, X)) {x : X} (hf : f a₀ = x) (hg : g e₀ = x) :
    (_root_.FundamentalGroup.mapOfEq f hf).range =
      (_root_.FundamentalGroup.mapOfEq g hg).range := by
  rw [FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton,
    FundamentalGroup.mapOfEq_range_eq_bot_of_subsingleton]

/-- Two maps `f g : X → Y` inducing the same homomorphism on `π₁(X, x₀)` still do after
precomposition with any map `e : A → X` sending `a₀` to `x₀`. -/
theorem FundamentalGroup.mapOfEq_comp_eq_of_mapOfEq_eq {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} {a₀ : A} {x₀ : X} {y₀ : Y} (e : C(A, X)) (he : e a₀ = x₀) (hf : f x₀ = y₀)
    (hg : g x₀ = y₀)
    (hfg : _root_.FundamentalGroup.mapOfEq f hf = _root_.FundamentalGroup.mapOfEq g hg) :
    _root_.FundamentalGroup.mapOfEq (f.comp e) (x := a₀) (by simp [he, hf]) =
      _root_.FundamentalGroup.mapOfEq (g.comp e) (y := y₀) (by simp [he, hg]) := by
  ext p
  rw [← _root_.FundamentalGroup.mapOfEq_comp f e he hf,
    ← _root_.FundamentalGroup.mapOfEq_comp g e he hg, hfg]

/-- Two maps `f` and `g` with `g x₀ = f x₀` inducing the same homomorphism on `π₁(X, x₀)` agree,
up to the identification of `g x₀` with `f x₀`, on the class of every path `α₀ · p · α₁⁻¹`. -/
theorem FundamentalGroup.mk_map_comp_eq_of_mapOfEq_eq {Y : Type*} [TopologicalSpace Y]
    {f g : C(X, Y)} {x₀ a b : X} (hg : g x₀ = f x₀)
    (hfg : _root_.FundamentalGroup.mapOfEq f rfl = _root_.FundamentalGroup.mapOfEq g hg)
    (α₀ : Path x₀ a) (p : Path a b) (α₁ : Path x₀ b) :
    (Path.Homotopic.Quotient.mk (α₀.map f.continuous) : FundamentalGroupoid.mk (f x₀) ⟶ _) ≫
      (Path.Homotopic.Quotient.mk (p.map f.continuous) : FundamentalGroupoid.mk (f a) ⟶ _) ≫
      inv (Path.Homotopic.Quotient.mk (α₁.map f.continuous) : FundamentalGroupoid.mk (f x₀) ⟶ _) =
    eqToHom congr(FundamentalGroupoid.mk $(hg.symm)) ≫
      ((Path.Homotopic.Quotient.mk (α₀.map g.continuous) : FundamentalGroupoid.mk (g x₀) ⟶ _) ≫
      (Path.Homotopic.Quotient.mk (p.map g.continuous) : FundamentalGroupoid.mk (g a) ⟶ _) ≫
      inv (Path.Homotopic.Quotient.mk (α₁.map g.continuous) :
        FundamentalGroupoid.mk (g x₀) ⟶ _)) ≫
      eqToHom congr(FundamentalGroupoid.mk $hg) := by
  -- The loop `α₀ · p · α₁⁻¹` at `x₀`, and its images under `f` and `g`.
  let L : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀ :=
    (Path.Homotopic.Quotient.mk α₀ : FundamentalGroupoid.mk x₀ ⟶ _) ≫
      (Path.Homotopic.Quotient.mk p : FundamentalGroupoid.mk a ⟶ _) ≫
      inv (Path.Homotopic.Quotient.mk α₁ : FundamentalGroupoid.mk x₀ ⟶ _)
  have hmap (k : C(X, Y)) :
      FundamentalGroupoid.fromPath (x₀ := k x₀) (Path.Homotopic.Quotient.map L k) =
        (Path.Homotopic.Quotient.mk (α₀.map k.continuous) : FundamentalGroupoid.mk (k x₀) ⟶ _) ≫
        (Path.Homotopic.Quotient.mk (p.map k.continuous) : FundamentalGroupoid.mk (k a) ⟶ _) ≫
        inv (Path.Homotopic.Quotient.mk (α₁.map k.continuous) :
          FundamentalGroupoid.mk (k x₀) ⟶ _) := by
    -- `Path.Homotopic.Quotient.map L k` is the image of `L` under the functor `map k`, whose
    -- source and target objects `mk (k x₀)` are those of `(map k).obj (mk x₀)` by definition.
    change (FundamentalGroupoid.map k).map L = _
    simp only [L, Functor.map_comp, Functor.map_inv]
    simp only [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map]
    -- Both sides now agree as morphisms; only their implicit objects `(map k).obj (mk v)` and
    -- `mk (k v)` differ, and these are equal by definition.
    rfl
  have h := congrArg CategoryTheory.End.asHom <|
    DFunLike.congr_fun hfg (_root_.FundamentalGroup.fromArrow L)
  simp only [_root_.FundamentalGroup.mapOfEq_apply] at h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl, ← FundamentalGroupoid.conj_eqToHom] at h
  rw [← hmap f, ← hmap g]
  exact h

/-- A simply connected domain has induced fundamental-group range contained in any target
subgroup. -/
theorem FundamentalGroup.map_range_le_of_simplyConnectedSpace [SimplyConnectedSpace A]
    (f : C(A, X)) (a₀ : A) (H : Subgroup (_root_.FundamentalGroup X (f a₀))) :
    (_root_.FundamentalGroup.map f a₀).range ≤ H :=
  FundamentalGroup.map_range_le_of_subsingleton f H

/-- **The fundamental group is trivial exactly when every loop is nullhomotopic**: the fundamental
group at `x` is a subsingleton if and only if every loop at `x` is homotopic, relative to its
endpoints, to the constant loop. -/
theorem subsingleton_fundamentalGroup_iff {x : X} :
    Subsingleton (_root_.FundamentalGroup X x) ↔ ∀ γ : Path x x, γ.Homotopic (Path.refl x) := by
  refine ⟨fun _ γ ↦ ?_, fun h ↦ ⟨fun g g' ↦ ?_⟩⟩
  · simpa using (FundamentalGroup.map_range_eq_bot_iff (ContinuousMap.id X) x).1
      (FundamentalGroup.map_range_eq_bot_of_subsingleton _) γ
  -- Every element is the class of a loop, and every loop is in the class of the constant loop.
  have key (g : _root_.FundamentalGroup X x) :
      g = _root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) := by
    rw [← FundamentalGroup.fromPath_mk_out g]
    exact congrArg _ (Quotient.sound (h _))
  rw [key g, key g']

/-- **A loop in a set with trivial fundamental group is nullhomotopic.** If a loop `γ` at `x` lies
in a set `s` whose fundamental group at `x` is trivial, then `γ` is homotopic, relative to its
endpoints, to the constant loop. -/
theorem _root_.Path.homotopic_refl_of_forall_mem_of_subsingleton {s : Set X} {x : s}
    [Subsingleton (_root_.FundamentalGroup s x)] (γ : Path x.val x.val) (hγ : ∀ t, γ t ∈ s) :
    γ.Homotopic (Path.refl x.val) := by
  have h := (subsingleton_fundamentalGroup_iff.1 ‹_› (γ.codRestrict hγ)).map
    ⟨_, continuous_subtypeVal⟩
  rwa [Path.map_codRestrict, Path.map_refl] at h

/-- **A path-connected space with a trivial fundamental group is simply connected.** It suffices
that the fundamental group at a single basepoint is trivial. -/
theorem simplyConnectedSpace_of_subsingleton_fundamentalGroup [PathConnectedSpace X] (x : X)
    [Subsingleton (_root_.FundamentalGroup X x)] : SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨‹_›, fun y γ ↦ ?_⟩
  have : Subsingleton (_root_.FundamentalGroup X y) :=
    (_root_.FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x y)).symm.injective.subsingleton
  exact subsingleton_fundamentalGroup_iff.1 this γ

/-- **A path-connected space that is not simply connected has a nontrivial fundamental group at
every basepoint.** -/
theorem nontrivial_fundamentalGroup_of_not_simplyConnectedSpace {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (h : ¬ SimplyConnectedSpace X) (x : X) :
    Nontrivial (_root_.FundamentalGroup X x) := by
  have hns : ¬ Subsingleton (_root_.FundamentalGroup X x) := fun hs =>
    h (simplyConnectedSpace_of_subsingleton_fundamentalGroup x)
  exact not_subsingleton_iff_nontrivial.mp hns

/-- The target of a continuous surjection from a simply connected space is simply connected
if the induced map on fundamental groups at one basepoint is surjective. -/
theorem _root_.ContinuousMap.simplyConnectedSpace_of_surjective_fundamentalGroupMap
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace X]
    (f : C(X, Y)) (hf : Function.Surjective f) (x : X)
    (hπ : Function.Surjective (_root_.FundamentalGroup.map f x)) : SimplyConnectedSpace Y := by
  have : PathConnectedSpace Y := hf.pathConnectedSpace f.continuous
  have : Subsingleton (_root_.FundamentalGroup Y (f x)) := hπ.subsingleton
  exact simplyConnectedSpace_of_subsingleton_fundamentalGroup (f x)

variable {K : Type*} [Monoid K]

/-- For any topological space `Y`, a monoid homomorphism `f` from the fundamental group at a
basepoint `y` to a monoid `K` extends to a functor from the fundamental groupoid of `Y` to the
one-object category on the units of `K`: the functor sends the based loops `g.asHom` to the image
of `g` in the units. The space need not be path connected. -/
theorem exists_functor_map_asHom_eq {Y : Type*} [TopologicalSpace Y]
    (y : Y) (f : FundamentalGroup Y y →* K) :
    ∃ F : FundamentalGroupoid Y ⥤ SingleObj Kˣ,
      ∀ g : FundamentalGroup Y y, F.map g.asHom = f.toHomUnits g := by
  classical
  let b := FundamentalGroupoid.mk y
  -- On the path component of `y`, conjugate by a chosen path from the basepoint; elsewhere send
  -- every morphism to `1`. The chosen path at the basepoint itself is the identity.
  let τ (z : FundamentalGroupoid Y) (h : Nonempty (b ⟶ z)) : b ⟶ z :=
    if hz : z = b then eqToHom hz.symm else h.some
  have hτ (h : Nonempty (b ⟶ b)) : τ b h = 𝟙 _ := by simp [τ]
  refine ⟨Groupoid.functorOfEndHomDisconnected b τ f.toHomUnits, fun g ↦ ?_⟩
  have h₀ : Nonempty (b ⟶ b) := ⟨𝟙 _⟩
  rw [Groupoid.functorOfEndHomDisconnected_map _ _ _ _ h₀]
  -- Both conjugating paths are the identity at the basepoint, so the conjugated loop is `g`.
  refine congrArg f.toHomUnits (End.ext ?_)
  -- The two endpoints of `g.asHom` are the basepoint, written once as `b` and once as `mk y`.
  change τ b h₀ ≫ g.asHom ≫ inv (τ (FundamentalGroupoid.mk y) _) = g.asHom
  -- The target endpoint of `g.asHom` is also the basepoint `b`.
  rw [hτ h₀, IsIso.inv_id, Category.id_comp, Category.comp_id]

end TauCeti
