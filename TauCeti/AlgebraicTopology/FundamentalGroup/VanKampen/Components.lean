/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.FundamentalGroup.VanKampen.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout
import TauCeti.CategoryTheory.Groupoid.SingleObj

/-!
# Van Kampen with a disconnected intersection

Suppose that the interiors of two sets cover a space. Fix a basepoint in the intersection.
A loop which goes out in the first set and returns in the second records the path component
where it changes sets. The base component contributes the identity.

The homomorphism `TauCeti.vanKampenComponentHom` reads these letters in the free group on
the other path components. For path-connected pieces it is onto, and its kernel is the
normal closure of the images of the two fundamental groups. In particular, the canonical
map from their free product is onto exactly when the overlap is path connected.

We use the groupoid pushout in the form `TauCeti.FundamentalGroupoid.glueTwo`. As in
`TauCeti.AlgebraicTopology.FundamentalGroupoid.Circle`, the two pieces carry difference
functors to a one-object groupoid. Labelling entire path components makes the functors
agree on the overlap, even when it has infinitely many components.

## References

* R. Brown, *Topology and Groupoids*, 3rd ed., Sections 6.7–6.8.
-/

public section

noncomputable section

open CategoryTheory Set
open FundamentalGroupoid (mk)
open scoped Monoid.Coprod

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}

namespace VanKampen

private abbrev leg (S : Set X) := FundamentalGroupoid.map (ContinuousMap.subtypeVal S)

private abbrev pt {S : Set X} {y : X} (hy : y ∈ S) := mk (⟨y, hy⟩ : S)

private lemma map_of {S : Set X} (hx : x ∈ S) (p : pt hx ⟶ pt hx) :
    FundamentalGroup.map (ContinuousMap.subtypeVal S) ⟨x, hx⟩ (.of p) =
      End.of (X := mk x) ((leg S).map p) :=
  End.ext ((FundamentalGroup.map_apply_asHom _ _ _).trans
    (FundamentalGroupoid.map_map _ p).symm)

private abbrev Letters (hxA : x ∈ A) (hxB : x ∈ B) :=
  {c : ZerothHomotopy ↥(A ∩ B) // c ≠ .mk ⟨x, mem_inter hxA hxB⟩}

variable (hxA : x ∈ A) (hxB : x ∈ B)

open Classical in
private def letter (c : ZerothHomotopy ↥(A ∩ B)) : FreeGroup (Letters hxA hxB) :=
  if h : c ≠ .mk ⟨x, mem_inter hxA hxB⟩ then FreeGroup.of ⟨c, h⟩ else 1

open Classical in
private def weight (y : FundamentalGroupoid A) : FreeGroup (Letters hxA hxB) :=
  if h : y.as.val ∈ B then letter hxA hxB (.mk ⟨y.as.val, y.as.property, h⟩) else 1

private lemma weight_inter {y : X} (hyA : y ∈ A) (hyB : y ∈ B) :
    weight hxA hxB (pt hyA) = letter hxA hxB (.mk ⟨y, hyA, hyB⟩) :=
  dite_eq_left hyB

@[simp]
private lemma weight_base : weight hxA hxB (pt hxA) = 1 := by
  rw [weight_inter hxA hxB hxA hxB]
  simp [letter]

private lemma compatible :
    FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left) ⋙
        SingleObj.differenceFunctor (weight hxA hxB) =
    FundamentalGroupoid.map (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B)) ⋙
        SingleObj.differenceFunctor (fun _ ↦ (1 : FreeGroup (Letters hxA hxB))) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b f ↦ ?_
  obtain ⟨p, -⟩ := Quotient.exists_rep (f : Path.Homotopic.Quotient a.as b.as)
  have hw (z : FundamentalGroupoid ↥(A ∩ B)) :
      weight hxA hxB ((FundamentalGroupoid.map
        (ContinuousMap.inclusion inter_subset_left)).obj z) =
        letter hxA hxB (.mk z.as) := weight_inter hxA hxB z.as.property.1 z.as.property.2
  simp only [Functor.comp_map, SingleObj.differenceFunctor_map, hw, ZerothHomotopy.sound p,
    mul_inv_cancel, eqToHom_refl, Category.id_comp, Category.comp_id]

variable (hCover : interior A ∪ interior B = univ)

private def readComponents : FundamentalGroupoid X ⥤ SingleObj (FreeGroup (Letters hxA hxB)) :=
  FundamentalGroupoid.glueTwo hCover _ _ (compatible hxA hxB)

private lemma read_left {a b : FundamentalGroupoid A} (p : a ⟶ b) :
    (readComponents hxA hxB hCover).map ((leg A).map p) =
      weight hxA hxB b * (weight hxA hxB a)⁻¹ := by
  have h := Functor.congr_hom (FundamentalGroupoid.map_subtypeVal_comp_glueTwo_left
    hCover _ _ (compatible hxA hxB)) p
  simpa only [readComponents, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id,
    SingleObj.differenceFunctor_map] using h

private lemma read_right {a b : FundamentalGroupoid B} (p : a ⟶ b) :
    (readComponents hxA hxB hCover).map ((leg B).map p) = (1 : FreeGroup (Letters hxA hxB)) := by
  have h := Functor.congr_hom (FundamentalGroupoid.map_subtypeVal_comp_glueTwo_right
    hCover _ _ (compatible hxA hxB)) p
  simpa only [readComponents, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id,
    SingleObj.differenceFunctor_map, mul_inv_cancel] using h

end VanKampen

open VanKampen

variable (hxA : x ∈ A) (hxB : x ∈ B) (hCover : interior A ∪ interior B = univ)

/-- Record switches between the two pieces of a cover in the free group on the non-base
path components of the intersection. Going out in `A` and returning in `B` gives a positive
letter. As in `FundamentalGroup`, the later segment acts on the left. -/
def vanKampenComponentHom : FundamentalGroup X x →*
    FreeGroup {c : ZerothHomotopy ↥(A ∩ B) // c ≠ .mk ⟨x, mem_inter hxA hxB⟩} :=
  (SingleObj.toEnd _).symm.toMonoidHom.comp ((readComponents hxA hxB hCover).mapEnd (mk x))

private lemma vanKampenComponentHom_apply (g : FundamentalGroup X x) :
    vanKampenComponentHom hxA hxB hCover g = (readComponents hxA hxB hCover).map g.asHom :=
  rfl

open Classical in
/-- Even for disconnected pieces, the component word of any loop is computed by a functor
on the fundamental groupoid. A segment in `A` contributes its final weight times the inverse
of its initial weight, and a segment in `B` contributes one. Only points of the overlap
outside the base component have nontrivial weight. -/
theorem exists_functor_vanKampenComponentHom :
    let G := FreeGroup {c : ZerothHomotopy ↥(A ∩ B) // c ≠ .mk ⟨x, mem_inter hxA hxB⟩}
    let w (y : FundamentalGroupoid A) : G :=
      if h : y.as.val ∈ B then
        if e : ZerothHomotopy.mk (⟨y.as.val, y.as.property, h⟩ : ↥(A ∩ B)) ≠
            .mk ⟨x, hxA, hxB⟩ then FreeGroup.of ⟨_, e⟩ else 1
      else 1
    ∃ F : FundamentalGroupoid X ⥤ SingleObj G,
      (∀ g : FundamentalGroup X x, vanKampenComponentHom hxA hxB hCover g = F.map g.asHom) ∧
      (∀ {a b : FundamentalGroupoid A} (p : a ⟶ b),
        F.map ((FundamentalGroupoid.map (ContinuousMap.subtypeVal A)).map p) = w b * (w a)⁻¹) ∧
      (∀ {a b : FundamentalGroupoid B} (p : a ⟶ b),
        F.map ((FundamentalGroupoid.map (ContinuousMap.subtypeVal B)).map p) = (1 : G)) := by
  refine ⟨readComponents hxA hxB hCover, vanKampenComponentHom_apply hxA hxB hCover,
    fun p ↦ ?_, fun p ↦ read_right hxA hxB hCover p⟩
  simpa only [weight, letter] using read_left hxA hxB hCover p

/-- The component homomorphism kills the image of the free product of the piece groups. -/
@[simp]
theorem vanKampenComponentHom_comp_vanKampenLift :
    (vanKampenComponentHom hxA hxB hCover).comp (vanKampenLift A B x hxA hxB) = 1 := by
  apply Monoid.Coprod.hom_ext
  · ext g
    obtain ⟨p⟩ := g
    simp only [MonoidHom.comp_apply, one_apply, vanKampenLift_apply_inl, map_of]
    refine (vanKampenComponentHom_apply hxA hxB hCover _).trans ?_
    exact (read_left hxA hxB hCover p).trans (mul_inv_cancel (weight hxA hxB (pt hxA)))
  · ext g
    obtain ⟨p⟩ := g
    simp only [MonoidHom.comp_apply, one_apply, vanKampenLift_apply_inr, map_of]
    refine (vanKampenComponentHom_apply hxA hxB hCover _).trans ?_
    exact read_right hxA hxB hCover p

/-- A product of loops from the two pieces has trivial component word. -/
@[simp]
theorem vanKampenComponentHom_vanKampenLift
    (w : FundamentalGroup A ⟨x, hxA⟩ ∗ FundamentalGroup B ⟨x, hxB⟩) :
    vanKampenComponentHom hxA hxB hCover (vanKampenLift A B x hxA hxB w) = 1 :=
  DFunLike.congr_fun (vanKampenComponentHom_comp_vanKampenLift hxA hxB hCover) w

/-- A loop included from the left piece has trivial component word. -/
@[simp]
theorem vanKampenComponentHom_map_left (g : FundamentalGroup A ⟨x, hxA⟩) :
    vanKampenComponentHom hxA hxB hCover
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩ g) = 1 := by
  simpa only [vanKampenLift_apply_inl] using
    vanKampenComponentHom_vanKampenLift hxA hxB hCover (Monoid.Coprod.inl g)

/-- A loop included from the right piece has trivial component word. -/
@[simp]
theorem vanKampenComponentHom_map_right (g : FundamentalGroup B ⟨x, hxB⟩) :
    vanKampenComponentHom hxA hxB hCover
      (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩ g) = 1 := by
  simpa only [vanKampenLift_apply_inr] using
    vanKampenComponentHom_vanKampenLift hxA hxB hCover (Monoid.Coprod.inr g)

open Classical in
/-- **Reading a crossing.** Follow a path in `A` to `y` and return along the reverse of a
path in `B`. The resulting loop gives the generator for the component of `y` if it differs
from the base component, and the identity otherwise. -/
theorem vanKampenComponentHom_fromPath_trans_symm {y : X} (p q : Path x y)
    (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ B) :
    vanKampenComponentHom hxA hxB hCover
        (FundamentalGroup.fromPath (.mk (p.trans q.symm))) =
      if h : ZerothHomotopy.mk (⟨y, p.target ▸ hp 1, q.target ▸ hq 1⟩ : ↥(A ∩ B)) ≠
          .mk ⟨x, hxA, hxB⟩ then FreeGroup.of ⟨_, h⟩ else 1 := by
  have ya : y ∈ A := p.target ▸ hp 1
  have yb : y ∈ B := q.target ▸ hq 1
  let a := p.codRestrict (x := ⟨x, hxA⟩) (y := ⟨y, ya⟩) hp
  let b := q.symm.codRestrict (x := ⟨y, yb⟩) (y := ⟨x, hxB⟩) (fun t ↦ hq _)
  have e : (FundamentalGroup.fromPath (.mk (p.trans q.symm))).asHom =
      (leg A).map (FundamentalGroupoid.fromPath (.mk a)) ≫
      (leg B).map (FundamentalGroupoid.fromPath (.mk b)) := by
    rw [Path.Homotopic.Quotient.asHom_fromPath, Path.fromPath_mk_trans]
    simp only [leg, FundamentalGroupoid.map_map, FundamentalGroupoid.fromPath,
      ← Path.Homotopic.Quotient.mk_map, a, b]
    erw [Path.map_codRestrict, Path.map_codRestrict]
    -- The inclusion functors send the subtype endpoints to their underlying points.
    rfl
  rw [vanKampenComponentHom_apply, e]
  -- Both legs send their copies of y to mk y, and SingleObj arrows are free group elements.
  erw [Functor.map_comp, SingleObj.comp_as_mul, read_right, read_left]
  simp only [weight_inter hxA hxB ya yb, weight_base, inv_one, mul_one]
  exact one_mul (letter hxA hxB (.mk ⟨y, ya, yb⟩))

variable (hA : IsPathConnected A) (hB : IsPathConnected B)

include hA hB in
/-- Every word in the non-base components occurs if both pieces are path connected. -/
theorem vanKampenComponentHom_surjective :
    Function.Surjective (vanKampenComponentHom hxA hxB hCover) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨⟨c, hc⟩, rfl⟩
  obtain ⟨⟨y, hyA, hyB⟩, rfl⟩ := ZerothHomotopy.mk_surjective c
  obtain ⟨p, hp⟩ := hA.joinedIn x hxA y hyA
  obtain ⟨q, hq⟩ := hB.joinedIn x hxB y hyB
  exact ⟨_, (vanKampenComponentHom_fromPath_trans_symm hxA hxB hCover p q hp hq).trans
    (dite_eq_left hc)⟩

include hCover hA hB in
/-- **Sharpness of the overlap hypothesis in based van Kampen.** For path-connected
pieces, the two inclusion images generate the fundamental group precisely when their
intersection is path connected. -/
theorem vanKampenLift_surjective_iff :
    Function.Surjective (vanKampenLift A B x hxA hxB) ↔ IsPathConnected (A ∩ B) := by
  refine ⟨fun hs ↦ ?_, vanKampenLift_surjective hxA hxB hCover⟩
  have he (c : ZerothHomotopy ↥(A ∩ B)) : c = .mk ⟨x, hxA, hxB⟩ := by
    by_contra h
    let i : Letters hxA hxB := ⟨c, h⟩
    obtain ⟨g, hg⟩ := vanKampenComponentHom_surjective hxA hxB hCover hA hB (FreeGroup.of i)
    obtain ⟨w, rfl⟩ := hs g
    exact FreeGroup.of_ne_one i
      (hg.symm.trans (vanKampenComponentHom_vanKampenLift hxA hxB hCover w))
  rw [isPathConnected_iff_pathConnectedSpace, pathConnectedSpace_iff_zerothHomotopy]
  exact ⟨⟨.mk ⟨x, hxA, hxB⟩⟩, ⟨fun c d ↦ (he c).trans (he d).symm⟩⟩

namespace VanKampen

-- Normalize the extension of a homomorphism killing the piece groups along the chosen paths.
private lemma normalized {K : Type*} [Monoid K] (φ : FundamentalGroup X x →* K)
    (hφ : ∀ w, φ (vanKampenLift A B x hxA hxB w) = 1)
    (τ : ∀ y : FundamentalGroupoid X, mk x ⟶ y)
    (hτB : ∀ y : B, ∃ p : pt hxB ⟶ mk y, τ (mk y.val) = (leg B).map p)
    (hτA : ∀ y : A, y.val ∉ B → ∃ p : pt hxA ⟶ mk y, τ (mk y.val) = (leg A).map p) :
    let F := Groupoid.functorOfEndHom (mk x) τ φ
    (∀ g : FundamentalGroup X x, F.map g.asHom = φ g) ∧
    (∀ y : B, ∀ p : pt hxB ⟶ mk y, F.map ((leg B).map p) = (1 : K)) ∧
    (∀ y : A, y.val ∉ B → ∀ p : pt hxA ⟶ mk y, F.map ((leg A).map p) = (1 : K)) := by
  have hright (p : pt hxB ⟶ pt hxB) : φ (.of ((leg B).map p)) = 1 := by
    simpa only [vanKampenLift_apply_inr, map_of] using hφ (Monoid.Coprod.inr (.of p))
  have hbase : φ (.of (τ (mk x))) = 1 := by
    obtain ⟨p, hp⟩ := hτB ⟨x, hxB⟩
    exact (congrArg (fun f ↦ φ (.of f)) hp).trans (hright p)
  intro F
  have hf {y : X} (p : mk x ⟶ mk y) :
      F.map p = φ (.of (p ≫ inv (τ (mk y)))) := by
    rw [Groupoid.functorOfEndHom_map]
    -- Multiplication of endomorphisms reverses composition.
    exact (map_mul φ (.of (p ≫ inv (τ (mk y)))) (.of (τ (mk x)))).trans (by rw [hbase, mul_one])
  have hpiece {S : Set X} {hx : x ∈ S} {y : S} (p q : pt hx ⟶ mk y)
      (hq : τ (mk y.val) = (leg S).map q) :
      F.map ((leg S).map p) = φ (.of ((leg S).map (p ≫ inv q))) := by
    refine (hf (y := y.val) ((leg S).map p)).trans ?_
    rw [hq, Functor.map_comp, Functor.map_inv]
    -- The inclusion sends the endpoints to x and y.val.
    rfl
  refine ⟨fun g ↦ ?_, fun y p ↦ ?_, fun y hy p ↦ ?_⟩
  · rw [hf, ← Groupoid.inv_eq_inv]
    have hi := MonoidHom.mem_ker.mp (φ.ker.inv_mem (MonoidHom.mem_ker.mpr hbase))
    exact (map_mul φ (.of (τ (mk x)))⁻¹ g).trans (by rw [hi, one_mul])
  · obtain ⟨q, hq⟩ := hτB y
    rw [hpiece p q hq]
    exact hright (p ≫ inv q)
  · obtain ⟨q, hq⟩ := hτA y hy
    rw [hpiece p q hq]
    have hg := hφ (Monoid.Coprod.inl (.of (p ≫ inv q)))
    simpa only [vanKampenLift_apply_inl, map_of] using hg

variable {K : Type*} [Group K]

-- Values of paths in A starting at x depend only on the endpoint, since loops die.
-- On the overlap they are constant on each path component, since B has value one.
include hA in
private lemma exists_labels (F : FundamentalGroupoid X ⥤ SingleObj K)
    (hloop : ∀ g : pt hxA ⟶ pt hxA, F.map ((leg A).map g) = (1 : K))
    (hr : ∀ y : B, ∀ p : pt hxB ⟶ mk y, F.map ((leg B).map p) = (1 : K))
    (hl : ∀ y : A, y.val ∉ B → ∀ p : pt hxA ⟶ mk y, F.map ((leg A).map p) = (1 : K))
    (conn : ∀ y : B, pt hxB ⟶ mk y) :
    ∃ f : FreeGroup (Letters hxA hxB) →* K,
      ∀ (y : A) (p : pt hxA ⟶ mk y), F.map ((leg A).map p) = f (weight hxA hxB (mk y)) := by
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  let path (y : A) := (FundamentalGroupoid.nonempty_hom (pt hxA) (mk y)).some
  let v (y : A) : K := F.map ((leg A).map (path y))
  have hv (y : A) (p : pt hxA ⟶ mk y) : F.map ((leg A).map p) = v y := by
    have h := hloop (p ≫ inv (path y))
    rw [Functor.map_comp, Functor.map_inv, Functor.map_comp, Functor.map_inv,
      SingleObj.comp_as_mul, SingleObj.inv_as_inv] at h
    exact (inv_mul_eq_one.mp h).symm
  let w : ZerothHomotopy ↥(A ∩ B) → K := ZerothHomotopy.lift
    (fun y ↦ v ⟨y.val, y.property.1⟩) (by
      rintro ⟨y, ya, yb⟩ ⟨z, za, zb⟩ p
      let a := FundamentalGroupoid.map (ContinuousMap.inclusion (inter_subset_left : A ∩ B ⊆ A))
      let b := FundamentalGroupoid.map (ContinuousMap.inclusion (inter_subset_right : A ∩ B ⊆ B))
      let t := FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p)
      have h := hr ⟨z, zb⟩ (conn ⟨y, yb⟩ ≫ b.map t)
      -- The overlap inclusions send the endpoints of t to the corresponding subtype points.
      erw [Functor.map_comp, Functor.map_comp, SingleObj.comp_as_mul] at h
      rw [hr, mul_one] at h
      -- Likewise a.map t has endpoints in A obtained by forgetting membership in B.
      erw [← hv ⟨z, za⟩ (path ⟨y, ya⟩ ≫ a.map t), Functor.map_comp, Functor.map_comp,
        SingleObj.comp_as_mul]
      -- Both inclusions of the overlap into X are the same composite.
      have he : (leg A).map (a.map t) = (leg B).map (b.map t) := by
        simp only [leg, a, b, ← FundamentalGroupoid.map_comp_map,
          ContinuousMap.subtypeVal_comp_inclusion]
        rfl
      -- Identify both copies of the endpoints in X to substitute the B-path value.
      erw [he, h, one_mul])
  have hw (z : ↥(A ∩ B)) : w (.mk z) = v ⟨z.val, z.property.1⟩ := by
    simp only [w, ZerothHomotopy.lift_mk]
  refine ⟨FreeGroup.lift (fun c : Letters hxA hxB ↦ w c.val), fun ⟨y, ya⟩ p ↦ ?_⟩
  by_cases yb : y ∈ B
  · rw [hv, ← hw ⟨y, ya, yb⟩, weight_inter hxA hxB ya yb, letter]
    split
    · rw [FreeGroup.lift_apply_of]
    · next h =>
      rw [map_one, not_not.mp h, hw]
      exact hloop (path ⟨x, hxA⟩)
  · rw [hl _ yb, weight, dite_eq_right yb, map_one]

end VanKampen

include hA hB in
/-- **Universal property of the component map.** A monoid homomorphism killing the two
inclusion images factors uniquely through the free group on the non-base components. -/
theorem existsUnique_comp_vanKampenComponentHom {K : Type*} [Monoid K]
    (φ : FundamentalGroup X x →* K) (hφ : ∀ w, φ (vanKampenLift A B x hxA hxB w) = 1) :
    ∃! f : FreeGroup {c : ZerothHomotopy ↥(A ∩ B) // c ≠ .mk ⟨x, mem_inter hxA hxB⟩} →* K,
      f.comp (vanKampenComponentHom hxA hxB hCover) = φ := by
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  let : PathConnectedSpace B := isPathConnected_iff_pathConnectedSpace.mp hB
  have hu (w) : φ.toHomUnits (vanKampenLift A B x hxA hxB w) = 1 :=
    Units.ext (by rw [MonoidHom.coe_toHomUnits, hφ, Units.val_one])
  obtain ⟨τ, hτB, hτA⟩ := FundamentalGroupoid.exists_hom_of_union_eq_univ hxA hxB
    (eq_univ_of_subset (union_subset_union interior_subset interior_subset) hCover) hA hB
  let F := Groupoid.functorOfEndHom (mk x) τ φ.toHomUnits
  obtain ⟨he, hr, hl⟩ := normalized hxA hxB φ.toHomUnits hu τ hτB hτA
  have hloop (g : pt hxA ⟶ pt hxA) : F.map ((leg A).map g) = (1 : Kˣ) := by
    have hg := hu (Monoid.Coprod.inl (.of g))
    rw [vanKampenLift_apply_inl, map_of] at hg
    exact (he _).trans hg
  obtain ⟨f, hf⟩ := exists_labels hxA hxB hA F hloop hr hl
    (fun y ↦ (FundamentalGroupoid.nonempty_hom _ _).some)
  let G := readComponents hxA hxB hCover ⋙ SingleObj.mapHom _ _ f
  have hleft : leg A ⋙ F = leg A ⋙ G := by
    refine Groupoid.functor_singleObj_ext_of_map_eq (pt hxA)
      (FundamentalGroupoid.nonempty_hom _) fun ⟨y⟩ p ↦ ?_
    rw [Functor.comp_map, hf]
    simp only [G, Functor.comp_map, SingleObj.mapHom_apply_map, read_left, weight_base,
      inv_one, mul_one]
  have hright : leg B ⋙ F = leg B ⋙ G := by
    refine Groupoid.functor_singleObj_ext_of_map_eq (pt hxB)
      (FundamentalGroupoid.nonempty_hom _) fun ⟨y⟩ p ↦ ?_
    rw [Functor.comp_map, hr]
    simp only [G, Functor.comp_map, SingleObj.mapHom_apply_map, read_right, map_one]
  -- The two restrictions determine the entire functor by the groupoid pushout.
  have hc : FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left) ⋙ (leg A ⋙ G) =
      FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right) ⋙ (leg B ⋙ G) := by
    simp only [leg, ← Functor.assoc, ← FundamentalGroupoid.map_comp,
      ContinuousMap.subtypeVal_comp_inclusion]
  have hFG := (FundamentalGroupoid.eq_glueTwo hCover _ _ hc hleft hright).trans
    (FundamentalGroupoid.eq_glueTwo hCover _ _ hc (G := G) rfl rfl).symm
  dsimp only [F] at hFG
  have hfac : ((Units.coeHom K).comp f).comp (vanKampenComponentHom hxA hxB hCover) = φ := by
    ext g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Units.coeHom_apply,
      vanKampenComponentHom_apply, ← MonoidHom.coe_toHomUnits φ, ← he, hFG]
    simp only [G, Functor.comp_map, SingleObj.mapHom_apply_map]
  exact ⟨_, hfac, fun _ h ↦ (MonoidHom.cancel_right
    (vanKampenComponentHom_surjective hxA hxB hCover hA hB)).mp (h.trans hfac.symm)⟩

include hA hB in
/-- **Van Kampen modulo the piece groups.** The loops with trivial component word are
exactly the products of conjugates of loops from the two pieces. -/
theorem ker_vanKampenComponentHom :
    (vanKampenComponentHom hxA hxB hCover).ker =
      Subgroup.normalClosure (range (vanKampenLift A B x hxA hxB)) := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · let N := Subgroup.normalClosure (range (vanKampenLift A B x hxA hxB))
    obtain ⟨f, hf, -⟩ := existsUnique_comp_vanKampenComponentHom hxA hxB hCover hA hB
      (QuotientGroup.mk' N)
      (fun w ↦ (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (mem_range_self w)))
    intro g hg
    apply (QuotientGroup.eq_one_iff g).1
    rw [← QuotientGroup.mk'_apply, ← hf, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  · exact (MonoidHom.range_le_ker_iff _ _).mpr
      (vanKampenComponentHom_comp_vanKampenLift hxA hxB hCover)

/-- Killing the images of the two groups leaves the free group on the non-base
path components of the intersection. -/
def vanKampenComponentEquiv :
    FundamentalGroup X x ⧸ Subgroup.normalClosure (range (vanKampenLift A B x hxA hxB)) ≃*
      FreeGroup {c : ZerothHomotopy ↥(A ∩ B) // c ≠ .mk ⟨x, mem_inter hxA hxB⟩} :=
  QuotientGroup.liftEquiv _ (vanKampenComponentHom_surjective hxA hxB hCover hA hB)
    (ker_vanKampenComponentHom hxA hxB hCover hA hB).symm

/-- The quotient isomorphism reads the component word of a representative loop. -/
@[simp]
theorem vanKampenComponentEquiv_mk (g : FundamentalGroup X x) :
    vanKampenComponentEquiv hxA hxB hCover hA hB (QuotientGroup.mk g) =
      vanKampenComponentHom hxA hxB hCover g := by
  rw [vanKampenComponentEquiv, QuotientGroup.liftEquiv_mk]

/-- The inverse isomorphism sends a component word back to the class of its loop. -/
@[simp]
theorem vanKampenComponentEquiv_symm_apply (g : FundamentalGroup X x) :
    (vanKampenComponentEquiv hxA hxB hCover hA hB).symm
      (vanKampenComponentHom hxA hxB hCover g) = QuotientGroup.mk g := by
  rw [MulEquiv.symm_apply_eq, vanKampenComponentEquiv_mk]

include hA hB in
/-- **Free fundamental group criterion.** The component word identifies the fundamental
group itself with the free group precisely when both inclusion homomorphisms are trivial.
In particular this applies to a cover by two simply connected sets. -/
theorem vanKampenComponentHom_bijective_iff :
    Function.Bijective (vanKampenComponentHom hxA hxB hCover) ↔
      (FundamentalGroup.map (ContinuousMap.subtypeVal A) ⟨x, hxA⟩).range = ⊥ ∧
      (FundamentalGroup.map (ContinuousMap.subtypeVal B) ⟨x, hxB⟩).range = ⊥ := by
  rw [Function.Bijective, and_iff_left (vanKampenComponentHom_surjective hxA hxB hCover hA hB),
    ← MonoidHom.ker_eq_bot_iff, ker_vanKampenComponentHom hxA hxB hCover hA hB]
  rw [Subgroup.normalClosure_eq_bot_iff, ← MonoidHom.coe_range, ← Subgroup.coe_bot,
    SetLike.coe_subset_coe, le_bot_iff, vanKampenLift_def]
  -- Both inclusion maps take the basepoint to x by definition.
  erw [Monoid.Coprod.range_lift, sup_eq_bot_iff]
  rfl

end TauCeti
