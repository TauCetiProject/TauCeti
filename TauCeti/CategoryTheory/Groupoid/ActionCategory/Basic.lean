/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.CategoryTheory.Action
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.GroupTheory.GroupAction.Basic
public import TauCeti.CategoryTheory.Category.QuiverTotal
import TauCeti.Combinatorics.Quiver.Prefunctor
import TauCeti.GroupTheory.SemidirectProduct

/-!
# Isotropy, arrows and orbits of an action groupoid

For a group `G` acting on a type `X`, Mathlib's `CategoryTheory.ActionCategory G X` is the action
groupoid `G ⋉ X`: its objects correspond to points of `X` through `ActionCategory.objEquiv`, and an
arrow `x ⟶ y` is a group element `g` with `g • x = y`, its *label*. This file records the
dictionary between the groupoid and the action that the orbifold point of view uses, where
`G ⋉ X` is the presentation of the quotient `[X/G]`.

Arrows remember their labels. The total set of arrows is `G × X`, by label and source
(`ActionCategory.totalEquiv`); in these coordinates the source of `(g, x)` is `x`, its target is
`g • x`, the identity at `x` is `(1, x)`, inversion is labelled by `g⁻¹` and composition by the
product, `(f ≫ f').hom = f'.hom * f.hom` (Mathlib's `ActionCategory.comp_hom`).

The isotropy group of the object `x` is the stabilizer of `x`, with every element kept: an
element acting trivially on all of `X` still gives its own automorphism. This is what separates
an ineffective quotient from its effective reduction; for instance the point quotient `[*/G]`
has isotropy `G` and, for nontrivial `G`, is not equivalent to the point with trivial isotropy.
Two group laws on the isotropy group are in use, and both are compared with the stabilizer:
`Aut` and `End` multiply in the order of function composition, `g * h = h ≫ g`, matching the
stabilizer, while Mathlib's vertex group `CategoryTheory.Groupoid.vertexGroup` multiplies in
diagrammatic order, so the stabilizer is its opposite. Transporting isotropy along an arrow is
conjugation by its label.

Finally, the isomorphism classes of objects, the underlying set of the coarse space, are the
orbits of the action.

## Main declarations

* `CategoryTheory.ActionCategory.totalEquiv`: the arrows of `G ⋉ X` are `G × X`; this holds for
  any monoid action. In a pullback of `G ⋉ X`, an arrow is determined by its source, its target
  and its label (`CategoryTheory.ActionCategory.inducedCategory_total_ext`).
* `CategoryTheory.ActionCategory.stabilizerMulEquivAut`: the stabilizer of `x` is the
  automorphism group of `x`, compatibly with Mathlib's `ActionCategory.stabilizerIsoEnd`
  (`CategoryTheory.ActionCategory.toEnd_stabilizerMulEquivAut`), with transport along arrows
  (`CategoryTheory.ActionCategory.autMulEquivOfIso_stabilizerMulEquivAut`), and with fully faithful
  functors (`CategoryTheory.ActionCategory.stabilizerMulEquivAutOfFullyFaithful`).
* `CategoryTheory.ActionCategory.stabilizerMulEquivAutInducedCategory`: in the pullback of the
  action groupoid along a map `σ`, the automorphism group of `y` is the stabilizer of `σ y`; in
  particular they have the same number of elements
  (`CategoryTheory.ActionCategory.natCard_aut_inducedCategory`), and the arrows from `y` to `y'`
  exist exactly when `σ y` and `σ y'` lie in one orbit
  (`CategoryTheory.ActionCategory.nonempty_hom_inducedCategory_iff`).
* `CategoryTheory.ActionCategory.stabilizerMulEquivVertexGroupMulOpposite`: the stabilizer is the
  opposite of the vertex group.
* `CategoryTheory.ActionCategory.stabilizer_eq_bot_of_faithful`: if `G ⋉ X` has a faithful functor
  to a thin category, all stabilizers are trivial; in particular
  `CategoryTheory.ActionCategory.isEmpty_equivalence_punit`.
* `CategoryTheory.ActionCategory.autMulEquivOfMemFixedPoints`: the isotropy at a fixed point is
  all of `G`.
* `CategoryTheory.ActionCategory.orbitQuotientEquivIsomorphismClasses`: orbits are isomorphism
  classes.
* `CategoryTheory.ActionCategory.finsum_mem_preimage_left_singleton_eq_finsum_of_fullyFaithful`:
  through a fully faithful functor out of the action category of a monoid `M` acting on `X`,
  injective on objects, the arrows out of the image of `x` that land in the image of the functor
  are labelled by `M`, one for each element.
* `CategoryTheory.InducedCategory.labelFunctor`: the functor to the one-object category of the
  acting monoid which records the labels of the arrows of a pullback of the action category.
* `CategoryTheory.ActionCategory.commSq_inl_inr`: for a semidirect product `N ⋊[φ] K`, arrows
  labelled `n` then `k` compose to the same arrow as arrows labelled `k` then `φ k n`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Section 5.1.
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Chapter 1.
-/

public section

open MulAction

namespace CategoryTheory.ActionCategory

section Arrows

variable {M : Type*} [Monoid M] {X : Type*} [MulAction M X]

/-- Objects of the action category are determined by their underlying points. -/
theorem back_injective : Function.Injective (ActionCategory.back : ActionCategory M X → X) :=
  (objEquiv M X).symm.injective

/-- An arrow of the action category goes from a point to its translate by the arrow's label. -/
theorem hom_smul {x y : X} (f : objEquiv M X x ⟶ objEquiv M X y) :
    (f.hom : M) • x = y :=
  f.map_val

variable (M X)

/-- The total set of arrows of the action category, identified with `M × X` by recording the
label and the source of each arrow. The target of the arrow labelled `(m, x)` is `m • x`. -/
def totalEquiv : Quiver.Total (ActionCategory M X) ≃ M × X where
  toFun f := (f.hom.hom, f.left.back)
  invFun p := ⟨objEquiv M X p.2, objEquiv M X (p.1 • p.2), Functor.Elements.homMk p.1 rfl⟩
  left_inv := by
    rintro ⟨a, b, f⟩
    have key : ∀ (b' : ActionCategory M X) (f' : a ⟶ b'), b' = b → f'.hom = f.hom →
        (⟨a, b', f'⟩ : Quiver.Total (ActionCategory M X)) = ⟨a, b, f⟩ := by
      rintro _ f' rfl h
      rw [Functor.Elements.hom_ext h]
    exact key _ _ ((congrArg (objEquiv M X) f.map_val).trans (back_coe b)) rfl
  right_inv _ := rfl

variable {M X}

@[simp]
theorem totalEquiv_apply (f : Quiver.Total (ActionCategory M X)) :
    totalEquiv M X f = (f.hom.hom, f.left.back) := (rfl)

@[simp]
theorem totalEquiv_symm_apply_left (p : M × X) :
    ((totalEquiv M X).symm p).left = objEquiv M X p.2 := (rfl)

@[simp]
theorem totalEquiv_symm_apply_right (p : M × X) :
    ((totalEquiv M X).symm p).right = objEquiv M X (p.1 • p.2) := (rfl)

@[simp]
theorem totalEquiv_symm_apply_hom_hom (p : M × X) :
    ((totalEquiv M X).symm p).hom.hom = p.1 := (rfl)

/-- An identity arrow written as `eqToHom` is labelled by `1`. -/
@[simp]
theorem eqToHom_hom {a b : ActionCategory M X} (h : a = b) : (eqToHom h).hom = (1 : M) := by
  subst h
  rfl

/-- The label of a composite of total arrows is the product of the labels, the second arrow's
label on the left. -/
@[simp]
theorem comp_hom_hom (a b : Quiver.Total (ActionCategory M X)) (h : a.right = b.left) :
    (a.comp b h).hom.hom = b.hom.hom * a.hom.hom := by
  rw [Quiver.Total.comp_def]
  simp

/-- An arrow of a pullback of `M ⋉ X`, the induced category along a map `F` to the objects, is
determined by its source, its target and its label. -/
theorem inducedCategory_total_ext {Y : Type*} {F : Y → ActionCategory M X}
    {a b : Quiver.Total (InducedCategory (ActionCategory M X) F)} (hl : a.left = b.left)
    (hr : a.right = b.right) (hh : a.hom.hom.hom = b.hom.hom.hom) : a = b := by
  obtain ⟨x, y, f⟩ := a
  obtain ⟨x', y', f'⟩ := b
  obtain rfl : x = x' := hl
  obtain rfl : y = y' := hr
  congr 1
  exact InducedCategory.hom_ext (Functor.Elements.hom_ext hh)

end Arrows

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- The inverse of an arrow of the action groupoid is labelled by the inverse group element. -/
@[simp]
theorem inv_hom {a b : ActionCategory G X} (f : a ⟶ b) : (inv f).hom = (f.hom⁻¹ : G) :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← ActionCategory.comp_hom, IsIso.hom_inv_id, ActionCategory.id_hom]

section Isotropy

variable (G)

/-- The stabilizer of `x` is the automorphism group of the corresponding object of the action
groupoid. Every element of the stabilizer, including one acting trivially on all of `X`, is kept
as its own automorphism, and the multiplication matches `g * h = h ≫ g`. -/
def stabilizerMulEquivAut (x : X) : stabilizer G x ≃* Aut (objEquiv G X x) :=
  (toUnits (G := stabilizer G x)).trans
    ((Units.mapEquiv (stabilizerIsoEnd G x)).trans (Aut.unitsEndEquivAut _))

variable {G}

@[simp]
theorem stabilizerMulEquivAut_apply_hom_hom (x : X) (g : stabilizer G x) :
    (stabilizerMulEquivAut G x g).asIso.hom.hom = g := (rfl)

@[simp]
theorem stabilizerMulEquivAut_apply_inv_hom (x : X) (g : stabilizer G x) :
    (stabilizerMulEquivAut G x g).asIso.inv.hom = (g : G)⁻¹ := (rfl)

@[simp]
theorem coe_stabilizerMulEquivAut_symm_apply (x : X) (e : Aut (objEquiv G X x)) :
    ((stabilizerMulEquivAut G x).symm e : G) = e.asIso.hom.hom := (rfl)

/-- Under the inclusion of automorphisms into endomorphisms, `stabilizerMulEquivAut` restricts
to Mathlib's `ActionCategory.stabilizerIsoEnd` on the stabilizer submonoid. -/
theorem toEnd_stabilizerMulEquivAut (x : X) (g : stabilizer G x) :
    Aut.toEnd (stabilizerMulEquivAut G x g) = stabilizerIsoEnd G x ⟨g, g.property⟩ := (rfl)

/-- Transport of automorphisms along an arrow `f` of the action groupoid corresponds to
conjugation of stabilizers by the label of `f`. -/
theorem autMulEquivOfIso_stabilizerMulEquivAut {x y : X}
    (f : objEquiv G X x ⟶ objEquiv G X y) (g : stabilizer G x) :
    Aut.autMulEquivOfIso ((Groupoid.isoEquivHom _ _).symm f) (stabilizerMulEquivAut G x g) =
      stabilizerMulEquivAut G y (stabilizerEquivStabilizer (hom_smul f).symm g) := by
  ext : 2
  apply Functor.Elements.hom_ext
  simp [stabilizerEquivStabilizer_apply, mul_assoc]

/-- A fully faithful functor out of the action groupoid identifies the stabilizer of `x` with the
automorphism group of the image object. -/
noncomputable def stabilizerMulEquivAutOfFullyFaithful {C : Type*} [Category* C]
    (F : ActionCategory G X ⥤ C) [F.Full] [F.Faithful] {x : X} {z : C}
    (hz : F.obj (objEquiv G X x) = z) : stabilizer G x ≃* Aut z :=
  (stabilizerMulEquivAut G x).trans
    (((Functor.FullyFaithful.ofFullyFaithful F).autMulEquivOfFullyFaithful _).trans
      (Aut.autMulEquivOfIso (eqToIso hz)))

@[simp]
theorem stabilizerMulEquivAutOfFullyFaithful_apply_asIso_hom {C : Type*} [Category* C]
    (F : ActionCategory G X ⥤ C) [F.Full] [F.Faithful] {x : X} {z : C}
    (hz : F.obj (objEquiv G X x) = z) (g : stabilizer G x) :
    (stabilizerMulEquivAutOfFullyFaithful F hz g).asIso.hom =
      eqToHom hz.symm ≫ F.map (stabilizerMulEquivAut G x g).asIso.hom ≫ eqToHom hz := by
  simp [stabilizerMulEquivAutOfFullyFaithful]

@[simp]
theorem stabilizerMulEquivAutOfFullyFaithful_apply_asIso_inv {C : Type*} [Category* C]
    (F : ActionCategory G X ⥤ C) [F.Full] [F.Faithful] {x : X} {z : C}
    (hz : F.obj (objEquiv G X x) = z) (g : stabilizer G x) :
    (stabilizerMulEquivAutOfFullyFaithful F hz g).asIso.inv =
      eqToHom hz.symm ≫ F.map (stabilizerMulEquivAut G x g).asIso.inv ≫ eqToHom hz := by
  simp [stabilizerMulEquivAutOfFullyFaithful]

@[simp]
theorem coe_stabilizerMulEquivAutOfFullyFaithful_symm_apply {C : Type*} [Category* C]
    (F : ActionCategory G X ⥤ C) [F.Full] [F.Faithful] {x : X} {z : C}
    (hz : F.obj (objEquiv G X x) = z) (e : Aut z) :
    ((stabilizerMulEquivAutOfFullyFaithful F hz).symm e : G) =
      (F.preimage (eqToHom hz ≫ e.asIso.hom ≫ eqToHom hz.symm)).hom := by
  let g := (stabilizerMulEquivAutOfFullyFaithful F hz).symm e
  have hg : (stabilizerMulEquivAutOfFullyFaithful F hz g).asIso.hom = e.asIso.hom :=
    congrArg (fun a : Aut z ↦ a.asIso.hom)
      ((stabilizerMulEquivAutOfFullyFaithful F hz).apply_symm_apply e)
  rw [stabilizerMulEquivAutOfFullyFaithful_apply_asIso_hom] at hg
  have hmap : F.map (stabilizerMulEquivAut G x g).asIso.hom =
      eqToHom hz ≫ e.asIso.hom ≫ eqToHom hz.symm := by
    rw [← hg]
    simp
  simpa [g] using congrArg (fun f ↦ (f.hom : G))
    ((F.preimage_map _).symm.trans (congrArg F.preimage hmap))

variable (G) in
/-- **The isotropy groups of a pullback of the action groupoid are stabilizers.** For a map
`σ : Y → X`, the pullback of `G ⋉ X` along `σ` is the induced category on `Y`, whose arrows from
`y` to `y'` are the `g ∈ G` with `g • σ y = σ y'`. The automorphism group of `y` there is the
stabilizer of `σ y`, an automorphism being sent to its label. Every element of the stabilizer is
kept, including one acting trivially on all of `X`. -/
noncomputable def stabilizerMulEquivAutInducedCategory {Y : Type*} (σ : Y → X) (y : Y) :
    stabilizer G (σ y) ≃*
      Aut (C := InducedCategory (ActionCategory G X) fun y ↦ objEquiv G X (σ y)) y :=
  (stabilizerMulEquivAut G (σ y)).trans
    ((fullyFaithfulInducedFunctor fun y ↦ objEquiv G X (σ y)).autMulEquivOfFullyFaithful y).symm

/-- The automorphism corresponding to an element of the stabilizer is labelled by it. -/
@[simp]
theorem stabilizerMulEquivAutInducedCategory_apply_asIso_hom_hom_hom {Y : Type*} (σ : Y → X)
    (y : Y) (g : stabilizer G (σ y)) :
    (stabilizerMulEquivAutInducedCategory G σ y g).asIso.hom.hom.hom = g := (rfl)

/-- The inverse of the automorphism corresponding to an element of the stabilizer is labelled by
its inverse. -/
@[simp]
theorem stabilizerMulEquivAutInducedCategory_apply_asIso_inv_hom_hom {Y : Type*} (σ : Y → X)
    (y : Y) (g : stabilizer G (σ y)) :
    (stabilizerMulEquivAutInducedCategory G σ y g).asIso.inv.hom.hom = (g : G)⁻¹ := (rfl)

/-- The element of the stabilizer corresponding to an automorphism is its label. -/
@[simp]
theorem coe_stabilizerMulEquivAutInducedCategory_symm_apply {Y : Type*} (σ : Y → X) (y : Y)
    (e : Aut (C := InducedCategory (ActionCategory G X) fun y ↦ objEquiv G X (σ y)) y) :
    ((stabilizerMulEquivAutInducedCategory G σ y).symm e : G) = e.asIso.hom.hom.hom := (rfl)

/-- In the pullback of the action groupoid along `σ`, the automorphism group of `y` has as many
elements as the stabilizer of `σ y`. -/
theorem natCard_aut_inducedCategory {Y : Type*} (σ : Y → X) (y : Y) :
    Nat.card (Aut (C := InducedCategory (ActionCategory G X) fun y ↦ objEquiv G X (σ y)) y) =
      Nat.card (stabilizer G (σ y)) :=
  Nat.card_congr (stabilizerMulEquivAutInducedCategory G σ y).toEquiv.symm

variable (G)

/-- The stabilizer of `x` is the opposite of Mathlib's vertex group at the corresponding object.
The vertex group multiplies in diagrammatic order, `f * g = f ≫ g`, while stabilizer labels
compose as `g * h = h ≫ g`. -/
def stabilizerMulEquivVertexGroupMulOpposite (x : X) :
    stabilizer G x ≃* (objEquiv G X x ⟶ objEquiv G X x)ᵐᵒᵖ where
  toFun g := .op (Functor.Elements.homMk (g : G) g.property)
  invFun f := ⟨f.unop.hom, f.unop.map_val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {G}

@[simp]
theorem stabilizerMulEquivVertexGroupMulOpposite_apply_unop_hom (x : X) (g : stabilizer G x) :
    (stabilizerMulEquivVertexGroupMulOpposite G x g).unop.hom = g := (rfl)

@[simp]
theorem coe_stabilizerMulEquivVertexGroupMulOpposite_symm_apply (x : X)
    (f : (objEquiv G X x ⟶ objEquiv G X x)ᵐᵒᵖ) :
    ((stabilizerMulEquivVertexGroupMulOpposite G x).symm f : G) = f.unop.hom := (rfl)

/-- If the action groupoid admits a faithful functor to a thin category, for instance an
equivalence with a discrete category, then every stabilizer is trivial. -/
theorem stabilizer_eq_bot_of_faithful {D : Type*} [Category D] [Quiver.IsThin D]
    (F : ActionCategory G X ⥤ D) [F.Faithful] (x : X) : stabilizer G x = ⊥ := by
  have : Subsingleton (objEquiv G X x ⟶ objEquiv G X x) :=
    ⟨fun _ _ => F.map_injective (Subsingleton.elim _ _)⟩
  have : Subsingleton (stabilizer G x) :=
    (stabilizerMulEquivVertexGroupMulOpposite G x).toEquiv.subsingleton
  exact Subgroup.eq_bot_of_subsingleton _

end Isotropy

section FixedPoints

variable (G) in
/-- At a fixed point of the action, the isotropy group is all of `G`, including every element
acting trivially on `X`. -/
def autMulEquivOfMemFixedPoints {x : X} (hx : x ∈ fixedPoints G X) :
    Aut (objEquiv G X x) ≃* G :=
  (stabilizerMulEquivAut G x).symm.trans
    ((MulEquiv.subgroupCongr ((Subgroup.eq_top_iff' _).2 fun g => hx g)).trans Subgroup.topEquiv)

@[simp]
theorem autMulEquivOfMemFixedPoints_apply {x : X} (hx : x ∈ fixedPoints G X)
    (e : Aut (objEquiv G X x)) : autMulEquivOfMemFixedPoints G hx e = e.asIso.hom.hom := (rfl)

@[simp]
theorem autMulEquivOfMemFixedPoints_symm_apply_hom_hom {x : X} (hx : x ∈ fixedPoints G X)
    (g : G) : ((autMulEquivOfMemFixedPoints G hx).symm g).asIso.hom.hom = g := (rfl)

/-- If the group is nontrivial, the point quotient `[*/G]` is not equivalent to a thin category;
in particular it is not equivalent to the point with trivial isotropy. -/
theorem isEmpty_equivalence_punit [Nontrivial G] {D : Type*} [Category D] [Quiver.IsThin D] :
    IsEmpty (ActionCategory G PUnit ≌ D) := by
  refine ⟨fun e => ?_⟩
  have h := stabilizer_eq_bot_of_faithful e.functor PUnit.unit
  rw [(Subgroup.eq_top_iff' (stabilizer G PUnit.unit)).2 fun _ => rfl] at h
  exact top_ne_bot h

end FixedPoints

section Orbits

/-- There is an arrow from `x` to `y` in the action category exactly when `y` is a translate
`m • x` of `x`, i.e. lies in the orbit of `x`. -/
theorem nonempty_hom_iff {M : Type*} [Monoid M] [MulAction M X] {x y : X} :
    Nonempty (objEquiv M X x ⟶ objEquiv M X y) ↔ ∃ m : M, m • x = y :=
  ⟨fun ⟨f⟩ => ⟨f.hom, hom_smul f⟩, fun ⟨m, hm⟩ => ⟨Functor.Elements.homMk m hm⟩⟩

/-- In the pullback of the action category along `σ : Y → X`, there is an arrow from `y` to `y'`
exactly when some `m` carries `σ y` to `σ y'`. -/
theorem nonempty_hom_inducedCategory_iff {M : Type*} [Monoid M] [MulAction M X] {Y : Type*}
    {σ : Y → X} {y y' : InducedCategory (ActionCategory M X) fun y : Y ↦ objEquiv M X (σ y)} :
    Nonempty (y ⟶ y') ↔ ∃ m : M, m • σ y = σ y' :=
  InducedCategory.homEquiv.nonempty_congr.trans nonempty_hom_iff

/-- Two objects of the action groupoid are isomorphic exactly when the corresponding points lie
in the same orbit. -/
theorem isIsomorphic_iff_orbitRel {x y : X} :
    IsIsomorphic (objEquiv G X x) (objEquiv G X y) ↔ orbitRel G X x y := by
  rw [Groupoid.isIsomorphic_iff_nonempty_hom, nonempty_hom_iff, (orbitRel G X).comm',
    orbitRel_apply, mem_orbit_iff]

/-- If a functor out of the action groupoid is full, two points lie in the same orbit exactly
when the images of the corresponding objects are isomorphic. -/
theorem orbitRel_iff_isIsomorphic_obj_of_full {C : Type*} [Category C]
    (F : ActionCategory G X ⥤ C) [F.Full] {x y : X} :
    orbitRel G X x y ↔ IsIsomorphic (F.obj (objEquiv G X x)) (F.obj (objEquiv G X y)) := by
  rw [← isIsomorphic_iff_orbitRel]
  exact ⟨fun ⟨e⟩ => ⟨F.mapIso e⟩, fun ⟨e⟩ => (Groupoid.isIsomorphic_iff_nonempty_hom).mpr
    ⟨F.preimage e.hom⟩⟩

/-- Let `F` be a fully faithful functor out of the action category of a monoid action,
injective on objects. The arrows out of the image of `x` whose target lies in the image of `F` are
the images of the arrows out of `x`, one for each label `m`, with target the image of `m • x`. So a
sum over the arrows out of the image of `x` of a function of the target that vanishes off the image
of `F` is a sum over the monoid. For an orbifold chart `G ⋉ U` of a groupoid, this counts the arrows
from a point of the chart back into the chart: there are `|G|` of them, ineffective isotropy
included. -/
theorem finsum_mem_preimage_left_singleton_eq_finsum_of_fullyFaithful {M : Type*} [Monoid M]
    [MulAction M X] {C : Type*} [Category C]
    (F : ActionCategory M X ⥤ C) [F.Full] [F.Faithful] (hF : Function.Injective F.obj)
    {R : Type*} [AddCommMonoid R] {φ : C → R} (hφ : ∀ y ∉ Set.range F.obj, φ y = 0) (x : X) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {F.obj (objEquiv M X x)}, φ a.right =
      ∑ᶠ m : M, φ (F.obj (objEquiv M X (m • x))) := by
  -- `F` on arrows is injective, since `F` is faithful and injective on objects.
  have hFtot : Function.Injective F.toPrefunctor.mapTotal := by
    rintro ⟨a, b, q⟩ ⟨a', b', q'⟩ h
    obtain ⟨ha, hb, hq⟩ := Quiver.Total.mk.inj h
    obtain rfl := hF ha
    obtain rfl := hF hb
    exact congrArg (Quiver.Total.mk a b) (F.map_injective (eq_of_heq hq))
  -- The image under `F` of the arrow labelled `m` out of `x`.
  let ψ (m : M) : Quiver.Total C := F.toPrefunctor.mapTotal ((totalEquiv M X).symm (m, x))
  have hbij : Set.BijOn ψ Set.univ (Quiver.Total.left ⁻¹' {F.obj (objEquiv M X x)} ∩
      Quiver.Total.right ⁻¹' Set.range F.obj) := by
    refine ⟨fun m _ ↦ ⟨rfl, _, rfl⟩,
      (hFtot.comp ((totalEquiv M X).symm.injective.comp (Prod.mk_left_injective x))).injOn, ?_⟩
    -- An arrow between images is the image of its preimage under `F`.
    rintro ⟨l, r, u⟩ ⟨hl, b, rfl⟩
    obtain rfl : l = F.obj (objEquiv M X x) := hl
    exact ⟨_, trivial, (congrArg F.toPrefunctor.mapTotal
      ((totalEquiv M X).symm_apply_apply ⟨_, b, F.preimage u⟩)).trans
        (by simp [Prefunctor.mapTotal_mk])⟩
  rw [← finsum_mem_univ (fun m : M ↦ φ (F.obj (objEquiv M X (m • x)))),
    finsum_mem_eq_of_bijOn ψ hbij (f := fun m : M ↦ φ (F.obj (objEquiv M X (m • x))))
      (g := fun a ↦ φ a.right) fun _ _ ↦ rfl]
  -- Arrows landing outside the image of `F` do not contribute.
  refine finsum_mem_inter_support_eq _ _ _ ?_
  ext a
  refine ⟨fun ⟨h, ha⟩ ↦ ⟨⟨h, ?_⟩, ha⟩, fun ⟨⟨h, _⟩, ha⟩ ↦ ⟨h, ha⟩⟩
  by_contra hr
  exact ha (hφ _ hr)

variable (G X)

/-- The orbit space of the action is the set of isomorphism classes of its action groupoid. -/
def orbitQuotientEquivIsomorphismClasses :
    orbitRel.Quotient G X ≃ _root_.Quotient (isIsomorphicSetoid (ActionCategory G X)) :=
  Quotient.congr (objEquiv G X) fun _ _ => isIsomorphic_iff_orbitRel.symm

variable {G X}

@[simp]
theorem orbitQuotientEquivIsomorphismClasses_mk (x : X) :
    orbitQuotientEquivIsomorphismClasses G X (_root_.Quotient.mk _ x) =
      _root_.Quotient.mk _ (objEquiv G X x) := (rfl)

end Orbits

section SemidirectProduct

open SemidirectProduct

variable {N K : Type*} [Group N] [Group K] {φ : K →* MulAut N} {X : Type*}
  [MulAction (N ⋊[φ] K) X]

/-- In the action category of a semidirect product `N ⋊[φ] K`, an arrow labelled `n` followed by
an arrow labelled `k` is the arrow labelled `k` followed by an arrow labelled `φ k n`, because
`inr k * inl n = inl (φ k n) * inr k`. This is the covariance of the two kinds of arrows. -/
theorem commSq_inl_inr {x y y' z : ActionCategory (N ⋊[φ] K) X} {t : x ⟶ y} {r : y ⟶ z}
    {l : x ⟶ y'} {b : y' ⟶ z} {n : N} {k : K} (ht : t.hom = inl n) (hr : r.hom = inr k)
    (hl : l.hom = inr k) (hb : b.hom = inl (φ k n)) : CommSq t l r b := by
  refine ⟨Functor.Elements.hom_ext ?_⟩
  rw [ActionCategory.comp_hom, ActionCategory.comp_hom, ht, hr, hl, hb]
  exact inr_mul_inl k n

end SemidirectProduct

end CategoryTheory.ActionCategory

namespace CategoryTheory.InducedCategory

/-- The **label functor** of the pullback of the action category `G ⋉ M` of a monoid action along
`σ : X → M`: it sends an arrow `h : x ⟶ y`, an element with `h • σ x = σ y`, to its label `h`. When
`G` is a group, `G ⋉ M` and its pullback are groupoids. -/
def labelFunctor (G : Type*) {M X : Type*} [Monoid G] [MulAction G M] (σ : X → M) :
    InducedCategory (ActionCategory G M) (fun x : X ↦ ActionCategory.objEquiv G M (σ x)) ⥤
      SingleObj G :=
  inducedFunctor _ ⋙ ActionCategory.π G M

@[simp]
theorem labelFunctor_map {G M X : Type*} [Monoid G] [MulAction G M] {σ : X → M}
    {x y : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (a : x ⟶ y) : (labelFunctor G σ).map a = a.hom.hom :=
  (rfl)

end CategoryTheory.InducedCategory
