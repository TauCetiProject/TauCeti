/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action
public import TauCeti.CategoryTheory.Groupoid.ActionCategory.Basic

/-!
# Action groupoids act on equivariant maps

Let a monoid `M` act on types `X` and `Y`, and let `f : X →[M] Y` be an equivariant map. The
action category `M ⋉ Y` (`CategoryTheory.ActionCategory M Y`), whose arrows `y ⟶ m • y` are
labelled by `m ∈ M`, acts on the map `x ↦ f x` from `X` to its objects
(`TauCeti.GroupoidAction.instActionCategory`): the arrow labelled `m` with source `f x` sends `x`
to `m • x`. Equivariance `f (m • x) = m • f x` says exactly that `m • x` lies over the target of
the arrow.

This is how a group action appears as a groupoid action along a moment map: for a Hamiltonian
action of a Lie group `G` with equivariant moment map `μ : P → 𝔤*`, the action groupoid
`G ⋉ 𝔤*` of the coadjoint action is the cotangent groupoid `T*G ⇉ 𝔤*`, and it acts on `P` along
`μ` by this construction.

The isotropy group at the object of `y` consists of the arrows `y ⟶ y`, whose labels are the
elements of the stabilizer of `y`: sending an arrow to its label is a group isomorphism onto the
stabilizer (`CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`). The isotropy group acts on
the fibre `f⁻¹(y)` through these labels (`TauCeti.GroupoidAction.coe_smul_actionCategory`), so
it acts freely there when `G` does (`TauCeti.GroupoidAction.isCancelSMul_isotropy`).

Its action domain, the pairs of an arrow and a point over its source, is `M × X`
(`TauCeti.GroupoidAction.actionDomainEquiv`), and read there the action map is
`(m, x) ↦ m • x` (`TauCeti.GroupoidAction.act_actionDomainEquiv`).

## Main definitions

* `TauCeti.GroupoidAction.instActionCategory`: the action of `M ⋉ Y` on an equivariant map
  `f : X →[M] Y`.
* `TauCeti.GroupoidAction.actionDomainEquiv`: the identification of its action domain with
  `M × X`.
* `CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`: the isotropy group of a group action
  groupoid at `x` is the stabilizer of `x`.

## Main results

* `CategoryTheory.ActionCategory.range_isotropy_label`: the labels of the isotropy arrows at `x`
  are the elements of the stabilizer of `x`.
* `TauCeti.GroupoidAction.isCancelSMul_isotropy`: the isotropy group at `y` acts freely on the
  fibre `f⁻¹(y)` when the points of the fibre have trivial stabilizers.

## References

* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
-/

public section

open CategoryTheory

namespace TauCeti.GroupoidAction

variable {M : Type*} [Monoid M] {X Y : Type*} [MulAction M X] [MulAction M Y]

/-- **The action groupoid acts on equivariant maps.** For an equivariant map `f : X →[M] Y`, the
action category `M ⋉ Y` acts on the map `x ↦ f x` from `X` to its objects: the arrow labelled `m`
with source `f x` sends `x` to `m • x`, which lies over its target `m • f x`. -/
instance instActionCategory (f : X →[M] Y) :
    GroupoidAction (ActionCategory M Y) (fun x ↦ ActionCategory.objEquiv M Y (f x)) where
  act a x _ := a.hom.hom • x
  p_act a x h := by
    -- The target of `a` is the translate of its source `f x` by its label.
    obtain ⟨a₁, a₂, g⟩ := a
    obtain rfl : a₁ = ActionCategory.objEquiv M Y (f x) := h
    rw [map_smul]
    exact (congrArg (ActionCategory.objEquiv M Y) g.map_val).trans (ActionCategory.back_coe a₂)
  act_unit x := one_smul M x
  act_comp a b x _ hab := by
    -- The label of a composite is the product of the labels, in the order of the action.
    have hcomp : (a.comp b hab).hom.hom = b.hom.hom * a.hom.hom := by
      rw [Quiver.Total.comp_def]
      simp
    rw [hcomp, mul_smul]

variable (f : X →[M] Y)

/-- The arrow labelled `m` acts by `m • ·`. -/
@[simp]
theorem act_actionCategory (a : Quiver.Total (ActionCategory M Y)) (x : X)
    (h : a.left = ActionCategory.objEquiv M Y (f x)) :
    act (p := fun x ↦ ActionCategory.objEquiv M Y (f x)) a x h = a.hom.hom • x :=
  (rfl)

/-- **The isotropy action is the stabilizer action.** The isotropy group of `M ⋉ Y` at the object
of `y` acts on the fibre of `f` over `y` through the labels of its arrows, which fix `y`. -/
theorem coe_smul_actionCategory {y : Y}
    (g : Isotropy (ActionCategory M Y) (ActionCategory.objEquiv M Y y))
    (z : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) :
    ((g • z : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) : X) =
      g.arrow.hom.hom • (z : X) :=
  (rfl)

/-- **The action domain is `M × X`.** For the action of `M ⋉ Y` on an equivariant map `f`, a pair
of an arrow and a point over its source is determined by the label of the arrow and the point: the
pair `(m, x)` corresponds to the arrow labelled `m` with source `f x`, together with `x`. -/
def actionDomainEquiv :
    M × X ≃ {q : Quiver.Total (ActionCategory M Y) × X //
      q.1.left = ActionCategory.objEquiv M Y (f q.2)} where
  toFun q := ⟨((ActionCategory.totalEquiv M Y).symm (q.1, f q.2), q.2),
    ActionCategory.totalEquiv_symm_apply_left _⟩
  invFun q := (q.val.1.hom.hom, q.val.2)
  left_inv q := Prod.ext (ActionCategory.totalEquiv_symm_apply_hom_hom _) rfl
  right_inv q := by
    -- The arrow `q.1` has label `q.1.hom.hom` and source `f q.2`.
    have hq : q.val.1.left.back = f q.val.2 :=
      (congrArg ActionCategory.back q.property).trans (ActionCategory.coe_back _)
    refine Subtype.ext (Prod.ext ((ActionCategory.totalEquiv M Y).symm_apply_eq.2 ?_) rfl)
    rw [ActionCategory.totalEquiv_apply, hq]

@[simp]
theorem coe_actionDomainEquiv_apply (q : M × X) :
    (actionDomainEquiv f q : Quiver.Total (ActionCategory M Y) × X) =
      ((ActionCategory.totalEquiv M Y).symm (q.1, f q.2), q.2) := by
  simp [actionDomainEquiv]

@[simp]
theorem actionDomainEquiv_symm_apply
    (q : {q : Quiver.Total (ActionCategory M Y) × X //
      q.1.left = ActionCategory.objEquiv M Y (f q.2)}) :
    (actionDomainEquiv f).symm q = (q.val.1.hom.hom, q.val.2) := by
  simp [actionDomainEquiv]

/-- Read on `M × X`, the action map is `(m, x) ↦ m • x`. -/
theorem act_actionDomainEquiv (q : M × X) :
    act (p := fun x ↦ ActionCategory.objEquiv M Y (f x)) (actionDomainEquiv f q).val.1
      (actionDomainEquiv f q).val.2 (actionDomainEquiv f q).property = q.1 • q.2 := by
  simp [actionDomainEquiv]

end TauCeti.GroupoidAction

namespace CategoryTheory.ActionCategory

open MulAction

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

variable (G) in
/-- **The isotropy group of an action groupoid is the stabilizer.** The isotropy group of
`G ⋉ X` at the object of `x`, the arrows `x ⟶ x` multiplied by `g * h = h ≫ g`, is the
stabilizer of `x`: an arrow is sent to its label
(`CategoryTheory.ActionCategory.coe_isotropyMulEquivStabilizer_apply`). It is the composite of the
identifications of both groups with the automorphism group of the object of `x`,
`TauCeti.Isotropy.mulEquivAut` and `CategoryTheory.ActionCategory.stabilizerMulEquivAut`. Every
element of the stabilizer is kept, also one acting trivially on all of `X`. -/
noncomputable def isotropyMulEquivStabilizer (x : X) :
    TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x) ≃* stabilizer G x :=
  (TauCeti.Isotropy.mulEquivAut _).trans (stabilizerMulEquivAut G x).symm

/-- The element of the stabilizer corresponding to an isotropy arrow is its label. -/
@[simp]
theorem coe_isotropyMulEquivStabilizer_apply (x : X)
    (g : TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x)) :
    (isotropyMulEquivStabilizer G x g : G) = g.arrow.hom.hom := by
  induction g using TauCeti.Isotropy.induction_on with
  | hom f =>
    rw [isotropyMulEquivStabilizer, MulEquiv.trans_apply, coe_stabilizerMulEquivAut_symm_apply,
      TauCeti.Isotropy.mulEquivAut_apply_asIso_hom, Quiver.homOfEq_rfl]

/-- The isotropy arrow corresponding to an element `g` of the stabilizer of `x` is labelled
by `g`. -/
@[simp]
theorem hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply (x : X) (g : stabilizer G x) :
    ((isotropyMulEquivStabilizer G x).symm g).arrow.hom.hom = g := by
  rw [← coe_isotropyMulEquivStabilizer_apply, MulEquiv.apply_symm_apply]

/-- The isotropy arrow corresponding to an element of the stabilizer of `x` has source `x`. -/
@[simp]
theorem left_arrow_isotropyMulEquivStabilizer_symm_apply (x : X) (g : stabilizer G x) :
    ((isotropyMulEquivStabilizer G x).symm g).arrow.left = objEquiv G X x :=
  ((isotropyMulEquivStabilizer G x).symm g).left_eq

variable (G) in
/-- **The labels of the isotropy arrows are the stabilizer.** The labels of the arrows of
`G ⋉ X` from `x` to itself are exactly the elements of `G` fixing `x`. -/
theorem range_isotropy_label (x : X) :
    Set.range (fun g : TauCeti.Isotropy (ActionCategory G X) (objEquiv G X x) ↦ g.arrow.hom.hom) =
      stabilizer G x := by
  ext g
  refine ⟨?_, fun hg ↦ ⟨(isotropyMulEquivStabilizer G x).symm ⟨g, hg⟩,
    hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply x ⟨g, hg⟩⟩⟩
  rintro ⟨k, rfl⟩
  simpa only [SetLike.mem_coe, coe_isotropyMulEquivStabilizer_apply] using
    (isotropyMulEquivStabilizer G x k).property

end CategoryTheory.ActionCategory

namespace TauCeti.GroupoidAction

open CategoryTheory MulAction

variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y] (f : X →[G] Y)

/-- An element of `G` carrying a point of the fibre `f⁻¹(y)` of an equivariant map into that
fibre is the label of an arrow of the isotropy group of `G ⋉ Y` at `y`: by equivariance it fixes
`y`. -/
theorem exists_isotropy_label_eq {y : Y} {g : G} {x x' : X} (hx : f x = y) (hx' : f x' = y)
    (hgx : g • x = x') :
    ∃ k : Isotropy (ActionCategory G Y) (ActionCategory.objEquiv G Y y), k.arrow.hom.hom = g := by
  have hg : g ∈ stabilizer G y := by
    rw [mem_stabilizer_iff, ← hx, ← map_smul, hgx, hx', hx]
  exact ⟨(ActionCategory.isotropyMulEquivStabilizer G y).symm ⟨g, hg⟩,
    ActionCategory.hom_hom_arrow_isotropyMulEquivStabilizer_symm_apply _ _⟩

/-- **The isotropy group acts freely on a fibre** of an equivariant map `f` when every point of
the fibre `f⁻¹(y)` has trivial stabilizer in `G`. -/
theorem isCancelSMul_isotropy (y : Y) (hfree : ∀ x, f x = y → stabilizer G x = ⊥) :
    IsCancelSMul (Isotropy (ActionCategory G Y) (ActionCategory.objEquiv G Y y))
      {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y} := by
  refine isCancelSMul_iff_stabilizer_eq_bot.2 fun z ↦ (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  have hgz : g.arrow.hom.hom • (z : X) = z :=
    (coe_smul_actionCategory f g z).symm.trans (congrArg Subtype.val (mem_stabilizer_iff.1 hg))
  -- The label of `g` fixes the point `z` of the fibre, so it is trivial.
  refine (ActionCategory.isotropyMulEquivStabilizer G y).injective (Subtype.ext ?_)
  rw [map_one, ActionCategory.coe_isotropyMulEquivStabilizer_apply]
  exact (Subgroup.eq_bot_iff_forall _).1
    (hfree z ((ActionCategory.objEquiv G Y).injective z.property)) _ (mem_stabilizer_iff.2 hgz)

end TauCeti.GroupoidAction
