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
it acts freely there when `G` does (`TauCeti.GroupoidAction.isCancelSMul_isotropy`). Two points of
the fibre lie in one isotropy orbit exactly when some element of `G` carries one to the other
(`TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`). So when `G` acts
transitively on `Y`, for instance on a homogeneous space `Y = G ⧸ H`, the orbit space of the
isotropy action at any `y` is the orbit space `X / G`
(`TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`), compatibly with the bijections
between isotropy quotients induced by the arrows of `G ⋉ Y`.

For any map `p : X → M ⋉ Y`, the action domain, the pairs of an arrow and a point over its source,
is `M × X` (`TauCeti.GroupoidAction.actionDomainEquiv`). When the arrows act through their labels,
as they do on an equivariant map, the action map read there is `(m, x) ↦ m • x`
(`TauCeti.GroupoidAction.act_actionDomainEquiv`).

Conversely, every action of `M ⋉ Y` on a map `p : X → M ⋉ Y` comes from an action of `M` on `X`:
`m • x` is the result of acting on `x` by the arrow labelled `m` with source `p x`
(`TauCeti.GroupoidAction.toMulAction`). For this action `p` is equivariant
(`TauCeti.GroupoidAction.back_toMulAction_smul`) and every arrow acts through its label
(`TauCeti.GroupoidAction.act_eq_toMulAction_smul`), and it is the only action of `M` on `X` with
the second property (`TauCeti.GroupoidAction.toMulAction_eq_of_act_eq_smul`).

## Main definitions

* `TauCeti.GroupoidAction.instActionCategory`: the action of `M ⋉ Y` on an equivariant map
  `f : X →[M] Y`.
* `TauCeti.GroupoidAction.actionDomainEquiv`: the identification of the action domain of a map
  `X → M ⋉ Y` with `M × X`.
* `TauCeti.GroupoidAction.toMulAction`: the action of `M` on `X` recovered from an action of
  `M ⋉ Y` on a map `X → M ⋉ Y`.
* `TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient`: for a transitive action on `Y`,
  the isotropy quotient at `y` is the orbit space `X / G`.
* `CategoryTheory.ActionCategory.isotropyMulEquivStabilizer`: the isotropy group of a group action
  groupoid at `x` is the stabilizer of `x`.

## Main results

* `TauCeti.GroupoidAction.act_eq_toMulAction_smul`,
  `TauCeti.GroupoidAction.toMulAction_eq_of_act_eq_smul`: the recovered action of `M` is the
  unique one for which every arrow acts through its label.
* `CategoryTheory.ActionCategory.range_isotropy_label`: the labels of the isotropy arrows at `x`
  are the elements of the stabilizer of `x`.
* `TauCeti.GroupoidAction.isCancelSMul_isotropy`: the isotropy group at `y` acts freely on the
  fibre `f⁻¹(y)` when the points of the fibre have trivial stabilizers.
* `TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`: two points of the fibre
  have the same isotropy orbit exactly when they lie in one `G`-orbit.
* `TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv`: these
  identifications are compatible with the arrow-induced bijections of isotropy quotients.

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
    rw [ActionCategory.comp_hom_hom, mul_smul]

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

/-- An arrow `y ⟶ y'` of `M ⋉ Y` moves the points of the fibre `f⁻¹(y)` by its label. -/
theorem coe_fiberMap_actionCategory {y y' : Y}
    (φ : ActionCategory.objEquiv M Y y ⟶ ActionCategory.objEquiv M Y y')
    (x : {z : X // ActionCategory.objEquiv M Y (f z) = ActionCategory.objEquiv M Y y}) :
    (fiberMap (p := fun z ↦ ActionCategory.objEquiv M Y (f z)) φ x : X) = φ.hom • (x : X) :=
  (coe_fiberMap φ x).trans (act_actionCategory f _ _ _)

end TauCeti.GroupoidAction

namespace TauCeti.GroupoidAction

/-! ### The action domain of an action of an action category -/

section ActionDomain

variable {M : Type*} [Monoid M] {X Y : Type*} [MulAction M Y] (p : X → ActionCategory M Y)

/-- **The action domain is `M × X`.** For a map `p` from `X` to the objects of `M ⋉ Y`, a pair of an
arrow and a point over its source is determined by the label of the arrow and the point: the pair
`(m, x)` corresponds to the arrow labelled `m` with source `p x`, together with `x`. -/
def actionDomainEquiv :
    M × X ≃ {q : Quiver.Total (ActionCategory M Y) × X // q.1.left = p q.2} where
  toFun q := ⟨((ActionCategory.totalEquiv M Y).symm (q.1, (p q.2).back), q.2),
    ActionCategory.totalEquiv_symm_apply_left_back q.1 (p q.2)⟩
  invFun q := (q.val.1.hom.hom, q.val.2)
  left_inv q := Prod.ext (ActionCategory.totalEquiv_symm_apply_hom_hom _) rfl
  right_inv q := by
    -- The arrow `q.1` has label `q.1.hom.hom` and source `p q.2`.
    have hq : q.val.1.left.back = (p q.val.2).back := congrArg ActionCategory.back q.property
    refine Subtype.ext (Prod.ext ((ActionCategory.totalEquiv M Y).symm_apply_eq.2 ?_) rfl)
    rw [ActionCategory.totalEquiv_apply, hq]

@[simp]
theorem coe_actionDomainEquiv_apply (q : M × X) :
    (actionDomainEquiv p q : Quiver.Total (ActionCategory M Y) × X) =
      ((ActionCategory.totalEquiv M Y).symm (q.1, (p q.2).back), q.2) := by
  simp [actionDomainEquiv]

@[simp]
theorem actionDomainEquiv_symm_apply
    (q : {q : Quiver.Total (ActionCategory M Y) × X // q.1.left = p q.2}) :
    (actionDomainEquiv p).symm q = (q.val.1.hom.hom, q.val.2) := by
  simp [actionDomainEquiv]

variable {p} in
/-- When the arrows of `M ⋉ Y` act on `p` through their labels, the action map, read on `M × X`, is
`(m, x) ↦ m • x`. -/
theorem act_actionDomainEquiv [MulAction M X] [GroupoidAction (ActionCategory M Y) p]
    (hact : ∀ (a : Quiver.Total (ActionCategory M Y)) (x : X) (h : a.left = p x),
      act a x h = a.hom.hom • x) (q : M × X) :
    act (actionDomainEquiv p q).val.1 (actionDomainEquiv p q).val.2
      (actionDomainEquiv p q).property = q.1 • q.2 := by
  rw [hact]
  simp [actionDomainEquiv]

end ActionDomain

/-! ### The monoid action underlying an action of an action category -/

section ToMulAction

variable {M : Type*} [Monoid M] {X Y : Type*} [MulAction M Y]

section Def

variable (p : X → ActionCategory M Y) [GroupoidAction (ActionCategory M Y) p]

/-- **An action of `M ⋉ Y` is an action of `M`.** For an action of the action category `M ⋉ Y` on
a map `p : X → M ⋉ Y`, the monoid `M` acts on `X`: `m • x` is the result of acting on `x` by the
arrow labelled `m` with source `p x`. -/
@[instance_reducible]
def toMulAction : MulAction M X where
  smul m x := act ((ActionCategory.totalEquiv M Y).symm (m, (p x).back)) x
    (ActionCategory.totalEquiv_symm_apply_left_back m (p x))
  one_smul x :=
    -- The arrow labelled `1` with source `p x` is the identity of `p x`.
    (act_congr (p := p) (a' := ⟨p x, p x, 𝟙 (p x)⟩)
      ((ActionCategory.totalEquiv M Y).symm_apply_eq.2 (by
        simp only [ActionCategory.totalEquiv_apply, ActionCategory.id_hom])) rfl _ rfl).trans
      (act_unit x)
  mul_smul m n x := by
    -- The arrow labelled `m * n` with source `p x` is the composite of the arrow `a` labelled `n`
    -- with source `p x` and the arrow `b` labelled `m` with source `p (a · x)`.
    let a := (ActionCategory.totalEquiv M Y).symm (n, (p x).back)
    have ha : a.left = p x := ActionCategory.totalEquiv_symm_apply_left_back n (p x)
    let b := (ActionCategory.totalEquiv M Y).symm (m, (p (act a x ha)).back)
    have hb : b.left = p (act a x ha) := ActionCategory.totalEquiv_symm_apply_left_back m _
    have hab : a.right = b.left := (p_act a x ha).symm.trans hb.symm
    have han : a.hom.hom = n := ActionCategory.totalEquiv_symm_apply_hom_hom _
    have hbm : b.hom.hom = m := ActionCategory.totalEquiv_symm_apply_hom_hom _
    refine (act_congr ((ActionCategory.totalEquiv M Y).symm_apply_eq.2 ?_) rfl _ _).trans
      (act_comp a b x ha hab)
    rw [ActionCategory.totalEquiv_apply, ActionCategory.comp_hom_hom, Quiver.Total.comp_left, han,
      hbm, ha]

/-- In the action of `M` underlying an action of `M ⋉ Y`, `m` acts on `x` by the arrow labelled
`m` with source `p x`. -/
theorem toMulAction_smul (m : M) (x : X) :
    letI := toMulAction p
    m • x = act ((ActionCategory.totalEquiv M Y).symm (m, (p x).back)) x
      (ActionCategory.totalEquiv_symm_apply_left_back m (p x)) :=
  (rfl)

end Def

variable {p : X → ActionCategory M Y} [GroupoidAction (ActionCategory M Y) p]

/-- **The groupoid action is recovered from the monoid action**: every arrow of `M ⋉ Y` acts
through its label. -/
theorem act_eq_toMulAction_smul (a : Quiver.Total (ActionCategory M Y)) (x : X)
    (h : a.left = p x) :
    letI := toMulAction p
    act a x h = a.hom.hom • x := by
  let := toMulAction p
  rw [toMulAction_smul]
  exact act_congr ((ActionCategory.totalEquiv M Y).eq_symm_apply.2
    ((ActionCategory.totalEquiv_apply a).trans
      (congrArg (fun y : ActionCategory M Y ↦ (a.hom.hom, y.back)) h))) rfl _ _

/-- If the arrows of `M ⋉ Y` act on `p : X → M ⋉ Y` through their labels, for an action of `M` on
`X`, then `p` is equivariant. -/
theorem back_smul_of_act_eq_smul [MulAction M X]
    (hact : ∀ (a : Quiver.Total (ActionCategory M Y)) (x : X) (h : a.left = p x),
      act a x h = a.hom.hom • x) (m : M) (x : X) :
    (p (m • x)).back = m • (p x).back := by
  have h := p_act ((ActionCategory.totalEquiv M Y).symm (m, (p x).back)) x
    (ActionCategory.totalEquiv_symm_apply_left_back m (p x))
  rw [hact, ActionCategory.totalEquiv_symm_apply_hom_hom,
    ActionCategory.totalEquiv_symm_apply_right] at h
  exact (congrArg ActionCategory.back h).trans (ActionCategory.coe_back _)

/-- The anchor of an action of `M ⋉ Y` is equivariant for the underlying action of `M`. -/
theorem back_toMulAction_smul (m : M) (x : X) :
    letI := toMulAction p
    (p (m • x)).back = m • (p x).back :=
  letI := toMulAction p
  back_smul_of_act_eq_smul act_eq_toMulAction_smul m x

/-- **Uniqueness of the underlying action.** The only action of `M` on `X` for which every arrow
of `M ⋉ Y` acts through its label is `TauCeti.GroupoidAction.toMulAction`. -/
theorem toMulAction_eq_of_act_eq_smul [inst : MulAction M X]
    (hact : ∀ (a : Quiver.Total (ActionCategory M Y)) (x : X) (h : a.left = p x),
      act a x h = a.hom.hom • x) :
    toMulAction p = inst := by
  ext m x
  exact (toMulAction_smul p m x).trans ((hact _ x _).trans
    (congrArg (· • x) (ActionCategory.totalEquiv_symm_apply_hom_hom (m, (p x).back))))

/-- The action of `M` underlying the action of `M ⋉ Y` on an equivariant map `X →[M] Y` is the
given action of `M` on `X`. -/
theorem toMulAction_objEquiv [inst : MulAction M X] (f : X →[M] Y) :
    toMulAction (fun x ↦ ActionCategory.objEquiv M Y (f x)) = inst :=
  toMulAction_eq_of_act_eq_smul (act_actionCategory f)

end ToMulAction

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

/-- **Isotropy orbits are `G`-orbits.** Two points of the fibre `f⁻¹(y)` of an equivariant map
have the same class in the orbit space of the isotropy group of `G ⋉ Y` at `y` exactly when some
element of `G` carries the first to the second: by equivariance such an element fixes `y`, so it
labels an arrow `y ⟶ y`. -/
theorem isotropyQuotient_mk_eq_mk_iff_exists_smul_eq {y : Y}
    (x x' : {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y}) :
    (Quotient.mk'' x : IsotropyQuotient (ActionCategory G Y)
        (fun z ↦ ActionCategory.objEquiv G Y (f z)) (ActionCategory.objEquiv G Y y)) =
      Quotient.mk'' x' ↔ ∃ g : G, g • (x : X) = x' := by
  rw [isotropyQuotient_mk_eq_mk_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ.hom, (coe_fiberMap_actionCategory f φ x).symm.trans (congrArg Subtype.val hφ)⟩
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := exists_isotropy_label_eq f
      ((ActionCategory.objEquiv G Y).injective x.property)
      ((ActionCategory.objEquiv G Y).injective x'.property) hg
    induction k using Isotropy.induction_on with
    | hom φ => exact ⟨φ, Subtype.ext ((coe_fiberMap_actionCategory f φ x).trans (hk ▸ hg))⟩

/-- The `G`-orbit of a point is invariant under the action of `G ⋉ Y`. -/
private theorem mk_act_actionCategory (a : Quiver.Total (ActionCategory G Y)) (x : X)
    (h : a.left = ActionCategory.objEquiv G Y (f x)) :
    (Quotient.mk'' (act (p := fun z ↦ ActionCategory.objEquiv G Y (f z)) a x h) :
      orbitRel.Quotient G X) = Quotient.mk'' x := by
  rw [act_actionCategory]
  exact Quotient.sound' (orbitRel_apply.2 (mem_orbit _ _))

variable [IsPretransitive G Y]

/-- **The isotropy quotient of a transitive action groupoid is the orbit space.** When `G` acts
transitively on `Y`, the orbit space `f⁻¹(y) / Γ_y` of the isotropy group of `G ⋉ Y` at `y`
acting on the fibre of an equivariant map `f : X →[G] Y` is the orbit space `X / G`, by
`[x] ↦ [x]`: every `G`-orbit meets the fibre, and two points of the fibre lie in one `G`-orbit
exactly when they lie in one isotropy orbit
(`TauCeti.GroupoidAction.isotropyQuotient_mk_eq_mk_iff_exists_smul_eq`). With `Y = G ⧸ G_y`, this
identifies `X / G` with `f⁻¹(y) / G_y`. -/
noncomputable def isotropyQuotientEquivOrbitRelQuotient (y : Y) :
    IsotropyQuotient (ActionCategory G Y) (fun z ↦ ActionCategory.objEquiv G Y (f z))
        (ActionCategory.objEquiv G Y y) ≃ orbitRel.Quotient G X :=
  Equiv.ofBijective
    (isotropyQuotientLift (fun x ↦ (Quotient.mk'' (x : X) : orbitRel.Quotient G X))
      fun φ x ↦ (congrArg _ (coe_fiberMap φ x)).trans (mk_act_actionCategory f _ _ _))
    ⟨by
      intro q q' hqq'
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective q
      obtain ⟨x', rfl⟩ := Quotient.mk''_surjective q'
      rw [isotropyQuotientLift_mk, isotropyQuotientLift_mk] at hqq'
      obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact' hqq'))
      exact ((isotropyQuotient_mk_eq_mk_iff_exists_smul_eq f x' x).2 ⟨g, hg⟩).symm,
    by
      rintro ⟨x⟩
      obtain ⟨g, hg⟩ := exists_smul_eq G (f x) y
      refine ⟨Quotient.mk'' ⟨g • x, congrArg (ActionCategory.objEquiv G Y)
        (by rw [map_smul, hg])⟩, ?_⟩
      rw [isotropyQuotientLift_mk]
      exact Quotient.sound' (orbitRel_apply.2 (mem_orbit _ _))⟩

/-- `TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient` sends the isotropy orbit of a
point of the fibre to its `G`-orbit. -/
@[simp]
theorem isotropyQuotientEquivOrbitRelQuotient_mk (y : Y)
    (x : {z : X // ActionCategory.objEquiv G Y (f z) = ActionCategory.objEquiv G Y y}) :
    isotropyQuotientEquivOrbitRelQuotient f y (Quotient.mk'' x) = Quotient.mk'' (x : X) :=
  isotropyQuotientLift_mk _ _ x

/-- The inverse of `TauCeti.GroupoidAction.isotropyQuotientEquivOrbitRelQuotient` sends the
`G`-orbit of a point `x` of the fibre `f⁻¹(y)` to its isotropy orbit. -/
theorem isotropyQuotientEquivOrbitRelQuotient_symm_mk {y : Y} (x : X) (hx : f x = y) :
    (isotropyQuotientEquivOrbitRelQuotient f y).symm (Quotient.mk'' x) =
      Quotient.mk'' ⟨x, congrArg (ActionCategory.objEquiv G Y) hx⟩ := by
  rw [Equiv.symm_apply_eq, isotropyQuotientEquivOrbitRelQuotient_mk]

/-- The identifications of the isotropy quotients at `y` and at `y'` with `X / G` are compatible
with the bijection `[x] ↦ [φ · x]` induced by an arrow `φ : y ⟶ y'`
(`TauCeti.GroupoidAction.isotropyQuotientEquiv`). -/
theorem isotropyQuotientEquivOrbitRelQuotient_isotropyQuotientEquiv {y y' : Y}
    (φ : ActionCategory.objEquiv G Y y ⟶ ActionCategory.objEquiv G Y y')
    (q : IsotropyQuotient (ActionCategory G Y) (fun z ↦ ActionCategory.objEquiv G Y (f z))
      (ActionCategory.objEquiv G Y y)) :
    isotropyQuotientEquivOrbitRelQuotient f y' (isotropyQuotientEquiv φ q) =
      isotropyQuotientEquivOrbitRelQuotient f y q :=
  isotropyQuotientLift_isotropyQuotientEquiv _ (mk_act_actionCategory f) φ q

end TauCeti.GroupoidAction
