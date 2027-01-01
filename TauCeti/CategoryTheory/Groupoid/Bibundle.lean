/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Action.Orbit

/-!
# Principal groupoid actions and bibundles

Let a category `C` act on a map `p : X → C` (`TauCeti.GroupoidAction C p`), an arrow `g` sending a
point `x` over its source to a point `g · x` over its target. The action is **principal over** a
map `a : X → B` (`TauCeti.GroupoidAction.IsPrincipal p a`) when `a` is invariant under the action
and any two points with the same image under `a` are related by exactly one arrow: for
`a x = a y` there is a unique arrow `g` with source `p x` and `g · x = y`. So the fibres of `a` are
the orbits of the action (`TauCeti.GroupoidAction.IsPrincipal.apply_eq_apply_iff`), and the action
is free: an arrow fixing a point is the identity at that point
(`TauCeti.GroupoidAction.IsPrincipal.act_eq_self_iff`). This is the algebraic part of a principal
bundle over `B` with structure groupoid `C`. Conversely, a free action of a groupoid is principal
over the projection to its orbit space (`TauCeti.GroupoidAction.isPrincipal_quotientMk`).

The unique arrow carrying `x` to `y` is the **division map**
`(x, y) ↦ x⁻¹ y` (`TauCeti.GroupoidAction.IsPrincipal.div`), defined on the pairs of points with the
same image under `a`. It has source `p x` and target `p y`, it carries `x` to `y`, and it is
characterized by this (`TauCeti.GroupoidAction.IsPrincipal.eq_div_iff`). It sends `(x, g · x)` to
`g` and `(x, x)` to the identity, and it is multiplicative: the arrow from `x` to `z` is the
arrow from `x` to `y` followed by the arrow from `y` to `z`
(`TauCeti.GroupoidAction.IsPrincipal.div_trans`). So the arrow from `x` to `y` is invertible, even
when `C` is not a groupoid (`TauCeti.GroupoidAction.IsPrincipal.isIso_div`), and its inverse is the
arrow from `y` to `x` (`TauCeti.GroupoidAction.IsPrincipal.div_symm`).

Actions of two categories `C` and `D` on maps `p : X → C` and `q : X → D` from the same space
form a **bibundle** (`TauCeti.GroupoidAction.IsBibundle p q`) when they commute: each action
preserves the other's anchor, and acting by an arrow of `C` and an arrow of `D` gives the same
point in either order. A bibundle between groupoids is usually written with `C` acting on the left
and `D` on the right, `x · k = k⁻¹ · x`; here both actions are written as left actions. The
bibundle is right principal when the action of `D` is principal over `p`, and biprincipal when
moreover the action of `C` is principal over `q`; these are the generalized maps and the Morita
equivalences between groupoids.

Every groupoid `C` is a bibundle between itself and itself, the *unit bibundle*. Its space is the
space of total arrows: `C` acts on their targets by composing after them, `g · a = a ≫ g`
(`TauCeti.GroupoidAction.instTotalRight`), and on their sources by composing before them with the
inverse, `k · a = k⁻¹ ≫ a` (`TauCeti.GroupoidAction.instTotalLeft`). These actions commute
(`TauCeti.GroupoidAction.isBibundle_totalRight_totalLeft`), and each is principal over the other
anchor: the arrows with the same target as `a` are the `k⁻¹ ≫ a`
(`TauCeti.GroupoidAction.isPrincipal_totalLeft`), with division map `(a, a') ↦ a ≫ a'⁻¹`
(`TauCeti.GroupoidAction.isPrincipal_totalLeft_div`), and the arrows with the same source as `a`
are the `a ≫ g` (`TauCeti.GroupoidAction.isPrincipal_totalRight`), with division map
`(a, a') ↦ a⁻¹ ≫ a'` (`TauCeti.GroupoidAction.isPrincipal_totalRight_div`).

## Main definitions

* `TauCeti.GroupoidAction.IsPrincipal p a`: the action on `p` is principal over `a`.
* `TauCeti.GroupoidAction.IsPrincipal.div`: the division map of a principal action.
* `TauCeti.GroupoidAction.IsBibundle p q`: two commuting actions.

## Main results

* `TauCeti.GroupoidAction.IsPrincipal.apply_eq_apply_iff`: the fibres of `a` are the orbits.
* `TauCeti.GroupoidAction.IsPrincipal.eq_div_iff`: the division map is the unique arrow carrying
  one point to the other.
* `TauCeti.GroupoidAction.IsPrincipal.div_trans`, `TauCeti.GroupoidAction.IsPrincipal.div_symm`:
  the division map is multiplicative.
* `TauCeti.GroupoidAction.IsPrincipal.isIso_div`: the values of the division map are invertible.
* `TauCeti.GroupoidAction.isPrincipal_quotientMk`: a free action is principal over its orbit space.
* `TauCeti.GroupoidAction.isBibundle_totalRight_totalLeft`,
  `TauCeti.GroupoidAction.isPrincipal_totalLeft`,
  `TauCeti.GroupoidAction.isPrincipal_totalRight`: the unit bibundle of a groupoid is
  biprincipal.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.7 (principal bundles over
  groupoids) and 5.4 (Morita equivalence).
* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2 (bibundles and their
  principality).
-/

public section

noncomputable section

universe u v w

open CategoryTheory

namespace TauCeti

namespace GroupoidAction

variable {C : Type u} [Category.{v} C] {X : Type w} {p : X → C} [GroupoidAction C p]
  {B : Type*}

/-! ### Principal actions -/

/-- The action of `C` on `p : X → C` is **principal over** a map `a : X → B` when `a` is invariant
under the action and two points with the same image under `a` are related by exactly one arrow:
for `a x = a y` there is a unique arrow `g` with source `p x` and `g · x = y`. -/
structure IsPrincipal (p : X → C) [GroupoidAction C p] (a : X → B) : Prop where
  /-- The map `a` is invariant under the action. -/
  apply_act (g : Quiver.Total C) (x : X) (h : g.left = p x) : a (act g x h) = a x
  /-- Two points with the same image under `a` are related by exactly one arrow. -/
  existsUnique_act_eq {x y : X} (hxy : a x = a y) :
    ∃! g : Quiver.Total C, ∃ h : g.left = p x, act g x h = y

namespace IsPrincipal

variable {a : X → B} (hP : IsPrincipal p a)
include hP

/-- **The fibres of `a` are the orbits of a principal action.** -/
theorem apply_eq_apply_iff {x y : X} :
    a x = a y ↔ ∃ g : Quiver.Total C, ∃ h : g.left = p x, act g x h = y := by
  refine ⟨fun hxy ↦ (hP.existsUnique_act_eq hxy).exists, ?_⟩
  rintro ⟨g, h, rfl⟩
  exact (hP.apply_act g x h).symm

/-- The **division map** of a principal action: the unique arrow carrying `x` to `y`, for two
points with the same image under `a`. Its source is `p x` (`div_left`) and its target `p y`
(`div_right`). -/
def div {x y : X} (hxy : a x = a y) : Quiver.Total C :=
  (hP.existsUnique_act_eq hxy).exists.choose

/-- The division map from `x` starts at `p x`. -/
theorem div_left {x y : X} (hxy : a x = a y) : (hP.div hxy).left = p x :=
  (hP.existsUnique_act_eq hxy).exists.choose_spec.choose

/-- The division map from `x` to `y` carries `x` to `y`. -/
@[simp]
theorem act_div {x y : X} (hxy : a x = a y) : act (hP.div hxy) x (hP.div_left hxy) = y :=
  (hP.existsUnique_act_eq hxy).exists.choose_spec.choose_spec

/-- The division map to `y` ends at `p y`. -/
theorem div_right {x y : X} (hxy : a x = a y) : (hP.div hxy).right = p y := by
  conv_rhs => rw [← hP.act_div hxy]
  exact (p_act _ _ _).symm

/-- **The division map is the unique arrow carrying one point to the other.** -/
theorem eq_div_iff {x y : X} (hxy : a x = a y) {g : Quiver.Total C} :
    g = hP.div hxy ↔ ∃ h : g.left = p x, act g x h = y := by
  refine ⟨?_, fun hg ↦ (hP.existsUnique_act_eq hxy).unique hg ⟨_, hP.act_div hxy⟩⟩
  rintro rfl
  exact ⟨_, hP.act_div hxy⟩

/-- The division map from `x` to `g · x` is `g`. -/
@[simp]
theorem div_act (g : Quiver.Total C) (x : X) (h : g.left = p x) :
    hP.div (hP.apply_act g x h).symm = g :=
  ((hP.eq_div_iff _).2 ⟨h, rfl⟩).symm

/-- The division map from `x` to itself is the identity at `p x`. -/
@[simp]
theorem div_self (x : X) : hP.div (rfl : a x = a x) = ⟨p x, p x, 𝟙 (p x)⟩ :=
  ((hP.eq_div_iff _).2 ⟨rfl, act_unit x⟩).symm

/-- **A principal action is free**: an arrow fixing a point is the identity at that point. -/
theorem act_eq_self_iff {g : Quiver.Total C} {x : X} (h : g.left = p x) :
    act g x h = x ↔ g = ⟨p x, p x, 𝟙 (p x)⟩ := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [← hP.div_self x]
    exact (hP.eq_div_iff _).2 ⟨h, hg⟩
  · rintro rfl
    exact act_unit x

/-- **The division map is multiplicative**: the arrow from `x` to `z` is the arrow from `x` to
`y` followed by the arrow from `y` to `z`. -/
theorem div_trans {x y z : X} (hxy : a x = a y) (hyz : a y = a z) :
    hP.div (hxy.trans hyz) =
      (hP.div hxy).comp (hP.div hyz) ((hP.div_right hxy).trans (hP.div_left hyz).symm) := by
  refine ((hP.eq_div_iff _).2 ⟨(Quiver.Total.comp_left _ _ _).trans (hP.div_left hxy), ?_⟩).symm
  rw [act_comp _ _ _ (hP.div_left hxy)]
  simp only [act_div]

/-- **The values of the division map are invertible**, for a principal action of any category: the
arrows from `x` to `y` and from `y` to `x` compose to identities in both orders. -/
theorem isIso_div {x y : X} (hxy : a x = a y) : IsIso (hP.div hxy).hom := by
  have key (g k : Quiver.Total C) (h : g.right = k.left) (h' : k.right = g.left) {m n : C}
      (h₁ : g.comp k h = ⟨m, m, 𝟙 m⟩) (h₂ : k.comp g h' = ⟨n, n, 𝟙 n⟩) : IsIso g.hom := by
    obtain ⟨l, r, f⟩ := g
    obtain ⟨r', l', f'⟩ := k
    dsimp only at h h'
    subst h h'
    rw [Quiver.Total.mk_comp_mk] at h₁ h₂
    obtain rfl : _ = m := congrArg Quiver.Total.left h₁
    obtain rfl : _ = n := congrArg Quiver.Total.left h₂
    exact ⟨f', by simpa using h₁, by simpa using h₂⟩
  exact key _ _ _ _ ((hP.div_trans hxy hxy.symm).symm.trans (hP.div_self x))
    ((hP.div_trans hxy.symm hxy).symm.trans (hP.div_self y))

/-- **The division map is compatible with inverses**: the arrow from `y` to `x` is the inverse of
the arrow from `x` to `y`, which is invertible by `isIso_div`. -/
theorem div_symm {x y : X} (hxy : a x = a y) :
    haveI := hP.isIso_div hxy
    hP.div hxy.symm = ⟨(hP.div hxy).right, (hP.div hxy).left, inv (hP.div hxy).hom⟩ := by
  have := hP.isIso_div hxy
  set g := hP.div hxy
  have hg : g.left = p x := hP.div_left hxy
  refine ((hP.eq_div_iff _).2 ⟨hP.div_right hxy, ?_⟩).symm
  exact (act_congr rfl (hP.act_div hxy).symm _ _).trans (g.act_inv_act x hg)

end IsPrincipal

/-- **A free action is principal over its orbit space**: if only identity arrows fix points, then
two points of an orbit are related by exactly one arrow. -/
theorem isPrincipal_quotientMk [IsGroupoid C]
    (hfree : ∀ (g : Quiver.Total C) (x : X) (h : g.left = p x), act g x h = x →
      g = ⟨p x, p x, 𝟙 (p x)⟩) :
    IsPrincipal p (Quotient.mk (orbitSetoid p)) where
  apply_act g x h := (Quotient.sound (orbitSetoid_iff.2 ⟨g, h, rfl⟩)).symm
  existsUnique_act_eq {x y} hxy := by
    obtain ⟨g, hg, rfl⟩ := orbitSetoid_iff.1 (Quotient.exact hxy)
    refine ⟨g, ⟨hg, rfl⟩, ?_⟩
    rintro k ⟨hk, hkx⟩
    -- The arrow `k ≫ g⁻¹` fixes `x`, so it is an identity, and `k = (k ≫ g⁻¹) ≫ g = g`.
    have hr : k.right = g.right := (p_act k x hk).symm.trans ((congrArg p hkx).trans (p_act g x hg))
    have hinv := hfree (k.comp ⟨g.right, g.left, inv g.hom⟩ hr) x
      ((Quiver.Total.comp_left _ _ _).trans hk) <| by
        rw [act_comp k _ x hk hr]
        exact (act_congr rfl hkx _ (p_act g x hg).symm).trans (g.act_inv_act x hg)
    rw [← hg] at hinv
    exact (Quiver.Total.comp_inv_comp_right k g hr (Quiver.Total.comp_right _ _ _)).symm.trans
      ((Quiver.Total.comp_congr hinv rfl _ rfl).trans (Quiver.Total.unit_comp g))

/-! ### Bibundles -/

section Bibundle

variable {D : Type*} [Category D] {q : X → D} [GroupoidAction D q]

/-- Actions of `C` on `p : X → C` and of `D` on `q : X → D` form a **bibundle** when they commute:
the action of `C` preserves `q`, the action of `D` preserves `p`, and acting by an arrow of `C` and
an arrow of `D` gives the same point in either order. For groupoids, the action of `D` is usually
written as a right action, `x · k = k⁻¹ · x`. -/
structure IsBibundle (p : X → C) (q : X → D) [GroupoidAction C p] [GroupoidAction D q] :
    Prop where
  /-- The action of `C` preserves the anchor `q`. -/
  apply_act_left (g : Quiver.Total C) (x : X) (h : g.left = p x) : q (act g x h) = q x
  /-- The action of `D` preserves the anchor `p`. -/
  apply_act_right (k : Quiver.Total D) (x : X) (h : k.left = q x) : p (act k x h) = p x
  /-- The two actions commute. -/
  act_act (g : Quiver.Total C) (k : Quiver.Total D) (x : X) (hg : g.left = p x)
    (hk : k.left = q x) :
    act g (act k x hk) (hg.trans (apply_act_right k x hk).symm) =
      act k (act g x hg) (hk.trans (apply_act_left g x hg).symm)

/-- The two actions of a bibundle form a bibundle in the opposite order. -/
theorem IsBibundle.symm (h : IsBibundle p q) : IsBibundle q p where
  apply_act_left := h.apply_act_right
  apply_act_right := h.apply_act_left
  act_act k g x hk hg := (h.act_act g k x hg hk).symm

/-- The two actions of a bibundle form a bibundle in either order. -/
theorem isBibundle_comm : IsBibundle p q ↔ IsBibundle q p :=
  ⟨IsBibundle.symm, IsBibundle.symm⟩

end Bibundle

/-! ### The unit bibundle of a groupoid -/

section Total

variable [IsGroupoid C]

/-- **The unit bibundle.** The actions of a groupoid on the targets and on the sources of its
arrows commute: `k⁻¹ ≫ (a ≫ g) = (k⁻¹ ≫ a) ≫ g`. -/
theorem isBibundle_totalRight_totalLeft :
    IsBibundle (Quiver.Total.right : Quiver.Total C → C)
      (Quiver.Total.left : Quiver.Total C → C) where
  apply_act_left _ _ _ := Quiver.Total.comp_left _ _ _
  apply_act_right _ _ _ := Quiver.Total.comp_right _ _ _
  act_act g k a hg hk := by
    simp only [act_totalRight, act_totalLeft]
    exact Quiver.Total.comp_assoc _ _ _ _ _ _ _

/-- **The action on the sources of arrows is principal over their targets.** Two arrows `a` and
`a'` with the same target differ by exactly one arrow `k`, `a' = k⁻¹ ≫ a`, namely `k = a ≫ a'⁻¹`. -/
theorem isPrincipal_totalLeft :
    IsPrincipal (Quiver.Total.left : Quiver.Total C → C)
      (Quiver.Total.right : Quiver.Total C → C) where
  apply_act _ _ _ := Quiver.Total.comp_right _ _ _
  existsUnique_act_eq {a a'} h := by
    refine ⟨a.comp ⟨a'.right, a'.left, inv a'.hom⟩ h, ⟨Quiver.Total.comp_left _ _ _,
      (act_totalLeft _ _ _).trans (Quiver.Total.inv_comp_inv_comp a a' h _)⟩, ?_⟩
    rintro k ⟨hk, hka⟩
    rw [act_totalLeft] at hka
    subst hka
    exact (Quiver.Total.comp_inv_inv_comp k a hk _).symm

/-- The division map of the action on the sources of arrows sends two arrows `a` and `a'` with the
same target to `a ≫ a'⁻¹`. -/
@[simp]
theorem isPrincipal_totalLeft_div {a a' : Quiver.Total C} (h : a.right = a'.right) :
    (isPrincipal_totalLeft (C := C)).div h = a.comp ⟨a'.right, a'.left, inv a'.hom⟩ h :=
  ((isPrincipal_totalLeft (C := C)).eq_div_iff h).2 ⟨Quiver.Total.comp_left _ _ _,
    (act_totalLeft _ _ _).trans (Quiver.Total.inv_comp_inv_comp a a' h _)⟩ |>.symm

/-- **The action on the targets of arrows is principal over their sources.** Two arrows `a` and
`a'` with the same source differ by exactly one arrow `g`, `a' = a ≫ g`, namely `g = a⁻¹ ≫ a'`. -/
theorem isPrincipal_totalRight :
    IsPrincipal (Quiver.Total.right : Quiver.Total C → C)
      (Quiver.Total.left : Quiver.Total C → C) where
  apply_act _ _ _ := Quiver.Total.comp_left _ _ _
  existsUnique_act_eq {a a'} h := by
    refine ⟨(⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp a' h,
      ⟨Quiver.Total.comp_left _ _ _, ?_⟩, ?_⟩
    · exact Quiver.Total.comp_inv_comp a a' h _
    · rintro g ⟨hg, rfl⟩
      exact (Quiver.Total.inv_comp_comp a g hg.symm _).symm

/-- The division map of the action on the targets of arrows sends two arrows `a` and `a'` with the
same source to `a⁻¹ ≫ a'`. -/
@[simp]
theorem isPrincipal_totalRight_div {a a' : Quiver.Total C} (h : a.left = a'.left) :
    (isPrincipal_totalRight (C := C)).div h =
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total C).comp a' h :=
  ((isPrincipal_totalRight (C := C)).eq_div_iff h).2
    ⟨Quiver.Total.comp_left _ _ _, Quiver.Total.comp_inv_comp a a' h _⟩ |>.symm

end Total

end GroupoidAction

end TauCeti
