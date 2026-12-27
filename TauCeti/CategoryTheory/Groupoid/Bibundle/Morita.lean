/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import TauCeti.CategoryTheory.Groupoid.Bibundle

/-!
# Orbits and isotropy groups of a biprincipal bibundle

Let categories `C` and `D` act on maps `p : X → C` and `q : X → D` by commuting actions, a bibundle
(`TauCeti.GroupoidAction.IsBibundle p q`). Write the action of `D` as a right action,
`x · k = k⁻¹ · x`. The bibundle is *right principal* when the action of `D` is principal over `p`
(`TauCeti.GroupoidAction.IsPrincipal q p`): the fibres of `p` are the orbits of `D`, and two points
of one fibre are related by exactly one arrow of `D`. It is *biprincipal* when moreover the action
of `C` is principal over `q`. The predicate `TauCeti.GroupoidAction.IsPrincipal` does not include
surjectivity of the map that the action is principal over, which the usual definition of a principal
bibundle requires; results that need it assume it separately. A biprincipal bibundle between
groupoids whose anchors are both surjective is a Morita equivalence, and this file proves the two
invariants of a Morita equivalence: it identifies the orbit spaces of the two groupoids, and the
isotropy groups at corresponding points.

* **Arrows correspond.** For a right principal bibundle, an arrow `f : p x ⟶ p y` gives an arrow
  `q x ⟶ q y` of `D`: the unique arrow carrying `f · x` to `y`, which lies over `p y` like `y`
  (`TauCeti.GroupoidAction.IsBibundle.nonempty_hom_of_isPrincipal`). For a biprincipal bibundle,
  `p x` and `p y` are joined by an arrow exactly when `q x` and `q y` are
  (`TauCeti.GroupoidAction.IsBibundle.nonempty_hom_iff`).
* **Orbit spaces.** For groupoids, the orbit space of `C` is the quotient of its objects by
  isomorphism, `Quotient (isIsomorphicSetoid C)`, which carries the coarse topology of an
  orbifold. A right principal bibundle with `p` surjective induces the map of orbit spaces
  `[p x] ↦ [q x]` (`TauCeti.GroupoidAction.IsBibundle.isomorphismClassesMap`), and the class of
  `c` goes to the class of `d` exactly when some point of `X` lies over both
  (`TauCeti.GroupoidAction.IsBibundle.isomorphismClassesMap_mk_eq_mk_iff`). A biprincipal bibundle
  with surjective anchors makes it a bijection
  (`TauCeti.GroupoidAction.IsBibundle.isomorphismClassesEquiv`), whose inverse is the map of the
  bibundle read in the opposite order.
* **Isotropy groups.** For a biprincipal bibundle, an isotropy arrow `g` of `C` at `p x`
  corresponds to the unique isotropy arrow `k` of `D` at `q x` with `g · x = x · k`, that is
  `k · (g · x) = x` with both actions written on the left. This is a group isomorphism
  `Isotropy C (p x) ≃* Isotropy D (q x)`
  (`TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv`), with no hypothesis on the categories:
  in any category the isotropy arrows form a monoid. So a Morita equivalence keeps every
  isotropy arrow, ineffective ones included. For instance, the action groupoid of `ℤ / 2` acting
  on `ℝ` by negation, with isotropy `ℤ / 2` at `0`, admits no biprincipal bibundle with surjective
  anchors to the unit groupoid of its orbit space, whose isotropy groups are trivial. The isotropy
  groups at `p x` and `q x` already have the same size when each action is principal over the other
  anchor, commuting or not: if the action of `C` is principal over a map `a`, acting on `x`
  identifies the isotropy group at `p x` with the points over both `p x` and `a x`
  (`TauCeti.GroupoidAction.IsPrincipal.isotropyEquiv`).

For the unit bibundle of a groupoid, its arrows acted on at both ends, the map of orbit spaces is
the identity (`TauCeti.GroupoidAction.isomorphismClassesMap_totalRight_totalLeft`).

These are the algebraic halves of the statements that Morita equivalent Lie groupoids have
homeomorphic orbit spaces and isomorphic isotropy groups; with a slice presentation of a locally
free proper action, whose Morita bibundle to the action groupoid is
`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`, they compare the coarse space
and the structure groups of an orbifold with the orbits and stabilizers of the action.

## Main definitions

* `TauCeti.GroupoidAction.IsBibundle.isomorphismClassesMap`: the map of orbit spaces of a right
  principal bibundle with `p` surjective.
* `TauCeti.GroupoidAction.IsBibundle.isomorphismClassesEquiv`: the bijection of orbit spaces of a
  biprincipal bibundle with surjective anchors.
* `TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv`: the isomorphism of isotropy groups at
  corresponding points of a biprincipal bibundle.
* `TauCeti.GroupoidAction.IsPrincipal.isotropyEquiv`: the isotropy group of a principal action
  as a fibre.

## Main results

* `TauCeti.GroupoidAction.IsBibundle.nonempty_hom_iff`: objects in the image of the anchors are
  joined by arrows on one side exactly when they are on the other.
* `TauCeti.GroupoidAction.IsBibundle.isomorphismClassesMap_mk_eq_mk_iff`: the orbit
  correspondence.
* `TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv_apply_eq_iff`: the characterization of the
  isomorphism of isotropy groups.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalent
  groupoids have homeomorphic orbit spaces and isomorphic isotropy groups).
* C. Blohmann, *Stacky Lie groups*, Int. Math. Res. Not. IMRN 2008, Section 2 (principal
  bibundles; in arXiv:math/0702399v3, Definition 2.10, where (P1) is the surjectivity).
-/

public section

noncomputable section

open CategoryTheory Function

namespace TauCeti

namespace GroupoidAction

variable {C : Type*} [Category C] {D : Type*} [Category D] {X : Type*} {p : X → C} {q : X → D}
  [GroupoidAction C p] [GroupoidAction D q]

namespace IsBibundle

variable (hb : IsBibundle p q)
include hb

/-! ### Arrows between the anchors -/

/-- **A right principal bibundle carries arrows of `C` to arrows of `D`.** If the action of `D` is
principal over `p`, an arrow `f : p x ⟶ p y` gives an arrow `q x ⟶ q y`: the unique arrow of `D`
carrying `f · x` to `y`, two points over `p y`, and `f · x` lies over `q x`. -/
theorem nonempty_hom_of_isPrincipal (hD : IsPrincipal q p) {x y : X} (f : p x ⟶ p y) :
    Nonempty (q x ⟶ q y) := by
  set a : Quiver.Total C := ⟨p x, p y, f⟩
  have hz : p (act a x rfl) = p y := p_act a x rfl
  exact ⟨Quiver.homOfEq (hD.div hz).hom
    ((hD.div_left hz).trans (hb.apply_act_left a x rfl)) (hD.div_right hz)⟩

/-- **Arrows correspond under a biprincipal bibundle.** The objects `p x` and `p y` of `C` are
joined by an arrow exactly when `q x` and `q y` are joined by an arrow of `D`. -/
theorem nonempty_hom_iff (hC : IsPrincipal p q) (hD : IsPrincipal q p) {x y : X} :
    Nonempty (p x ⟶ p y) ↔ Nonempty (q x ⟶ q y) :=
  ⟨fun ⟨f⟩ ↦ hb.nonempty_hom_of_isPrincipal hD f,
    fun ⟨k⟩ ↦ hb.symm.nonempty_hom_of_isPrincipal hC k⟩

/-- For a right principal bibundle into a groupoid `D`, isomorphic anchors `p x ≅ p y` give
isomorphic anchors `q x ≅ q y`. -/
theorem isIsomorphic_of_isPrincipal [IsGroupoid D] (hD : IsPrincipal q p) {x y : X}
    (h : IsIsomorphic (p x) (p y)) : IsIsomorphic (q x) (q y) :=
  let ⟨e⟩ := h
  let ⟨k⟩ := hb.nonempty_hom_of_isPrincipal hD e.hom
  ⟨asIso k⟩

/-! ### Orbit spaces -/

section IsomorphismClasses

variable [IsGroupoid D] (hD : IsPrincipal q p) (hp : Surjective p)

/-- **The map of orbit spaces of a right principal bibundle.** For a bibundle whose action of the
groupoid `D` is principal over a surjective anchor `p`, the isomorphism class of `p x` goes to the
isomorphism class of `q x` (`isomorphismClassesMap_mk`). This does not depend on the point `x`
over `p x`, since any two such points are related by an arrow of `D`. -/
def isomorphismClassesMap :
    Quotient (isIsomorphicSetoid C) → Quotient (isIsomorphicSetoid D) :=
  Quotient.lift (fun c ↦ Quotient.mk _ (q (surjInv hp c))) fun c c' h ↦
    Quotient.sound <| hb.isIsomorphic_of_isPrincipal hD <| by
      rwa [surjInv_eq hp c, surjInv_eq hp c']

/-- The map of orbit spaces sends the isomorphism class of `p x` to that of `q x`. -/
@[simp]
theorem isomorphismClassesMap_mk (x : X) :
    hb.isomorphismClassesMap hD hp (Quotient.mk _ (p x)) = Quotient.mk _ (q x) :=
  Quotient.sound <| hb.isIsomorphic_of_isPrincipal hD <| by
    rw [surjInv_eq hp (p x)]
    exact ⟨Iso.refl _⟩

/-- The map of orbit spaces composed with the projection to isomorphism classes of `C` along `p`
is the projection to isomorphism classes of `D` along `q`. -/
theorem isomorphismClassesMap_comp_mk :
    hb.isomorphismClassesMap hD hp ∘ (Quotient.mk (isIsomorphicSetoid C) ∘ p) =
      Quotient.mk (isIsomorphicSetoid D) ∘ q :=
  funext (hb.isomorphismClassesMap_mk hD hp)

/-- **The orbit correspondence of a right principal bibundle.** When `p` is surjective, the map of
orbit spaces sends the class of `c` to the class of `d` exactly when some point of `X` lies over `c`
and over `d`. -/
theorem isomorphismClassesMap_mk_eq_mk_iff {c : C} {d : D} :
    hb.isomorphismClassesMap hD hp (Quotient.mk _ c) = Quotient.mk _ d ↔
      ∃ x, p x = c ∧ q x = d := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hp c
    rw [isomorphismClassesMap_mk] at h
    obtain ⟨e⟩ := Quotient.exact h
    -- Acting by the arrow `q x ⟶ d` moves `x` over `d` and keeps it over `p x`.
    set k : Quiver.Total D := ⟨q x, d, e.hom⟩
    exact ⟨act k x rfl, hb.apply_act_right k x rfl, p_act k x rfl⟩
  · rintro ⟨x, rfl, rfl⟩
    exact hb.isomorphismClassesMap_mk hD hp x

end IsomorphismClasses

variable [IsGroupoid C] [IsGroupoid D] (hC : IsPrincipal p q) (hD : IsPrincipal q p)
  (hp : Surjective p) (hq : Surjective q)

/-- **A biprincipal bibundle identifies the orbit spaces.** For a bibundle between groupoids whose
actions are principal over the surjective anchors `q` and `p`, the isomorphism class of `p x`
corresponds to the isomorphism class of `q x`. The inverse is the map of orbit spaces of the
bibundle read in the opposite order. -/
def isomorphismClassesEquiv :
    Quotient (isIsomorphicSetoid C) ≃ Quotient (isIsomorphicSetoid D) where
  toFun := hb.isomorphismClassesMap hD hp
  invFun := hb.symm.isomorphismClassesMap hC hq
  left_inv c := by
    induction c using Quotient.inductionOn with
    | h c =>
      obtain ⟨x, rfl⟩ := hp c
      rw [isomorphismClassesMap_mk, isomorphismClassesMap_mk]
  right_inv d := by
    induction d using Quotient.inductionOn with
    | h d =>
      obtain ⟨x, rfl⟩ := hq d
      rw [isomorphismClassesMap_mk, isomorphismClassesMap_mk]

@[simp]
theorem coe_isomorphismClassesEquiv :
    ⇑(hb.isomorphismClassesEquiv hC hD hp hq) = hb.isomorphismClassesMap hD hp :=
  (rfl)

@[simp]
theorem coe_isomorphismClassesEquiv_symm :
    ⇑(hb.isomorphismClassesEquiv hC hD hp hq).symm = hb.symm.isomorphismClassesMap hC hq :=
  (rfl)

/-- The bijection of orbit spaces sends the isomorphism class of `p x` to that of `q x`. -/
theorem isomorphismClassesEquiv_mk (x : X) :
    hb.isomorphismClassesEquiv hC hD hp hq (Quotient.mk _ (p x)) = Quotient.mk _ (q x) :=
  hb.isomorphismClassesMap_mk hD hp x

/-- The inverse bijection of orbit spaces sends the isomorphism class of `q x` to that of
`p x`. -/
theorem isomorphismClassesEquiv_symm_mk (x : X) :
    (hb.isomorphismClassesEquiv hC hD hp hq).symm (Quotient.mk _ (q x)) = Quotient.mk _ (p x) :=
  hb.symm.isomorphismClassesMap_mk hC hq x

/-! ### Isotropy groups -/

section Isotropy

omit [IsGroupoid C] [IsGroupoid D]

variable (x : X)

/-- The isotropy arrow of `D` at `q x` carrying `g · x` back to `x`, for an isotropy arrow `g` of
`C` at `p x`. -/
private def isotropyFun (g : Isotropy C (p x)) : Isotropy D (q x) :=
  ⟨hD.div ((p_act g.arrow x g.left_eq).trans g.right_eq),
    (hD.div_left _).trans (hb.apply_act_left _ _ _), hD.div_right _⟩

private theorem act_isotropyFun (g : Isotropy C (p x)) :
    act (isotropyFun hb hD x g).arrow (act g.arrow x g.left_eq) (hD.div_left _) = x :=
  hD.act_div _

/-- An isotropy arrow `k` of `D` at `q x` is the arrow of `isotropyFun` at `g` exactly when it
carries `g · x` back to `x`. -/
private theorem isotropyFun_eq_iff (g : Isotropy C (p x)) (k : Isotropy D (q x))
    (hk : k.arrow.left = q (act g.arrow x g.left_eq)) :
    isotropyFun hb hD x g = k ↔ act k.arrow (act g.arrow x g.left_eq) hk = x := by
  rw [Isotropy.ext_iff, eq_comm]
  exact (hD.eq_div_iff _).trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hk, h⟩⟩

/-- If `k` carries `g · x` back to `x`, then `g` carries `k · x` back to `x`, since the two
actions commute. -/
private theorem act_act_eq_self (g : Isotropy C (p x)) (k : Isotropy D (q x))
    (hk : k.arrow.left = q (act g.arrow x g.left_eq))
    (hg : g.arrow.left = p (act k.arrow x k.left_eq))
    (h : act k.arrow (act g.arrow x g.left_eq) hk = x) :
    act g.arrow (act k.arrow x k.left_eq) hg = x :=
  (hb.act_act g.arrow k.arrow x g.left_eq k.left_eq).trans h

private theorem isotropyFun_symm_isotropyFun (g : Isotropy C (p x)) :
    isotropyFun hb.symm hC x (isotropyFun hb hD x g) = g := by
  set k := isotropyFun hb hD x g
  rw [isotropyFun_eq_iff hb.symm hC x k g
    (g.left_eq.trans (hb.apply_act_right k.arrow x k.left_eq).symm)]
  exact act_act_eq_self hb x g k _ _ (act_isotropyFun hb hD x g)

private theorem isotropyFun_mul (g g' : Isotropy C (p x)) :
    isotropyFun hb hD x (g * g') = isotropyFun hb hD x g * isotropyFun hb hD x g' := by
  set k := isotropyFun hb hD x g
  set k' := isotropyFun hb hD x g'
  have hk : act k.arrow (act g.arrow x g.left_eq) (hD.div_left _) = x := act_isotropyFun hb hD x g
  have hk' : act k'.arrow (act g'.arrow x g'.left_eq) (hD.div_left _) = x :=
    act_isotropyFun hb hD x g'
  -- `y = g' · x` and `z = g · y = (g * g') · x` lie over `p x` and over `q x`.
  set y := act g'.arrow x g'.left_eq
  have hy : p y = p x := (p_act _ _ _).trans g'.right_eq
  have hqy : q y = q x := hb.apply_act_left _ _ _
  have hg : g.arrow.left = p y := g.left_eq.trans hy.symm
  set z := act g.arrow y hg
  have hqz : q z = q x := (hb.apply_act_left _ _ _).trans hqy
  have hz : act (g * g').arrow x (g * g').left_eq = z := act_arrow_mul g g' x _ _ _
  rw [isotropyFun_eq_iff hb hD x _ _ ((k * k').left_eq.trans (hb.apply_act_left _ _ _).symm)]
  -- `(k * k') · z = k · (k' · (g · y)) = k · (g · (k' · y)) = k · (g · x) = x`.
  have h₁ : k.arrow.left = q (act k'.arrow z (k'.left_eq.trans hqz.symm)) :=
    k.left_eq.trans ((p_act _ _ _).trans k'.right_eq).symm
  have h₂ : g.arrow.left = p (act k'.arrow y (k'.left_eq.trans hqy.symm)) :=
    g.left_eq.trans ((hb.apply_act_right _ _ _).trans hy).symm
  have h₃ : k.arrow.left = q (act g.arrow (act k'.arrow y (k'.left_eq.trans hqy.symm)) h₂) :=
    k.left_eq.trans ((hb.apply_act_left _ _ _).trans ((p_act _ _ _).trans k'.right_eq)).symm
  calc _ = act (k * k').arrow z ((k * k').left_eq.trans hqz.symm) := act_congr rfl hz _ _
    _ = act k.arrow (act k'.arrow z (k'.left_eq.trans hqz.symm)) h₁ := act_arrow_mul k k' z _ _ _
    _ = act k.arrow (act g.arrow (act k'.arrow y (k'.left_eq.trans hqy.symm)) h₂) h₃ :=
      act_congr rfl (hb.act_act g.arrow k'.arrow y hg _).symm _ _
    _ = act k.arrow (act g.arrow x g.left_eq) (hD.div_left _) :=
      act_congr rfl (act_congr rfl hk' _ _) _ _
    _ = x := hk

/-- **A biprincipal bibundle identifies the isotropy groups.** An isotropy arrow `g` of `C` at
`p x` corresponds to the unique isotropy arrow `k` of `D` at `q x` with `g · x = x · k` for the
right action `x · k = k⁻¹ · x` of `D`, that is with `k · (g · x) = x`
(`isotropyMulEquiv_apply_eq_iff`). No hypothesis on the categories is needed. -/
def isotropyMulEquiv : Isotropy C (p x) ≃* Isotropy D (q x) where
  toFun := isotropyFun hb hD x
  invFun := isotropyFun hb.symm hC x
  left_inv := isotropyFun_symm_isotropyFun hb hC hD x
  right_inv := isotropyFun_symm_isotropyFun hb.symm hD hC x
  map_mul' := isotropyFun_mul hb hD x

/-- **The isomorphism of isotropy groups.** It sends `g` to `k` exactly when `k · (g · x) = x`. -/
theorem isotropyMulEquiv_apply_eq_iff (g : Isotropy C (p x)) (k : Isotropy D (q x))
    (hk : k.arrow.left = q (act g.arrow x g.left_eq)) :
    hb.isotropyMulEquiv hC hD x g = k ↔ act k.arrow (act g.arrow x g.left_eq) hk = x :=
  isotropyFun_eq_iff hb hD x g k hk

/-- The image of `g` under the isomorphism of isotropy groups carries `g · x` back to `x`. -/
@[simp]
theorem act_isotropyMulEquiv_apply (g : Isotropy C (p x))
    (hk : (hb.isotropyMulEquiv hC hD x g).arrow.left = q (act g.arrow x g.left_eq)) :
    act (hb.isotropyMulEquiv hC hD x g).arrow (act g.arrow x g.left_eq) hk = x :=
  act_isotropyFun hb hD x g

/-- The image of `g` under the isomorphism of isotropy groups is the arrow of `D` carrying `g · x`
back to `x`, given by the division map of the principal action of `D`. -/
theorem arrow_isotropyMulEquiv_apply (g : Isotropy C (p x)) :
    (hb.isotropyMulEquiv hC hD x g).arrow =
      hD.div ((p_act g.arrow x g.left_eq).trans g.right_eq) :=
  (rfl)

/-- The inverse of the isomorphism of isotropy groups is the isomorphism of the bibundle read in
the opposite order. -/
@[simp]
theorem isotropyMulEquiv_symm :
    (hb.isotropyMulEquiv hC hD x).symm = hb.symm.isotropyMulEquiv hD hC x :=
  (rfl)

end Isotropy

end IsBibundle

/-! ### Isotropy groups of a principal action -/

/-- **The isotropy group of a principal action is a fibre.** If the action of `C` is principal
over `a`, acting on `x` identifies the isotropy arrows of `C` at `p x` with the points over both
`p x` and `a x`; the inverse is the division map. So for actions of `C` and `D`, each principal
over the anchor of the other, the isotropy groups at `p x` and `q x` are equinumerous even when
the actions do not commute. -/
def IsPrincipal.isotropyEquiv {B : Type*} {a : X → B} (hP : IsPrincipal p a) (x : X) :
    Isotropy C (p x) ≃ {y : X // p y = p x ∧ a y = a x} where
  toFun g := ⟨act g.arrow x g.left_eq, (p_act _ _ _).trans g.right_eq, hP.apply_act _ _ _⟩
  invFun y := ⟨hP.div y.property.2.symm, hP.div_left _, (hP.div_right _).trans y.property.1⟩
  left_inv g := Isotropy.ext (hP.div_act g.arrow x g.left_eq)
  right_inv _ := Subtype.ext (hP.act_div _)

@[simp]
theorem IsPrincipal.coe_isotropyEquiv_apply {B : Type*} {a : X → B} (hP : IsPrincipal p a)
    (x : X) (g : Isotropy C (p x)) : (hP.isotropyEquiv x g : X) = act g.arrow x g.left_eq :=
  (rfl)

/-- The inverse of `TauCeti.GroupoidAction.IsPrincipal.isotropyEquiv` sends a point `y` to the
arrow carrying `x` to `y`, given by the division map. -/
@[simp]
theorem IsPrincipal.arrow_isotropyEquiv_symm_apply {B : Type*} {a : X → B}
    (hP : IsPrincipal p a) (x : X) (y : {y : X // p y = p x ∧ a y = a x}) :
    ((hP.isotropyEquiv x).symm y).arrow = hP.div y.property.2.symm :=
  (rfl)

/-! ### The unit bibundle -/

/-- **The unit bibundle induces the identity of orbit spaces.** For the arrows of a groupoid,
acted on at their targets and at their sources, the map of orbit spaces sends the class of the
target of an arrow to the class of its source, which is the same class. -/
theorem isomorphismClassesMap_totalRight_totalLeft {C : Type*} [Category C] [IsGroupoid C] :
    isBibundle_totalRight_totalLeft.isomorphismClassesMap isPrincipal_totalLeft
      (fun c : C ↦ ⟨⟨c, c, 𝟙 c⟩, rfl⟩) = id := by
  funext c
  induction c using Quotient.inductionOn with
  | h c =>
    exact isBibundle_totalRight_totalLeft.isomorphismClassesMap_mk isPrincipal_totalLeft
      (fun c : C ↦ ⟨⟨c, c, 𝟙 c⟩, rfl⟩) ⟨c, c, 𝟙 c⟩

end GroupoidAction

end TauCeti
