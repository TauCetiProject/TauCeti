/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action
public import Mathlib.GroupTheory.GroupAction.Hom
public import TauCeti.CategoryTheory.Groupoid.Action

/-!
# Actions of action categories along equivariant maps

Let a monoid `G` act on types `Z` and `Y`, and let `μ : Z →[G] Y` be an equivariant map. The
action category `G ⋉ Y` (Mathlib's `CategoryTheory.ActionCategory G Y`) has the points of `Y` as
objects and an arrow `(g, y) : y ⟶ g • y` for every label `g` and source `y`. It acts on `Z` along
`μ`, read as a map to the objects (`MulActionHom.toActionCategory μ`): the arrow `(g, μ z)` sends
`z` to `g • z`, which lies over the target `g • μ z = μ (g • z)`
(`TauCeti.GroupoidAction.instActionCategory`, `TauCeti.GroupoidAction.act_actionCategory`).

The action only reads the label of an arrow, and the fibres of the anchor are the fibres of `μ`
(`MulActionHom.toActionCategory_eq_toActionCategory_iff`). So, for a group `G`, the isotropy group
of `G ⋉ Y` at `y`, whose arrows are labelled by the stabilizer of `y`, acts on the fibre of `μ` over
`y` through these labels (`TauCeti.GroupoidAction.coe_smul_actionCategory`). This is how a
Hamiltonian action with an equivariant moment map `μ : M → 𝔤*` becomes an action of the cotangent
groupoid `T*G ⇉ 𝔤*`, the action groupoid of the coadjoint action, whose isotropy at a level `ν`
acts on `μ⁻¹(ν)` through the coadjoint stabilizer `G_ν`.

## Main definitions

* `MulActionHom.toActionCategory μ`: the anchor `z ↦ μ z`, as an object of `G ⋉ Y`.
* `TauCeti.GroupoidAction.instActionCategory`: the action of `G ⋉ Y` on `Z` along `μ`.

## References

* K. Mikami and A. Weinstein, *Moments and reduction for symplectic groupoids*, Publ. Res. Inst.
  Math. Sci. 24 (1988), 121–140.
* M. Crainic, R. L. Fernandes and I. Mărcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society, 2021, Example 14.40.
-/

public section

open CategoryTheory

variable {G Z Y : Type*} [Monoid G] [MulAction G Z] [MulAction G Y]

namespace MulActionHom

/-- The anchor of the action of the action category `G ⋉ Y` along an equivariant map
`μ : Z →[G] Y`: the point `μ z`, as an object of `G ⋉ Y`. -/
def toActionCategory (μ : Z →[G] Y) (z : Z) : ActionCategory G Y :=
  ActionCategory.objEquiv G Y (μ z)

/-- The point underlying the anchor at `z` is `μ z`. -/
@[simp]
theorem back_toActionCategory (μ : Z →[G] Y) (z : Z) :
    (μ.toActionCategory z).back = μ z :=
  ActionCategory.coe_back (μ z)

/-- Two points lie over the same object of `G ⋉ Y` exactly when they have the same image under
`μ`: the fibres of the anchor are the fibres of `μ`. -/
theorem toActionCategory_eq_toActionCategory_iff (μ : Z →[G] Y) {z z' : Z} :
    μ.toActionCategory z = μ.toActionCategory z' ↔ μ z = μ z' :=
  (ActionCategory.objEquiv G Y).apply_eq_iff_eq

end MulActionHom

namespace TauCeti.GroupoidAction

/-- **The action category acts along an equivariant map.** For an equivariant map
`μ : Z →[G] Y`, the action category `G ⋉ Y` acts on `Z` along `μ`: an arrow with label `g` and
source `μ z` sends `z` to `g • z`. -/
instance instActionCategory (μ : Z →[G] Y) : GroupoidAction (ActionCategory G Y)
    μ.toActionCategory where
  act a z _ := a.hom.hom • z
  p_act a z h := by
    have hl : a.left.back = μ z :=
      (congrArg ActionCategory.back h).trans (μ.back_toActionCategory z)
    -- The target of an arrow is the translate of its source by its label.
    have hr : a.right.back = a.hom.hom • a.left.back := a.hom.map_val.symm
    rw [hl, ← map_smul] at hr
    rw [MulActionHom.toActionCategory, ← hr]
    exact ActionCategory.back_coe a.right
  act_unit z := one_smul G z
  act_comp a b z _ hab := by
    obtain ⟨x, y, f⟩ := a
    obtain ⟨y', w, g⟩ := b
    obtain rfl : y' = y := hab.symm
    rw [Quiver.Total.comp_def]
    simp [mul_smul]

/-- An arrow of `G ⋉ Y` acts through its label. -/
@[simp]
theorem act_actionCategory (μ : Z →[G] Y) (a : Quiver.Total (ActionCategory G Y)) (z : Z) (h) :
    act (p := μ.toActionCategory) a z h = a.hom.hom • z :=
  (rfl)

end TauCeti.GroupoidAction

namespace TauCeti.GroupoidAction

variable {G Z Y : Type*} [Group G] [MulAction G Z] [MulAction G Y]

/-- The isotropy group of the action groupoid `G ⋉ Y` at an object acts on the fibre of `μ` over it
through the labels of its arrows, which lie in the stabilizer of the object. -/
theorem coe_smul_actionCategory (μ : Z →[G] Y) {y : ActionCategory G Y}
    (g : Isotropy (ActionCategory G Y) y)
    (z : {z : Z // μ.toActionCategory z = y}) :
    ((g • z : {z : Z // μ.toActionCategory z = y}) : Z) = g.arrow.hom.hom • (z : Z) :=
  (rfl)

end TauCeti.GroupoidAction
