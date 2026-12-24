/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.MulMap

/-!
# Central twists of crossed cocycles

Let `Γ` act on a group `H` through `α`. It then acts on the centre of `H`. A crossed cocycle `a`
with values in the centre can be multiplied into a crossed cocycle `c` with values in `H`, giving
the central twist `γ ↦ a γ * c γ`. This is the operation `TauCeti.CrossedCocycle.mulMap` for the
inclusion of the centre.

## Main definitions

* `MonoidHom.centerAction`: the action on the centre.
* `TauCeti.CrossedCocycle.centralTwist`: the product of a crossed cocycle with a central one.

## Main results

* `TauCeti.CrossedCocycle.centralTwist_centralTwist`: twists compose.
* `TauCeti.CrossedCocycle.comap_centralTwist`: twists commute with restriction.
* `TauCeti.CrossedCocycle.smul_centralTwist`: twists commute with conjugation.
-/

public section

open Subgroup
open scoped IsMulCommutative

namespace MonoidHom

variable {Γ H : Type*} [Monoid Γ] [Group H]

/-- The action on the centre induced by an action on a group. -/
def centerAction (α : Γ →* MulAut H) : Γ →* MulAut (Subgroup.center H) :=
  (MulAut.characteristic (Subgroup.center H)).comp α

/-- The action on the centre is the restriction of the action on the group. -/
@[simp]
theorem coe_centerAction_apply (α : Γ →* MulAut H) (γ : Γ) (z : Subgroup.center H) :
    (α.centerAction γ z : H) = α γ z := by
  rw [centerAction, comp_apply, MulAut.characteristic_apply_apply_coe]

/-- The action on the centre is compatible with restriction along a homomorphism. -/
theorem centerAction_comp {Δ : Type*} [Monoid Δ] (α : Γ →* MulAut H) (f : Δ →* Γ) :
    (α.comp f).centerAction = α.centerAction.comp f := by
  rw [centerAction, centerAction, comp_assoc]

end MonoidHom

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

/-- The **central twist** `γ ↦ a γ * c γ` of a crossed cocycle `c` by a crossed cocycle `a` with
values in the centre. -/
def centralTwist (c : CrossedCocycle α) (a : CrossedCocycle α.centerAction) :
    CrossedCocycle α :=
  c.mulMap (Subgroup.center H).subtype (fun γ z ↦ by
    rw [twistAction_apply, eq_mul_inv_iff_mul_eq, subtype_apply, subtype_apply,
      ← MonoidHom.coe_centerAction_apply]
    exact (α.centerAction γ z).property.comm (c γ)) a

variable (c : CrossedCocycle α) (a b : CrossedCocycle α.centerAction)

@[simp]
theorem centralTwist_apply (γ : Γ) : c.centralTwist a γ = a γ * c γ :=
  mulMap_apply c _ _ a γ

@[simp]
theorem centralTwist_one : c.centralTwist 1 = c :=
  mulMap_one c _ _

/-- Twisting by `a` and then by `b` is twisting by `b * a`. -/
@[simp]
theorem centralTwist_centralTwist :
    (c.centralTwist a).centralTwist b = c.centralTwist (b * a) :=
  ext fun γ ↦ by simp [mul_assoc]

/-- Restriction along a homomorphism `f` commutes with central twists. The restriction of `a` is a
crossed cocycle for `α.centerAction.comp f`, which is `(α.comp f).centerAction` by
`MonoidHom.centerAction_comp`. -/
@[simp]
theorem comap_centralTwist {Δ : Type*} [Monoid Δ] (f : Δ →* Γ) :
    (c.centralTwist a).comap f = (c.comap f).centralTwist
      ((a.comap f).map (MonoidHom.id _) fun δ z ↦ by
        rw [MonoidHom.centerAction_comp, MonoidHom.id_apply, MonoidHom.id_apply]) :=
  ext fun δ ↦ by simp

/-- Central twists commute with conjugation. -/
theorem smul_centralTwist (h : H) : h • c.centralTwist a = (h • c).centralTwist a :=
  ext fun γ ↦ by simp [← mul_assoc, ((a γ).property.comm h).eq]

end TauCeti.CrossedCocycle
