/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs

/-!
# Diagonal action on characters

Let a group `G` act on an additive monoid `P` and on a commutative group `M`. The group `G` then
acts on the monoid homomorphisms `Multiplicative P →* M` by the diagonal rule

```text
(g • χ)(x) = g • χ (g⁻¹ • x).
```

This file defines this action. It proves the evaluation formula, the identity and multiplication
laws of the action, and the preservation of products and inverses of characters.

## Main definitions

* `TauCeti.characterAction`: the diagonal action of `G` on characters.

## Main results

* `TauCeti.characterAction_apply`: the evaluation formula for the diagonal action.
* `TauCeti.characterAction_one`: the identity of `G` acts trivially on characters.
* `TauCeti.characterAction_characterAction`: the action of `g * h` is the composite of the
  actions of `g` and `h`.
* `TauCeti.characterAction_mul`: the action preserves products of characters.
* `TauCeti.characterAction_inv`: the action preserves inverses of characters.

## References

* Y. Harpaz and O. Wittenberg, §3, pp. 9–10, for the conjugacy-power setting.
-/

public section

namespace TauCeti

variable {G P M : Type*}

section Action

variable [Group G] [AddMonoid P] [DistribMulAction G P] [Monoid M] [MulDistribMulAction G M]

/-- The diagonal action of `G` on characters `Multiplicative P →* M`, given by
`(g • χ)(x) = g • χ (g⁻¹ • x)`. The group `G` acts on `P` and on `M`. -/
def characterAction (g : G) (χ : Multiplicative P →* M) : Multiplicative P →* M where
  toFun x := g • χ (Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd x))
  map_one' := by simp [MulDistribMulAction.smul_one]
  map_mul' x y := by
    show g • χ (Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd (x * y))) =
      g • χ (Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd x)) *
        g • χ (Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd y))
    rw [toAdd_mul, smul_add, ofAdd_add, map_mul, smul_mul']

/-- The value of `g • χ` at `x` is `g • χ (g⁻¹ • x)`. -/
@[simp]
theorem characterAction_apply (g : G) (χ : Multiplicative P →* M) (x : Multiplicative P) :
    characterAction g χ x = g • χ (Multiplicative.ofAdd (g⁻¹ • Multiplicative.toAdd x)) :=
  (rfl)

/-- The identity of `G` acts trivially on characters. -/
@[simp]
theorem characterAction_one (χ : Multiplicative P →* M) :
    characterAction (1 : G) χ = χ := by
  ext x
  simp

/-- The action of `g * h` is the composite of the actions of `h` and `g`. -/
theorem characterAction_characterAction (g h : G) (χ : Multiplicative P →* M) :
    characterAction g (characterAction h χ) = characterAction (g * h) χ := by
  ext x
  simp [mul_smul]

end Action

section CommAction

variable [Group G] [AddMonoid P] [DistribMulAction G P] [CommGroup M] [MulDistribMulAction G M]

/-- The diagonal action preserves products of characters. -/
theorem characterAction_mul (g : G) (χ ψ : Multiplicative P →* M) :
    characterAction g (χ * ψ) = characterAction g χ * characterAction g ψ := by
  ext x
  simp [smul_mul']

/-- The diagonal action preserves inverses of characters. -/
theorem characterAction_inv (g : G) (χ : Multiplicative P →* M) :
    characterAction g χ⁻¹ = (characterAction g χ)⁻¹ := by
  ext x
  rw [MonoidHom.inv_apply, characterAction_apply, characterAction_apply, MonoidHom.inv_apply]
  exact smul_inv' g _

end CommAction

end TauCeti
