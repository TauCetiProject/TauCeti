/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Balanced.Scalar
public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# The scalar of the twist on a dual object

In a ribbon category which is linear over a semiring `R`, with `R`-bilinear tensor product of
morphisms, the twist of the right dual `Xᘁ` is multiplication by the same scalar as the twist of
`X`, if the twist of `X` is multiplication by a scalar. So the scalars of the twist on the simple
objects are invariant under duality, which allows a sum or a product over the simple classes to be
reindexed by duality.

## Main results

* `TauCeti.RibbonCategory.twist_hom_app_rightDual_eq_smul`: if the twist of `X` is multiplication by
  `a`, then so is the twist of `Xᘁ`;
* `TauCeti.RibbonCategory.twistScalar_rightDual`: `θ_{Xᘁ} = θ_X`, if the endomorphisms of `X` and of
  `Xᘁ` are exactly the scalars, for commutative `R`.
-/

public section

open CategoryTheory MonoidalCategory

universe w v u

namespace TauCeti.RibbonCategory

open BalancedCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  [BraidedCategory C] [RigidCategory C] [BalancedCategory C] [RibbonCategory C] {X : C}

/-- If the twist of `X` is multiplication by the scalar `a`, then so is the twist of `Xᘁ`. -/
theorem twist_hom_app_rightDual_eq_smul {R : Type w} [Semiring R] [Linear R C] [MonoidalLinear R C]
    {a : R} (h : twist.hom.app X = a • 𝟙 X) :
    twist.hom.app Xᘁ = a • 𝟙 Xᘁ := by
  rw [twist_rightDual, h]
  exact (rightAdjointMate_smul a (𝟙 X)).trans (by rw [rightAdjointMate_id])

/-- The scalar of the twist of `Xᘁ` is the scalar of the twist of `X`. -/
theorem twistScalar_rightDual {R : Type w} [CommSemiring R] [Linear R C] [MonoidalLinear R C]
    (hX : Function.Bijective (algebraMap R (End X)))
    (hX' : Function.Bijective (algebraMap R (End Xᘁ))) : twistScalar hX' = twistScalar hX :=
  (twistScalar_eq_iff hX').2
    (twist_hom_app_rightDual_eq_smul (twist_hom_app_eq_twistScalar_smul hX))

end TauCeti.RibbonCategory
