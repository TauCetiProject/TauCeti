/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction

/-!
# Left-linearity of represented internal Homs

The fixed-source action functor is oplax left-linear, with the action associator as lineator.
The existing right-adjoint construction then equips a represented internal-Hom functor with
its canonical lax left-linear structure. Under right rigidity its lineators are invertible
(`Functor.LaxLeftLinear.isIso_μₗ`), and the existing `LeftLinear.ofLaxLeftLinear` construction
supplies left-linearity.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Lemma 7.9.4 and Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

variable {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- Under right rigidity, the represented internal-Hom functor is left-linear. The lineators of
`internalHomLaxLeftLinear adj` are invertible by `Functor.LaxLeftLinear.isIso_μₗ`. -/
@[instance_reducible] noncomputable def internalHomLeftLinear [RightRigidCategory C] :
    R.LeftLinear C :=
  letI := internalHomLaxLeftLinear adj
  Functor.LeftLinear.ofLaxLeftLinear R

/-- The strong internal-Hom lineator is the canonical tensor strength. -/
theorem internalHomLeftLinear_μₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  let := internalHomLaxLeftLinear adj
  exact (Functor.LeftLinear.ofLaxLeftLinear_μₗ R X n).trans (internalHomLaxLeftLinear_μₗ adj X n)

/-- The oplax internal-Hom lineator is the inverse of the canonical tensor strength. -/
theorem internalHomLeftLinear_δₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.OplaxLeftLinear.δₗ R X n = inv (internalHomTensorStrength adj X n) := by
  let := internalHomLeftLinear adj
  exact (Functor.LeftLinear.inv_μₗ R X n).symm.trans
    (IsIso.inv_eq_inv.mpr (internalHomLeftLinear_μₗ adj X n))

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
