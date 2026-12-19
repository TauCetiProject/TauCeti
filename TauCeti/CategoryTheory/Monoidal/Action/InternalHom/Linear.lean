/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorIso

/-!
# Left-linearity of represented internal Homs

The fixed-source action functor is oplax left-linear, with the action associator as lineator.
The existing right-adjoint construction then equips a represented internal-Hom functor with
its canonical lax left-linear structure. Under right rigidity its lineators are invertible,
and the existing `LeftLinear.ofLaxLeftLinear` construction supplies left-linearity.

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

/-- Under right rigidity, the represented internal-Hom functor is left-linear. -/
@[instance_reducible] noncomputable def internalHomLeftLinear [RightRigidCategory C] :
    R.LeftLinear C := by
  letI := internalHomLaxLeftLinear adj
  haveI (X : C) (n : M) : IsIso (Functor.LaxLeftLinear.μₗ R X n) := by
    rw [internalHomLaxLeftLinear_μₗ]
    infer_instance
  exact Functor.LeftLinear.ofLaxLeftLinear R

/-- The oplax internal-Hom lineator is the inverse of the canonical tensor strength. -/
theorem internalHomLeftLinear_δₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.OplaxLeftLinear.δₗ R X n = inv (internalHomTensorStrength adj X n) := by
  unfold internalHomLeftLinear
  rw [Functor.LeftLinear.ofLaxLeftLinear_δₗ]
  let _ := internalHomLaxLeftLinear adj
  have : IsIso (Functor.LaxLeftLinear.μₗ R X n) := by
    rw [internalHomLaxLeftLinear_μₗ]
    infer_instance
  apply IsIso.inv_eq_of_hom_inv_id
  rw [internalHomLaxLeftLinear_μₗ, IsIso.hom_inv_id]

/-- The strong internal-Hom lineator is the canonical tensor strength. -/
theorem internalHomLeftLinear_μₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  let _ := internalHomLeftLinear adj
  apply (cancel_mono (inv (internalHomTensorStrength adj X n))).mp
  rw [← internalHomLeftLinear_δₗ, Functor.LeftLinear.μₗ_comp_δₗ,
    internalHomLeftLinear_δₗ, IsIso.hom_inv_id]

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
