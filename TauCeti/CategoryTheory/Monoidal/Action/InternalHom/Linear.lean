/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.LinearFunctor
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorIso
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction

/-!
# Left-linearity of represented internal Homs

The fixed-source action functor is oplax left-linear, with the action associator as lineator.
The existing right-adjoint construction then equips a represented internal-Hom functor with
its canonical lax left-linear structure. Under right rigidity the right adjoint of the
left-linear action functor is left-linear (`Adjunction.rightAdjointLeftLinear`), and this gives
the left-linear structure of the internal Hom.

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

/-- Under right rigidity, the represented internal-Hom functor is left-linear: it is the right
adjoint `Adjunction.rightAdjointLeftLinear` of the left-linear action functor. -/
@[instance_reducible] noncomputable def internalHomLeftLinear [RightRigidCategory C] :
    R.LeftLinear C :=
  letI := actionRightOplaxLeftLinear (C := C) m
  haveI (X Y : C) : IsIso (Functor.OplaxLeftLinear.δₗ (actionRight C m) X Y) := by
    rw [actionRightOplaxLeftLinear_δₗ]
    exact Iso.isIso_hom _
  letI := Functor.LeftLinear.ofOplaxLeftLinear (C := C) (actionRight C m)
  adj.rightAdjointLeftLinear C

/-- The strong internal-Hom lineator is the canonical tensor strength. -/
theorem internalHomLeftLinear_μₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.LaxLeftLinear.μₗ R X n = internalHomTensorStrength adj X n := by
  unfold internalHomLeftLinear
  rw [Adjunction.rightAdjointLeftLinear_μₗ]
  rw [Functor.LeftLinear.ofOplaxLeftLinear_δₗ, actionRightOplaxLeftLinear_δₗ]
  let e : ((X ⊗ R.obj n) ⊙ₗ m ⟶ X ⊙ₗ n) ≃
      (X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)) := adj.homEquiv _ _
  -- Unfold the Hom equivalence of the represented action adjunction.
  change e ((αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n) =
    internalHomTensorStrength adj X n
  apply e.symm.injective
  rw [e.symm_apply_apply]
  -- Write the inverse Hom equivalence as action followed by the counit.
  change (αₗ X (R.obj n) m).hom ≫ X ⊴ₗ adj.counit.app n =
    internalHomTensorStrength adj X n ⊵ₗ m ≫ adj.counit.app (X ⊙ₗ n)
  simpa only [internalHomEval_eq_counit_app] using
    (internalHomTensorStrength_eval adj X n).symm

/-- The oplax internal-Hom lineator is the inverse of the canonical tensor strength. -/
theorem internalHomLeftLinear_δₗ [RightRigidCategory C] (X : C) (n : M) :
    letI := internalHomLeftLinear adj
    Functor.OplaxLeftLinear.δₗ R X n = inv (internalHomTensorStrength adj X n) := by
  let := internalHomLeftLinear adj
  apply IsIso.eq_inv_of_hom_inv_id
  rw [← internalHomLeftLinear_μₗ]
  exact Functor.LeftLinear.μₗ_comp_δₗ R X n

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
