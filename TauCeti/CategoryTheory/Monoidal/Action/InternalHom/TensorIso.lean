/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.TensorStrength
public import TauCeti.CategoryTheory.Monoidal.Action.RigidAdjunction

/-!
# Tensor isomorphisms for represented internal Homs

The canonical comparison `internalHomTensorStrength adj X n : X ⊗ R.obj n ⟶ R.obj (X ⊙ₗ n)` is the
lineator of the lax left-linear functor `R`. It is invertible if `X` has a right dual
(`Functor.LaxLeftLinear.isIso_μₗ_of_exactPairing`), and it is natural in `n`. So it gives a natural
isomorphism `R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R`. This is the tensor isomorphism of EGNO
Lemma 7.9.4, equation (7.25), for any supplied representing adjunction and exact pairing.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- The canonical comparison is invertible whenever its acting object has a paired dual. -/
theorem internalHomTensorStrength_isIso_of_exactPairing (X Y : C) [ExactPairing X Y] (n : M) :
    IsIso (internalHomTensorStrength adj X n) := by
  let := internalHomLaxLeftLinear adj
  rw [← internalHomLaxLeftLinear_μₗ]
  exact Functor.LaxLeftLinear.isIso_μₗ_of_exactPairing R X Y n

/-- A right dual makes the canonical internal-Hom tensor comparison invertible. -/
instance internalHomTensorStrength_isIso (X : C) [HasRightDual X] (n : M) :
    IsIso (internalHomTensorStrength adj X n) :=
  internalHomTensorStrength_isIso_of_exactPairing adj X Xᘁ n

/-- For an exact pairing of `X` and `Y`, the canonical comparison `internalHomTensorStrength adj X`
as a natural isomorphism. -/
noncomputable def internalHomTensorIsoOfExactPairing (X Y : C) [ExactPairing X Y] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  haveI (n : M) : IsIso (internalHomTensorStrength adj X n) :=
    internalHomTensorStrength_isIso_of_exactPairing adj X Y n
  NatIso.ofComponents (fun n ↦ (asIso (internalHomTensorStrength adj X n) :))
    (fun f ↦ (internalHomTensorStrength_naturality adj X f).symm)

/-- A right dual supplies the natural tensor isomorphism for a represented internal Hom. -/
noncomputable def internalHomTensorIso (X : C) [HasRightDual X] :
    R ⋙ tensorLeft X ≅ actionLeft M X ⋙ R :=
  internalHomTensorIsoOfExactPairing adj X Xᘁ

/-- The component of the natural tensor isomorphism is the canonical comparison. -/
@[simp] theorem internalHomTensorIsoOfExactPairing_hom_app (X Y : C) [ExactPairing X Y] (n : M) :
    (internalHomTensorIsoOfExactPairing adj X Y).hom.app n =
      internalHomTensorStrength adj X n :=
  (rfl)

/-- The right-dual tensor isomorphism has the canonical tensor comparison as its component. -/
@[simp] theorem internalHomTensorIso_hom_app (X : C) [HasRightDual X] (n : M) :
    (internalHomTensorIso adj X).hom.app n = internalHomTensorStrength adj X n :=
  (rfl)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
