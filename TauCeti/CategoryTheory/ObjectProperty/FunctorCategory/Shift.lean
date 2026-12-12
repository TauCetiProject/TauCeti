/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Properties of diagrams preserved by shifts

Let `D` be a category with a shift by `ℤ` and `P` a property of diagrams `J ⥤ D`, closed under
isomorphisms. If `P` holds for `F ⋙ shiftFunctor D 1` exactly when it holds for `F`, then it is
preserved by the shifts by every integer (`CategoryTheory.ObjectProperty.prop_comp_shiftFunctor`).
The category of diagrams has no shift structure of its own, so this is stated for the
postcompositions `F ⋙ shiftFunctor D n`. For instance, K-presheaves of cochain complexes which are
homotopy K-sheaves, or which only satisfy the Mayer–Vietoris axiom, are preserved by all shifts,
being the kernels and cokernels of maps to and from the acyclic mapping cones of identities.
-/

public section

open CategoryTheory

namespace CategoryTheory.ObjectProperty

variable {J D : Type*} [Category* J] [Category* D] [HasShift D ℤ]
  (P : ObjectProperty (J ⥤ D)) [P.IsClosedUnderIsomorphisms]

/-- Let `P` be a property of diagrams in a category with a shift by `ℤ`, closed under
isomorphisms, which holds for `F ⋙ shiftFunctor D 1` exactly when it holds for `F`. Then it is
preserved by the shifts by every integer. -/
theorem prop_comp_shiftFunctor (h₁ : ∀ F, P F → P (F ⋙ shiftFunctor D (1 : ℤ)))
    (h₂ : ∀ F, P (F ⋙ shiftFunctor D (1 : ℤ)) → P F) {F : J ⥤ D} (hF : P F) (n : ℤ) :
    P (F ⋙ shiftFunctor D n) := by
  induction n using Int.induction_on with
  | zero =>
    exact P.prop_of_iso (Functor.isoWhiskerLeft F (shiftFunctorZero D ℤ) ≪≫ F.rightUnitor).symm hF
  | succ n ih =>
    exact P.prop_of_iso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft F (shiftFunctorAdd' D (n : ℤ) 1 (n + 1) rfl).symm) (h₁ _ ih)
  | pred n ih =>
    exact h₂ _ (P.prop_of_iso (Functor.isoWhiskerLeft F
      (shiftFunctorAdd' D (-(n : ℤ) - 1) 1 (-(n : ℤ)) (by omega)) ≪≫
        (Functor.associator _ _ _).symm) ih)

end CategoryTheory.ObjectProperty
