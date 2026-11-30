/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Matrix
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.SplitK0.Basic

/-!
# Matrix Morita invariance on split `K₀` of finitely generated projective modules

For a ring `R : Type u` and a nonempty finite index type `ι : Type v` with decidable equality,
`TauCeti.finiteProjectiveModulesMatrixSplitK0Equiv R ι` is the canonical universe-polymorphic
isomorphism `K₀(proj R) ≃+ K₀(proj (Matrix ι ι R))` induced by `P ↦ (ι → P)`, sending `[R]` to
the column module `R^ι` and `|ι| • [R]` to `[Matrix ι ι R]` (using
`TauCeti.FiniteProjectiveModules.of_finiteProjectiveModulesRegular_matrix`), and agreeing with
`ModuleCat.matrixEquivalence R i` for every `i : ι` when `ι` lives in the universe of `R`.

## References

* C. A. Weibel, *The K-book*, Chapter II, §2.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

variable (R : Type u) [Ring R]

namespace FiniteProjectiveModules

variable (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- **The regular module of a matrix ring is a sum of columns.** In the split `K₀` of
`Matrix ι ι R`, the class of the regular module is `card ι` times the class of the column
module. -/
theorem of_finiteProjectiveModulesRegular_matrix :
    SplitK0.of.{max u v} (finiteProjectiveModulesRegular (Matrix ι ι R)) =
      Fintype.card ι • SplitK0.of.{max u v} (matrixColumn R ι) := by
  rw [SplitK0.of_eq_sum_of_linearEquiv_pi
      (fun _ : Fin (Fintype.card ι) ↦ matrixColumn R ι)
      ((Matrix.linearEquivPi ι R).trans
        (LinearEquiv.funCongrLeft (Matrix ι ι R) (ι → R) (Fintype.equivFin ι)).symm),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]

end FiniteProjectiveModules

section Index
variable (ι : Type v) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Matrix Morita invariance of `SplitK0`:** for a nonempty finite index type `ι`, `P ↦ (ι → P)`
induces a canonical isomorphism `K₀(proj R) ≃+ K₀(proj (Matrix ι ι R))`. -/
noncomputable def finiteProjectiveModulesMatrixSplitK0Equiv :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ≃+
      SplitK0.{max u v} (finiteProjectiveModules (Matrix ι ι R)).FullSubcategory :=
  SplitK0.mapEquiv.{u, max u v} (finiteProjectiveModulesToMatrixFunctor R ι).asEquivalence

/-- Evaluating `finiteProjectiveModulesMatrixSplitK0Equiv` agrees with `SplitK0.map` applied to
`finiteProjectiveModulesToMatrixFunctor`. -/
theorem finiteProjectiveModulesMatrixSplitK0Equiv_apply (x) :
    finiteProjectiveModulesMatrixSplitK0Equiv R ι x =
      SplitK0.map.{u, max u v} (finiteProjectiveModulesToMatrixFunctor R ι) x :=
  DFunLike.congr_fun (SplitK0.mapEquiv_toAddMonoidHom.{u, max u v} _) x

/-- `finiteProjectiveModulesMatrixSplitK0Equiv` sends the class `[P]` to the class of the column
module `ι → P` with its matrix action (as the image of `P` under
`finiteProjectiveModulesToMatrixFunctor`). -/
@[simp] theorem finiteProjectiveModulesMatrixSplitK0Equiv_of (P) :
    finiteProjectiveModulesMatrixSplitK0Equiv R ι (SplitK0.of.{u} P) =
      SplitK0.of.{max u v} ((finiteProjectiveModulesToMatrixFunctor R ι).obj P) :=
  SplitK0.mapEquiv_of.{u, max u v} _ P

open scoped Matrix.Module in
/-- The matrix Morita isomorphism sends the class of `M` to the class of any finitely generated
projective `Matrix ι ι R`-module linearly isomorphic to the column module `M^ι`. -/
theorem finiteProjectiveModulesMatrixSplitK0Equiv_of_linearEquiv
    (M : (finiteProjectiveModules R).FullSubcategory)
    (N : (finiteProjectiveModules (Matrix ι ι R)).FullSubcategory)
    (e : (ι → M.obj) ≃ₗ[Matrix ι ι R] N.obj) :
    finiteProjectiveModulesMatrixSplitK0Equiv R ι (SplitK0.of.{u} M) =
      SplitK0.of.{max u v} N := by
  rw [finiteProjectiveModulesMatrixSplitK0Equiv_of]
  exact SplitK0.of_congr <| ObjectProperty.isoMk _ <|
    eqToIso (finiteProjectiveModulesToMatrixFunctor_obj_obj R ι M) ≪≫ e.toModuleIso

-- Not `@[simp]`: `simp` simplifies the LHS via
-- `TauCeti.finiteProjectiveModulesMatrixSplitK0Equiv_of`.
open scoped Matrix.Module in
/-- The matrix Morita isomorphism sends `[R]` to the class of the column module `R^ι`. -/
theorem finiteProjectiveModulesMatrixSplitK0Equiv_of_finiteProjectiveModulesRegular :
    finiteProjectiveModulesMatrixSplitK0Equiv R ι
        (SplitK0.of.{u} (finiteProjectiveModulesRegular R)) =
      SplitK0.of.{max u v} (FiniteProjectiveModules.matrixColumn R ι) :=
  finiteProjectiveModulesMatrixSplitK0Equiv_of_linearEquiv R ι _ _ (.refl _ _)

/-- The inverse matrix Morita isomorphism sends the class of the column module to `[R]`. -/
@[simp]
theorem finiteProjectiveModulesMatrixSplitK0Equiv_symm_of_matrixColumn :
    (finiteProjectiveModulesMatrixSplitK0Equiv R ι).symm
        (SplitK0.of.{max u v} (FiniteProjectiveModules.matrixColumn R ι)) =
      SplitK0.of.{u} (finiteProjectiveModulesRegular R) := by
  rw [AddEquiv.symm_apply_eq,
    finiteProjectiveModulesMatrixSplitK0Equiv_of_finiteProjectiveModulesRegular]

/-- Under `finiteProjectiveModulesMatrixSplitK0Equiv`, `|ι| • [R]` maps to `[Matrix ι ι R]`. -/
@[simp] theorem
    finiteProjectiveModulesMatrixSplitK0Equiv_card_nsmul_finiteProjectiveModulesRegular :
    finiteProjectiveModulesMatrixSplitK0Equiv R ι
        (Fintype.card ι • SplitK0.of.{u} (finiteProjectiveModulesRegular R)) =
      SplitK0.of.{max u v} (finiteProjectiveModulesRegular (Matrix ι ι R)) := by
  rw [map_nsmul, finiteProjectiveModulesMatrixSplitK0Equiv_of_finiteProjectiveModulesRegular,
    ← FiniteProjectiveModules.of_finiteProjectiveModulesRegular_matrix]

/-- Under the inverse of `finiteProjectiveModulesMatrixSplitK0Equiv`, `[Matrix ι ι R]` maps to
`|ι| • [R]`. -/
@[simp] theorem
    finiteProjectiveModulesMatrixSplitK0Equiv_symm_of_finiteProjectiveModulesRegular :
    (finiteProjectiveModulesMatrixSplitK0Equiv R ι).symm
        (SplitK0.of.{max u v} (finiteProjectiveModulesRegular (Matrix ι ι R))) =
      Fintype.card ι • SplitK0.of.{u} (finiteProjectiveModulesRegular R) :=
  (AddEquiv.symm_apply_eq _).mpr
    (finiteProjectiveModulesMatrixSplitK0Equiv_card_nsmul_finiteProjectiveModulesRegular R ι).symm
end Index

namespace SplitK0

/-- For any `i : ι`, `finiteProjectiveModulesToMatrixFunctor` induces the same map on `SplitK0` as
`ModuleCat.matrixEquivalence R i`. -/
theorem map_finiteProjectiveModulesToMatrixFunctor_eq_toAddMonoidHom_matrixEquivalence_splitK0Equiv
    (ι : Type u) [Fintype ι] [DecidableEq ι] (i : ι) :
    SplitK0.map.{u, u} (finiteProjectiveModulesToMatrixFunctor R ι) =
      ((ModuleCat.matrixEquivalence R (ι := ι) i).finiteProjectiveModulesSplitK0Equiv :
        SplitK0.{u} (finiteProjectiveModules R).FullSubcategory →+
          SplitK0.{u} (finiteProjectiveModules (Matrix ι ι R)).FullSubcategory) :=
  (SplitK0.map_congr.{u, u} fun P ↦ ⟨ObjectProperty.isoMk _ (eqToIso
    ((finiteProjectiveModulesToMatrixFunctor_obj_obj R ι P).trans
      ((ModuleCat.matrixEquivalence R (ι := ι) i).finiteProjectiveModulesEquivalence_functor_obj_obj
        P).symm))⟩).trans (Equivalence.finiteProjectiveModulesSplitK0Equiv_toAddMonoidHom _).symm

end SplitK0

/-- For every `i : ι`, `finiteProjectiveModulesMatrixSplitK0Equiv` agrees with the Morita
equivalence induced by `ModuleCat.matrixEquivalence R i`. -/
theorem finiteProjectiveModulesMatrixSplitK0Equiv_eq (ι : Type u) [Fintype ι] [DecidableEq ι]
    (i : ι) :
    haveI : Nonempty ι := ⟨i⟩
    finiteProjectiveModulesMatrixSplitK0Equiv R ι =
      (ModuleCat.matrixEquivalence R (ι := ι) i).finiteProjectiveModulesSplitK0Equiv :=
  open SplitK0 in
  AddEquiv.toAddMonoidHom_injective <| (mapEquiv_toAddMonoidHom.{u, u} _).trans
    (map_finiteProjectiveModulesToMatrixFunctor_eq_toAddMonoidHom_matrixEquivalence_splitK0Equiv
      R ι i)

end TauCeti
