/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda

/-!
# The canonical cover of a sheaf of modules by free sheaves on representables

Let `R` be a sheaf of rings on a small site and `M` a sheaf of `R`-modules. Every section
`s ∈ M(U)` is a morphism from the free sheaf of modules on the presheaf represented by `U` to `M`.
The coproduct of these free sheaves over all pairs `(U, s)` maps onto `M`. Unlike the cover provided
by a separating family, its index type is small, so exactness of small coproducts applies to it.

## Main declarations

* `SheafOfModules.freeYonedaCover`: the coproduct of free sheaves on representables indexed by the
  sections of `M`.
* `SheafOfModules.freeYonedaCoverπ`: the canonical epimorphism onto `M`.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace SheafOfModules

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The coproduct, over all sections `s ∈ M(U)`, of the free sheaves of modules on the presheaves
represented by `U`. -/
abbrev freeYonedaCover (M : SheafOfModules.{u} R) : SheafOfModules.{u} R :=
  ∐ fun s : Σ U : C, M.val.obj (op U) ↦ (freeYonedaFunctor R).obj s.1

/-- The canonical morphism from the free cover to `M`, given on the summand of a section `s` of `M`
by the morphism classified by `s`. -/
def freeYonedaCoverπ (M : SheafOfModules.{u} R) : M.freeYonedaCover ⟶ M :=
  Sigma.desc fun s ↦ (freeYonedaEquiv R s.1 M).symm s.2

@[reassoc (attr := simp)]
lemma ι_freeYonedaCoverπ (M : SheafOfModules.{u} R) (s : Σ U : C, M.val.obj (op U)) :
    Sigma.ι (fun s : Σ U : C, M.val.obj (op U) ↦ (freeYonedaFunctor R).obj s.1) s ≫
      M.freeYonedaCoverπ = (freeYonedaEquiv R s.1 M).symm s.2 :=
  Sigma.ι_comp_desc _ _

instance epi_freeYonedaCoverπ (M : SheafOfModules.{u} R) : Epi M.freeYonedaCoverπ where
  left_cancellation u v h := by
    refine isSeparating_freeYonedaFunctor R _ _ ?_
    rintro _ ⟨U⟩ m
    simpa using Sigma.ι (fun s : Σ U : C, M.val.obj (op U) ↦ (freeYonedaFunctor R).obj s.1)
      ⟨U, freeYonedaEquiv R U M m⟩ ≫= h

end SheafOfModules
