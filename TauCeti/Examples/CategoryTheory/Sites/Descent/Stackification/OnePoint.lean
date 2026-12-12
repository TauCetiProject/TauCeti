/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Spaces
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Sites.Descent.Stackification.MaximalCovers

/-!
# Stackification of a constant pseudofunctor on the one-point space

On the site of open subsets of the one-point space, the stackification of the constant
pseudofunctor with fibre a category `D` has fibre `D` over the whole space
(`TauCeti.OnePointStackificationExample.fiberEquivalence`). In general the constant
pseudofunctor is not a prestack here: over the empty open set, which the empty sieve covers, its
Hom presheaf between `M` and `N` is a sheaf only when there is exactly one morphism `M ⟶ N` in
`D`. So this uses the associated stack of an arbitrary pseudofunctor,
`TauCeti.Stack.stackificationOfPseudofunctor`, which needs no prestack hypothesis.

The result need not be groupoid-valued: for `D` the category of types, the fibre over the whole
space is not a groupoid (`TauCeti.OnePointStackificationExample.not_isGroupoid_types`).
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace TauCeti.Stack

universe u

namespace TauCeti.OnePointStackificationExample

/-- The only covering sieve of the whole one-point space is the maximal one. -/
theorem eq_top_of_mem {S : Sieve (⊤ : Opens PUnit.{u + 1})}
    (hS : S ∈ Opens.grothendieckTopology PUnit.{u + 1} ⊤) : S = ⊤ := by
  obtain ⟨V, f, hf, hV⟩ := hS PUnit.unit trivial
  obtain rfl : V = ⊤ := by
    ext x
    cases x
    simpa using hV
  rw [← Sieve.id_mem_iff_eq_top]
  rwa [Subsingleton.elim f (𝟙 _)] at hf

variable (D : Type (u + 1)) [Category.{u} D]

/-- The unit of the stackification of the constant pseudofunctor with fibre `D` on the one-point
space is an equivalence on the fibres over the whole space. -/
theorem isEquivalence_app_top :
    ((toStackificationOfPseudofunctor.{u, u, u + 1} (Opens.grothendieckTopology PUnit.{u + 1})
      (Pseudofunctor.constant (Opens PUnit.{u + 1}) D)).app (.mk (op ⊤))).toFunctor.IsEquivalence :=
  isEquivalence_toStackificationOfPseudofunctor_app _ _ fun _ ↦ eq_top_of_mem

/-- **On the one-point site the stackification of the constant pseudofunctor with fibre `D` is
`D` again**, over the whole space. -/
def fiberEquivalence :
    D ≌ (stackificationOfPseudofunctor.{u} (Opens.grothendieckTopology PUnit.{u + 1})
      (Pseudofunctor.constant (Opens PUnit.{u + 1}) D)).obj (.mk (op ⊤)) :=
  haveI := isEquivalence_app_top D
  ((toStackificationOfPseudofunctor.{u, u, u + 1} (Opens.grothendieckTopology PUnit.{u + 1})
    (Pseudofunctor.constant (Opens PUnit.{u + 1}) D)).app (.mk (op ⊤))).toFunctor.asEquivalence

/-- The functor of `fiberEquivalence D` is the unit of the stackification over the whole space. -/
@[simp]
theorem fiberEquivalence_functor :
    (fiberEquivalence D).functor =
      ((toStackificationOfPseudofunctor.{u, u, u + 1} (Opens.grothendieckTopology PUnit.{u + 1})
        (Pseudofunctor.constant (Opens PUnit.{u + 1}) D)).app (.mk (op ⊤))).toFunctor :=
  (rfl)

/-- The stackification of the constant pseudofunctor with fibre the category of types is not
groupoid-valued: its fibre over the whole one-point space is not a groupoid. -/
theorem not_isGroupoid_types :
    ¬ IsGroupoid ((stackificationOfPseudofunctor.{u} (Opens.grothendieckTopology PUnit.{u + 1})
      (Pseudofunctor.constant (Opens PUnit.{u + 1}) (Type u))).obj (.mk (op ⊤))) := by
  intro h
  let f : PEmpty.{u + 1} ⟶ PUnit.{u + 1} := TypeCat.ofHom fun x ↦ x.elim
  have : IsIso f := isIso_of_reflects_iso f (fiberEquivalence (Type u)).functor
  obtain ⟨x, -⟩ := ((isIso_iff_bijective f).1 this).2 PUnit.unit
  exact x.elim

end TauCeti.OnePointStackificationExample
