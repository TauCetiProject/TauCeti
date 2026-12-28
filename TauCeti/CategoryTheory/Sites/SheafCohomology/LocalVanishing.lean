/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.Algebra.Homology.Ext.Efface

/-!
# Cohomology classes of positive degree vanish locally

A class of positive degree in the cohomology `Hⁿ⁺¹(U, F)` of an abelian sheaf on a site restricts
to zero on the members of a covering of `U`. The proof uses neither injective nor acyclic
resolutions: the class is an `Ext` class on the free abelian sheaf `ℤ[U]`, it is killed by some
epimorphism `Z ⟶ ℤ[U]`, and the canonical section of `ℤ[U]` over `U` lifts to `Z` locally.

## Main results

* `CategoryTheory.Sheaf.cohomologyPresheaf_equalizerSieve_zero_mem`: the statement above.

## References

* [Stacks: Tag 01FW](https://stacks.math.columbia.edu/tag/01FW), Lemma 21.7.3.
-/

public section

open Opposite CategoryTheory.Abelian TauCeti.CategoryTheory

universe w v u

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- Every positive-degree cohomology class restricts to zero on a covering sieve. See Stacks
Project, Lemma 21.7.3 (tag 01FW). -/
theorem cohomologyPresheaf_equalizerSieve_zero_mem (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ)
    {U : Cᵒᵖ} (x : (F.cohomologyPresheaf (n + 1)).obj U) :
    Presheaf.equalizerSieve x 0 ∈ J U.unop := by
  let e : Ext ((freeYonedaSheafFunctor J).obj U.unop) F (n + 1) := F.H'AddEquivExt (n + 1) U.unop x
  obtain ⟨Z, p, hp, he⟩ := e.exists_epi_mk₀_comp_eq_zero
  have : IsLocallySurjective p := (isLocallySurjective_iff_epi' (φ := p)).2 hp
  let s := freeYonedaSheafSectionsEquiv J U.unop _ (𝟙 _)
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J p.hom s)
  rintro W g ⟨t, ht⟩
  -- The section `t` of `Z` gives a factorization of `ℤ[W] ⟶ ℤ[U]` through `p`.
  have h := freeYonedaSheafSectionsEquiv_symm_comp_eq_map_comp J g p t s ht
  rw [AddEquiv.symm_apply_apply, Category.comp_id] at h
  rw [Presheaf.equalizerSieve_apply, map_zero]
  refine (F.cohomologyPresheaf_map_apply g (n + 1) e).trans ?_
  rw [← h, ← Ext.mk₀_comp_mk₀_assoc, he]
  exact Ext.comp_zero _ _ _ _ _

end CategoryTheory.Sheaf
