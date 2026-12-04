/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Basic facts about commutative algebras

A morphism `f : R ⟶ S` of commutative `k`-algebras makes `S` an `R`-algebra through
`f.hom.toRingHom.toAlgebra`. This file records the scalar tower `R → S → T` carried by these
algebra structures for morphisms `f : R ⟶ S`, `g : S ⟶ T` and `fg : R ⟶ T` with `f ≫ g = fg`.
The scalar tower `k → R → S` of a single morphism is Mathlib's `IsScalarTower.of_algHom f.hom`.

It also records that the forgetful functor from commutative `k`-algebras in any universe to
commutative rings reflects isomorphisms. Mathlib's `CommAlgCat.reflectsIsomorphisms_forget` covers
only algebras in the universe of `k`.

## Main statements

* `CommAlgCat.isScalarTower_toAlgebra_of_comp`: the scalar tower `R → S → T`.
* `CommAlgCat.reflectsIsomorphisms_forget₂CommRingCat`: the forgetful functor to commutative rings
  reflects isomorphisms.
* `CommAlgCat.exists_comp_eq_of_injective`: a morphism with values in the range of an injective
  morphism factors through it.
-/

public section

open CategoryTheory

universe v u

namespace CommAlgCat

variable {k : Type u} [CommRing k] {R S T : CommAlgCat.{v} k}

/-- The scalar tower `R → S → T` of the algebra structures given by morphisms `f : R ⟶ S`,
`g : S ⟶ T` and `fg : R ⟶ T` with `f ≫ g = fg`. -/
lemma isScalarTower_toAlgebra_of_comp (f : R ⟶ S) (g : S ⟶ T) (fg : R ⟶ T) (h : f ≫ g = fg) :
    letI := f.hom.toRingHom.toAlgebra
    letI := g.hom.toRingHom.toAlgebra
    letI := fg.hom.toRingHom.toAlgebra
    IsScalarTower R S T :=
  letI := f.hom.toRingHom.toAlgebra
  letI := g.hom.toRingHom.toAlgebra
  letI := fg.hom.toRingHom.toAlgebra
  IsScalarTower.of_algebraMap_eq fun r ↦ by
    subst h
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      CommAlgCat.hom_comp, AlgHom.comp_apply]

/-- The forgetful functor from commutative algebras to commutative rings reflects isomorphisms:
a morphism of algebras whose underlying ring map is an isomorphism is an isomorphism. -/
instance reflectsIsomorphisms_forget₂CommRingCat :
    (forget₂ (CommAlgCat.{v} k) CommRingCat.{v}).ReflectsIsomorphisms where
  reflects f _ :=
    let i := asIso ((forget CommRingCat.{v}).map ((forget₂ (CommAlgCat.{v} k) _).map f))
    (isoMk { f.hom, i.toEquiv with }).isIso_hom

/-- A morphism `α : C ⟶ B` whose values lie in the range of an injective morphism `ι : A ⟶ B`
factors through `ι`. -/
theorem exists_comp_eq_of_injective {A B C : CommAlgCat.{v} k} (ι : A ⟶ B)
    (hι : Function.Injective ι.hom) (α : C ⟶ B) (hα : ∀ c, α.hom c ∈ ι.hom.range) :
    ∃ γ : C ⟶ A, γ ≫ ι = α := by
  let e := AlgEquiv.ofInjective ι.hom hι
  refine ⟨ofHom ((e.symm : ι.hom.range →ₐ[k] A).comp (α.hom.codRestrict ι.hom.range hα)), ?_⟩
  ext c
  rw [CommAlgCat.hom_comp, AlgHom.comp_apply, hom_ofHom, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, ← AlgEquiv.ofInjective_apply ι.hom hι, AlgEquiv.apply_symm_apply,
    AlgHom.coe_codRestrict]

end CommAlgCat
