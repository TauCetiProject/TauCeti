/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import TauCeti.Algebra.Module.Projective.FreeComplement

/-!
# Categorical and module projectivity

A module that is projective as an object of `ModuleCat` and receives a surjection from a
projective module is a projective module. No smallness assumption on the ring is needed: the
splitting of the surjection is produced by the lifting property of the object itself. Likewise a
retract in `ModuleCat` of a finitely generated or projective module is finitely generated or
projective, without smallness assumptions. A module linearly equivalent to the ring is projective
as an object of `ModuleCat`.

## Main results

* `LinearMap.moduleProjective_of_projective_of_surjective`: categorical projectivity of a module
  that is the image of a projective module gives `Module.Projective`.
* `CategoryTheory.Retract.moduleFinite`, `CategoryTheory.Retract.moduleProjective`: a retract of a
  finitely generated, respectively projective, module is finitely generated, respectively
  projective.
* `ModuleCat.projective_of_linearEquiv`: a module linearly equivalent to the ring is projective.
* `ModuleCat.exists_free_prod`: a finite projective module has a finite projective complement
  whose product with it is free.
-/

public section

open CategoryTheory

universe u v

variable {R : Type u} [Ring R]

/-- A module `M` that is projective as an object of `ModuleCat` and receives a surjection from a
projective module is projective: the identity of `M` lifts through the surjection, which
splits it. -/
theorem LinearMap.moduleProjective_of_projective_of_surjective {P M : Type v}
    [AddCommGroup P] [Module R P] [Module.Projective R P] [AddCommGroup M] [Module R M]
    [Projective (ModuleCat.of R M)] {f : P →ₗ[R] M} (hf : Function.Surjective f) :
    Module.Projective R M := by
  have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
  let s := Projective.factorThru (𝟙 (ModuleCat.of R M)) (ModuleCat.ofHom f)
  have hs : s ≫ ModuleCat.ofHom f = 𝟙 (ModuleCat.of R M) := Projective.factorThru_comp _ _
  exact Module.Projective.of_split s.hom f
    (by ext x; simpa using ConcreteCategory.congr_hom hs x)

namespace CategoryTheory.Retract

/-- A retract of a finitely generated module is finitely generated. -/
theorem moduleFinite {M N : ModuleCat.{v} R} (h : Retract M N) [Module.Finite R N] :
    Module.Finite R M :=
  .of_surjective h.r.hom ((ModuleCat.epi_iff_surjective _).1 inferInstance)

/-- A retract of a projective module is projective. -/
theorem moduleProjective {M N : ModuleCat.{v} R} (h : Retract M N) [Module.Projective R N] :
    Module.Projective R M :=
  .of_split h.i.hom h.r.hom (by rw [← ModuleCat.hom_comp, h.retract, ModuleCat.hom_id])

end CategoryTheory.Retract

/-- A module linearly equivalent to its ring of scalars is projective as an object of `ModuleCat`:
the preimage of `1` is a basis. -/
theorem ModuleCat.projective_of_linearEquiv {M : ModuleCat.{u} R} (e : M ≃ₗ[R] R) :
    Projective M :=
  ModuleCat.projective_of_free ((Module.Basis.singleton Unit R).map e.symm)

/-- A finitely generated projective module has a finitely generated projective complement,
bundled in `ModuleCat`, whose product with it is free. This is the bundled form of
`Module.Projective.exists_prod_linearEquiv_fin`. -/
theorem ModuleCat.exists_free_prod (M : ModuleCat.{u} R) [Module.Finite R M]
    [Module.Projective R M] :
    ∃ N : ModuleCat.{u} R, Module.Finite R N ∧ Module.Projective R N ∧ Module.Free R (M × N) := by
  obtain ⟨N, _, _, _, _, n, ⟨e⟩⟩ := Module.Projective.exists_prod_linearEquiv_fin R M
  exact ⟨.of R N, ‹_›, ‹_›, .of_equiv e.symm⟩
