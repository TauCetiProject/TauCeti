/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
public import TauCeti.CategoryTheory.Projective.Cover

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Module.ULift
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Projective covers in `ModuleCat`

`TauCeti.IsProjectiveCover` is the module-level predicate — a surjection from a projective module
with superfluous kernel — and `TauCeti.IsEssentialEpi` is its categorical counterpart, an
epimorphism `π` such that every morphism `g` into its source with `g ≫ π` an epimorphism is itself
one. This file is the bridge between the two over `ModuleCat`: a linear map that is a projective
cover is an essential epimorphism of `ModuleCat` from a projective object, and conversely
(`TauCeti.isProjectiveCover_iff_projective_and_isEssentialEpi`), so the existence theorem of
`TauCeti/Algebra/Module/ProjectiveCover/Existence.lean` reads as a statement about objects of
`ModuleCat`.

The two translations used are Mathlib's: an epimorphism of `ModuleCat` is a surjection
(`ModuleCat.epi_iff_surjective`), and a projective object of `ModuleCat` is a projective module
(`IsProjective.iff_projective`). The module-level content of essentiality is
`TauCeti.isProjectiveCover_iff_forall_surjective`.

The existence results use a free module on the underlying set of the module covered. For these
results the ring must be small in the module universe. The simple subquotient test allows the
covering, simple and ambient modules to live in three independent universes.

## Main results

* `TauCeti.IsProjectiveCover.isEssentialEpi`: a module-level projective cover is an essential
  epimorphism of `ModuleCat`.
* `TauCeti.isProjectiveCover_iff_projective_and_isEssentialEpi`: the two readings agree — a
  morphism of `ModuleCat` is a projective cover of modules exactly when its source is a projective
  object and it is an essential epimorphism.
* `TauCeti.IsProjectiveCover.exists_surjective_from_submodule_iff_exists_ne_zero` detects a simple
  subquotient by the existence of a nonzero map from its projective cover to the ambient module.
* `TauCeti.hasProjectiveCover_iff_exists_isProjectiveCover`: an object of `ModuleCat` has a
  projective cover exactly when its underlying module has one, carried by a submodule of the free
  module on its underlying set.
* `TauCeti.exists_essentialEpi_projective`: **every object of `ModuleCat R` over a semiprimary ring
  receives an essential epimorphism from a projective object.**
* `TauCeti.exists_projectiveCover`: the same for a module over a ring finite over an Artinian ring,
  such as a finite-dimensional algebra over a field, with the two clauses of essentiality written
  out.

## References

See I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
Algebras, Vol. 1*, Section I.5.
-/

public section

namespace TauCeti

open CategoryTheory

universe u v

section Bridge

variable {R : Type u} [Ring R] {P M : ModuleCat.{v} R}

/-- **A projective cover of modules is an essential epimorphism.** The two conditions agree over
`ModuleCat`: surjectivity is `Epi` and the minimality of a superfluous kernel is exactly the
essentiality clause, by `TauCeti.isProjectiveCover_iff_forall_surjective`. -/
theorem IsProjectiveCover.isEssentialEpi {π : P ⟶ M} (h : IsProjectiveCover π.hom) :
    IsEssentialEpi π where
  epi := (ModuleCat.epi_iff_surjective π).mpr h.surjective
  epi_of_epi_comp g hg := by
    have : Module.Projective R P := h.projective
    rw [ModuleCat.epi_iff_surjective] at hg ⊢
    refine (isProjectiveCover_iff_forall_surjective h.surjective).mp h g.hom ?_
    simpa [ModuleCat.hom_comp] using hg

/-- A projective cover of modules has a projective source, read in `ModuleCat`. -/
theorem IsProjectiveCover.projective_obj {π : P ⟶ M} (h : IsProjectiveCover π.hom) :
    Projective P :=
  have : Module.Projective R P := h.projective
  inferInstance

/-- **The two readings of a projective cover agree.** A morphism of `ModuleCat` is a projective
cover of modules exactly when its source is a projective object and it is an essential
epimorphism. The backward direction recovers the module-level API — surjectivity and a superfluous
kernel — from the categorical data: a map into the source is tested through its range, a submodule
of the source and so again an object of `ModuleCat`. -/
theorem isProjectiveCover_iff_projective_and_isEssentialEpi [Small.{v} R] {π : P ⟶ M} :
    IsProjectiveCover π.hom ↔ Projective P ∧ IsEssentialEpi π := by
  refine ⟨fun h => ⟨h.projective_obj, h.isEssentialEpi⟩, fun ⟨hP, hπ⟩ => ?_⟩
  have hmod : Module.Projective R P := (IsProjective.iff_projective (R := R) ↥P).mpr hP
  have hsurj : Function.Surjective π.hom := (ModuleCat.epi_iff_surjective π).mp hπ.epi
  refine (isProjectiveCover_iff_forall_surjective hsurj).mpr fun {P'} _ _ h hcomp => ?_
  -- The range of `h` is a submodule of `P`, so essentiality applies to its inclusion.
  have hrange : Function.Surjective (π.hom ∘ₗ (LinearMap.range h).subtype) := fun y => by
    obtain ⟨x, hx⟩ := hcomp y
    exact ⟨⟨h x, LinearMap.mem_range_self h x⟩, hx⟩
  have hepi : Epi (ModuleCat.ofHom (LinearMap.range h).subtype ≫ π) := by
    rw [ModuleCat.epi_iff_surjective]
    simpa [ModuleCat.hom_comp] using hrange
  have hsub : Function.Surjective (LinearMap.range h).subtype :=
    (ModuleCat.epi_iff_surjective _).mp (hπ.epi_of_epi_comp _ hepi)
  rw [← LinearMap.range_eq_top]
  exact (Submodule.range_subtype _).symm.trans (LinearMap.range_eq_top.mpr hsub)

/-- **The two readings of the existence of a projective cover agree.** An object of
`ModuleCat.{v} R` has a projective cover in the categorical sense exactly when its underlying
module has a projective cover of modules, and the covering module may then be taken to be a
submodule of the free module on the underlying set. -/
theorem hasProjectiveCover_iff_exists_isProjectiveCover [Small.{v} R] (M : ModuleCat.{v} R) :
    HasProjectiveCover M ↔ ∃ P : Submodule R (M →₀ R),
      IsProjectiveCover (Finsupp.linearCombination R id ∘ₗ P.subtype) := by
  rw [hasProjectiveCover_iff]
  refine ⟨fun ⟨_, π, hP, hπ⟩ ↦ ?_, fun ⟨P, hP⟩ ↦ ?_⟩
  · exact (isProjectiveCover_iff_projective_and_isEssentialEpi.2 ⟨hP, hπ⟩)
      |>.exists_isProjectiveCover_comp_subtype (Finsupp.linearCombination_id_surjective R M)
  · -- The covering submodule lives in a larger universe; move the cover inside a projective
    -- presentation of `M` in `ModuleCat.{v} R`.
    have : Module.Projective R ↥(Projective.over M) :=
      (IsProjective.iff_projective (R := R) ↥(Projective.over M)).mpr
        (inferInstanceAs (Projective (Projective.over M)))
    -- Naming `P` lets the additive group structure of the submodule be found by instance search.
    obtain ⟨Q, hQ⟩ := IsProjectiveCover.exists_isProjectiveCover_comp_subtype (P := P) hP
      ((ModuleCat.epi_iff_surjective (Projective.π M)).mp inferInstance)
    have hcov : IsProjectiveCover
        ((ModuleCat.ofHom ((Projective.π M).hom ∘ₗ Q.subtype) : ModuleCat.of R Q ⟶ M)).hom := by
      rwa [ModuleCat.hom_ofHom]
    exact ⟨_, _, hcov.projective_obj, hcov.isEssentialEpi⟩

end Bridge

universe w w'

/-- Given a projective cover of a simple module `S`, a submodule of `X` surjects onto `S`
exactly when there is a nonzero map from the covering module to `X`. The equivalence holds for
arbitrary `X`, with no finite-length assumption. -/
theorem IsProjectiveCover.exists_surjective_from_submodule_iff_exists_ne_zero
    {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {S : Type w} [AddCommGroup S] [Module R S] [IsSimpleModule R S] {p : P →ₗ[R] S}
    (hp : IsProjectiveCover p) (X : Type w') [AddCommGroup X] [Module R X] :
    (∃ (N : Submodule R X) (q : N →ₗ[R] S), Function.Surjective q) ↔
      ∃ f : P →ₗ[R] X, f ≠ 0 := by
  -- Work in one module category without requiring any universe equalities or smallness of R.
  let P' := ModuleCat.of R (ULift.{max w w'} P)
  let S' := ModuleCat.of R (ULift.{max v w'} S)
  let X' := ModuleCat.of R (ULift.{max v w} X)
  let eP : P' ≃ₗ[R] P := ULift.moduleEquiv
  let eS : S' ≃ₗ[R] S := ULift.moduleEquiv
  let eX : X' ≃ₗ[R] X := ULift.moduleEquiv
  let π : P' ⟶ S' := ModuleCat.ofHom (eS.symm.toLinearMap ∘ₗ p ∘ₗ eP.toLinearMap)
  have hπ : IsProjectiveCover π.hom :=
    (hp.comp_linearEquiv eP).comp (g := eS.symm.toLinearMap) eS.symm.surjective
      (by rw [LinearEquiv.ker]; exact isSuperfluous_bot)
  have : Projective P' := hπ.projective_obj
  have : Simple S' := (simple_iff_isSimpleModule' S').mpr (IsSimpleModule.congr eS)
  let e : (P' ⟶ X') ≃+ (P →ₗ[R] X) :=
    ModuleCat.homAddEquiv.trans (LinearEquiv.arrowCongrAddEquiv eP eX)
  refine Iff.trans ?_ ((hπ.isEssentialEpi.exists_mono_epi_iff_exists_ne_zero X').trans
    (e.toEquiv.exists_congr fun _ ↦ e.map_ne_zero_iff.symm))
  constructor
  · rintro ⟨N, q, hq⟩
    let N' := N.map eX.symm.toLinearMap
    let a : N ≃ₗ[R] N' := eX.symm.submoduleMap N
    exact ⟨ModuleCat.of R N', ModuleCat.ofHom N'.subtype,
      ModuleCat.ofHom (eS.symm.toLinearMap ∘ₗ q ∘ₗ a.symm.toLinearMap),
      (ModuleCat.mono_iff_injective _).mpr N'.injective_subtype,
      (ModuleCat.epi_iff_surjective _).mpr (eS.symm.surjective.comp (hq.comp a.symm.surjective))⟩
  · rintro ⟨U, i, q, hi, hq⟩
    let j := eX.toLinearMap ∘ₗ i.hom
    let a := LinearEquiv.ofInjective j (eX.injective.comp ((ModuleCat.mono_iff_injective i).mp hi))
    exact ⟨LinearMap.range j, eS.toLinearMap ∘ₗ q.hom ∘ₗ a.symm.toLinearMap,
      eS.surjective.comp (((ModuleCat.epi_iff_surjective q).mp hq).comp a.symm.surjective)⟩

section Existence

/-- **Every object of `ModuleCat R` over a semiprimary ring has a projective cover**: it receives
an essential epimorphism from a projective object. Unfolding `TauCeti.IsEssentialEpi`, this says
that `π` is an epimorphism and that every `i : X ⟶ P` with `i ≫ π` an epimorphism is one. -/
theorem exists_essentialEpi_projective (R : Type u) [Ring R] [IsSemiprimaryRing R]
    [Small.{v} R] (M : ModuleCat.{v} R) :
    ∃ (P : ModuleCat.{v} R) (π : P ⟶ M), Projective P ∧ IsEssentialEpi π :=
  (hasProjectiveCover_iff M).1 <|
    (hasProjectiveCover_iff_exists_isProjectiveCover M).2 (exists_isProjectiveCover R M)

/-- **Every object of `ModuleCat A` over a ring `A` finite over an Artinian ring has a projective
cover.** Here `K` is an Artinian ring acting on `A` compatibly with its multiplication, with `A`
finite as a `K`-module; for instance, `A` may be a finite-dimensional algebra over a field. No
finiteness is required of the module. Essentiality is spelled out here as its two clauses, so that
the statement is usable without unfolding `TauCeti.IsEssentialEpi`. -/
theorem exists_projectiveCover (K : Type v) [Ring K] [IsArtinianRing K] {A : Type u} [Ring A]
    [Module K A] [IsScalarTower K A A] [Module.Finite K A] (M : ModuleCat.{u} A) :
    ∃ (P : ModuleCat.{u} A) (π : P ⟶ M), Projective P ∧ Epi π ∧
      ∀ (X : ModuleCat.{u} A) (i : X ⟶ P), Epi (i ≫ π) → Epi i := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  obtain ⟨P, π, hP, hπ⟩ := exists_essentialEpi_projective A M
  exact ⟨P, π, hP, hπ.epi, fun _ i => hπ.epi_of_epi_comp i⟩

end Existence

end TauCeti
