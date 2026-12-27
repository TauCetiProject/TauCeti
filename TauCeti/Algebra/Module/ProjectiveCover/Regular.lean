/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import TauCeti.Algebra.Module.ProjectiveCover.Decomposition

/-!
# Testing a property on the left regular module

For a complete family of labelled projective covers, each cover source is a summand
of the regular module. In the other direction, every finitely generated projective
is a finite biproduct of cover sources. For properties closed under
retracts and finite coproducts, testing the regular module therefore amounts to testing
the individual cover sources.
The regular module need not have finite length.
-/

public section

namespace TauCeti.LabelledCovers

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- A property closed under finite coproducts holds for all finitely generated
projectives as soon as it holds for the labelled covers. -/
theorem prop_of_finite_projective (Q : ObjectProperty (ModuleCat.{v} R))
    [Q.IsClosedUnderFiniteCoproducts] (h : ∀ i, Q (D.P i))
    (M : ModuleCat.{v} R) [Module.Finite R M] [Projective M] : Q M := by
  obtain ⟨_, j, -, ⟨e⟩⟩ := D.exists_iso_biproduct_of_projective M
    (s := Set.univ) (fun _ _ _ ↦ Set.mem_univ _)
  exact Q.prop_of_isColimit_cofan
    ((biproduct.isColimit fun k ↦ D.P (j k)).extendIso e.inv) fun k ↦ h (j k)

variable (D : LabelledCovers.{u, u} R I)

/-- A projective cover of a simple module is a summand of the left regular module. -/
theorem nonempty_retract_regular (i : I) : Nonempty (Retract (D.P i) (ModuleCat.of R R)) := by
  have := IsSimpleModule.nontrivial R (D.L i)
  obtain ⟨x, hx⟩ := exists_ne (0 : D.L i)
  let f : ModuleCat.of R R ⟶ D.L i := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hf : Epi f := (ModuleCat.epi_iff_surjective f).mpr
    (IsSimpleModule.toSpanSingleton_surjective R hx)
  obtain ⟨p, -, hp⟩ := (D.cover i).isEssentialEpi.exists_comp_eq_and_isSplitEpi hf
  exact ⟨⟨section_ p, p, IsSplitEpi.id p⟩⟩

/-- A property closed under retracts and finite coproducts holds on the regular module
exactly when it holds on each labelled projective cover source. -/
theorem prop_regular_iff (Q : ObjectProperty (ModuleCat.{u} R))
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteCoproducts] :
    Q (ModuleCat.of R R) ↔ ∀ i, Q (D.P i) :=
  ⟨fun h i ↦ Q.prop_of_retract (D.nonempty_retract_regular i).some h,
    fun h ↦ D.prop_of_finite_projective _ h _⟩

end TauCeti.LabelledCovers
