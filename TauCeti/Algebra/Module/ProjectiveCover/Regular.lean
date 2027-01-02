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

A projective cover of a cyclic module is a summand of the regular module. Given
a complete family of labelled covers, every finitely generated projective is a
finite biproduct of the cover sources. For properties closed under
retracts and finite coproducts, testing the regular module therefore amounts to testing
the individual cover sources.
The regular module need not have finite length.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {R : Type u} [Ring R]

/-- A projective cover of a cyclic module is a summand of the left regular module. -/
theorem IsProjectiveCover.nonempty_retract_regular {P L : ModuleCat.{u} R}
    [Module.IsPrincipal R L]
    {π : P ⟶ L} (h : IsProjectiveCover π.hom) : Nonempty (Retract P (ModuleCat.of R R)) := by
  have := h.projective_obj
  obtain ⟨x, hx⟩ := Submodule.IsPrincipal.principal (⊤ : Submodule R L)
  let f : ModuleCat.of R R ⟶ L := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  have hf : Epi f := (ModuleCat.epi_iff_surjective f).mpr
    (LinearMap.range_eq_top.mp ((LinearMap.range_toSpanSingleton x).trans hx.symm))
  obtain ⟨p, -, hp⟩ := h.isEssentialEpi.exists_comp_eq_and_isSplitEpi hf
  exact ⟨⟨section_ p, p, IsSplitEpi.id p⟩⟩

namespace LabelledCovers

variable {I : Type w} (D : LabelledCovers.{u, v} R I)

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

/-- A property closed under retracts and finite coproducts holds on the regular module
exactly when it holds on each labelled projective cover source. -/
theorem prop_regular_iff (Q : ObjectProperty (ModuleCat.{u} R))
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteCoproducts] :
    Q (ModuleCat.of R R) ↔ ∀ i, Q (D.P i) :=
  ⟨fun h i ↦ Q.prop_of_retract (D.cover i).nonempty_retract_regular.some h,
    fun h ↦ D.prop_of_finite_projective _ h _⟩

end LabelledCovers

end TauCeti
