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
import TauCeti.Algebra.Module.Trace.Generation

/-!
# Testing a property on the left regular module

For a complete family of labelled projective covers, each cover source is a summand
of the regular module. In the other direction, every finitely generated projective
is a summand of a finite biproduct of cover sources. For properties closed under
retracts and finite coproducts, testing the regular module therefore amounts to testing
the individual cover sources.
The regular module need not have finite length.
-/

public section

namespace TauCeti.LabelledCovers

open CategoryTheory CategoryTheory.Limits

universe u v w

attribute [local instance] Abelian.hasFiniteBiproducts

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- Finitely many projective covers of simples suffice to generate a finitely generated
module. Repetitions are allowed, and the empty family suffices for zero. -/
theorem exists_epi_biproduct (M : ModuleCat.{v} R) [Module.Finite R M] :
    ∃ (n : ℕ) (j : Fin n → I) (p : (⨁ fun k ↦ D.P (j k)) ⟶ M), Epi p := by
  have ht : Module.traceFamily R (fun i ↦ ↥(D.P i)) M = ⊤ := by
    by_contra h
    obtain ⟨i, g, hg⟩ := D.exists_range_not_le _ h
    exact hg (Module.range_le_traceFamily R (fun j ↦ ↥(D.P j)) M i g)
  obtain ⟨n, j, f, hf⟩ :=
    (Module.traceFamily_eq_top_iff_exists_fin R M (fun i ↦ ↥(D.P i))).mp ht
  let p : ∀ k, D.P (j k) ⟶ M := fun k ↦ ModuleCat.ofHom (f k)
  refine ⟨n, j, biproduct.desc p, (ModuleCat.epi_iff_surjective _).mpr ?_⟩
  apply LinearMap.range_eq_top.mp
  refine top_le_iff.mp (hf.ge.trans (iSup_le fun k ↦ ?_))
  have h := LinearMap.range_comp_le_range (biproduct.ι (fun k ↦ D.P (j k)) k).hom
    (biproduct.desc p).hom
  rw [← ModuleCat.hom_comp, biproduct.ι_desc] at h
  simpa only [p, ModuleCat.hom_ofHom] using h

/-- A property closed under retracts and finite coproducts holds for all finitely generated
projectives as soon as it holds for the labelled covers. -/
theorem prop_of_finite_projective (Q : ObjectProperty (ModuleCat.{v} R))
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteCoproducts] (h : ∀ i, Q (D.P i))
    (M : ModuleCat.{v} R) [Module.Finite R M] [Projective M] : Q M := by
  obtain ⟨n, j, p, hp⟩ := D.exists_epi_biproduct M
  exact Q.prop_of_retract ⟨Projective.factorThru (𝟙 M) p, p, Projective.factorThru_comp _ _⟩
    (Q.prop_of_isColimit_cofan (biproduct.isColimit fun k ↦ D.P (j k)) fun k ↦ h (j k))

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
