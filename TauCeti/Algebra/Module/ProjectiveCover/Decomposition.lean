/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Decomposing finite projectives by their simple quotients

Labelled projective covers generate every finitely generated module by a finite
biproduct. For projectives we split the epimorphism and apply Krull–Schmidt to
the retract via `TauCeti.exists_iso_biproduct_of_retract`.
The simple quotients restrict which labels occur in the decomposition.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  (M : ModuleCat.{v} R) [Module.Finite R M]

/-- Every finitely generated module is a quotient of a finite sum of cover sources. -/
theorem exists_epi_biproduct :
    ∃ (n : ℕ) (j : Fin n → I) (p : (⨁ fun k ↦ D.P (j k)) ⟶ M), Epi p := by
  classical
  let F := Σ i, D.P i →ₗ[R] M
  let U : F → Submodule R M := fun f ↦ LinearMap.range f.2
  have h : (⊤ : Submodule R M) ≤ ⨆ f, U f := by
    by_contra hn
    obtain ⟨i, g, hg⟩ := D.exists_range_not_le _ (fun he ↦ hn he.ge)
    exact hg (le_iSup U ⟨i, g⟩)
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact _).mp
    (Module.Finite.fg_top (R := R) (M := M))).exists_finset_of_le_iSup U h
  let e := s.equivFin
  let P := fun k ↦ D.P (e.symm k).val.1
  let p : (⨁ P) ⟶ M := biproduct.desc fun k ↦ ModuleCat.ofHom (e.symm k).val.2
  refine ⟨s.card, fun k ↦ (e.symm k).val.1, p, (ModuleCat.epi_iff_range_eq_top p).mpr
    (top_unique (hs.trans (iSup₂_le fun f hf ↦ ?_)))⟩
  have hr (k : Fin s.card) : U (e.symm k).val ≤ LinearMap.range p.hom := by
    have he := LinearMap.range_comp_le_range (biproduct.ι P k).hom p.hom
    rw [← ModuleCat.hom_comp, biproduct.ι_desc] at he
    exact he
  simpa using hr (e ⟨f, hf⟩)

/-- A finite projective with simple quotients labelled in an allowed set is a
finite sum of the corresponding projective covers. Labels may repeat. -/
theorem exists_iso_biproduct_of_projective [Projective M] {s : Set I}
    (h : ∀ i, ∀ f : M ⟶ D.L i, f ≠ 0 → i ∈ s) :
    ∃ (n : ℕ) (j : Fin n → I), (∀ k, j k ∈ s) ∧ Nonempty (M ≅ ⨁ fun k ↦ D.P (j k)) := by
  obtain ⟨m, l, p, hp⟩ := D.exists_epi_biproduct M
  let Y := fun k ↦ D.P (l k)
  have hY : ∀ k, IsLocalRing (End (Y k)) :=
    fun k ↦ (D.cover (l k)).isEssentialEpi.isLocalRing_end_of_simple
  let r : Retract M (⨁ Y) := ⟨Projective.factorThru (𝟙 M) p, p, Projective.factorThru_comp _ _⟩
  obtain ⟨n, Q, hQ, ⟨e⟩⟩ := exists_iso_biproduct_of_retract Y hY r
  have hj (k : Fin n) : ∃ i ∈ s, Nonempty (Q k ≅ D.P i) := by
    have := hQ k
    let a := ((biproduct.bicone Q).retract k).trans e.symm.retract
    obtain ⟨b, hb⟩ := exists_isIso_comp_π_of_retract Y hY (a.trans r)
    let u : Q k ≅ D.P (l b) := asIso ((a.trans r).i ≫ biproduct.π Y b)
    refine ⟨l b, h _ (a.r ≫ u.hom ≫ D.projection (l b)) ?_, ⟨u⟩⟩
    intro hz
    apply D.projection_ne_zero (l b)
    simpa using (u.inv ≫ a.i) ≫= hz
  choose j hj he using hj
  exact ⟨n, j, hj, ⟨e ≪≫ biproduct.mapIso fun k ↦ (he k).some⟩⟩

end TauCeti.LabelledCovers
