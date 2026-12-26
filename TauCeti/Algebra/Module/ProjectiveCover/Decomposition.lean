/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Decomposing finite projectives by their simple quotients

The projective cover of a finitely generated module can be built from covers
of its simple quotients. For a projective object this cover is an isomorphism,
and uniqueness of covers identifies the factors with the labelled projectives.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  (M : ModuleCat.{v} R) [Module.Finite R M]

/-- A finite projective with simple quotients labelled in an allowed set is a
finite sum of the corresponding projective covers. Labels may repeat. -/
theorem exists_iso_biproduct_of_projective [Projective M] {s : Set I}
    (h : ∀ i, ∀ f : M ⟶ D.L i, f ≠ 0 → i ∈ s) :
    ∃ (n : ℕ) (j : Fin n → I), (∀ k, j k ∈ s) ∧ Nonempty (M ≅ ⨁ fun k ↦ D.P (j k)) := by
  have covers (N : Submodule R M) (hN : IsCoatom N) :
      ∃ j ∈ s, ∃ q : D.P j →ₗ[R] M ⧸ N, IsProjectiveCover q := by
    have := isSimpleModule_iff_isCoatom.mpr hN
    obtain ⟨j, ⟨a⟩⟩ := D.complete (ModuleCat.of R (M ⧸ N))
    let g : M ⟶ D.L j := ModuleCat.ofHom N.mkQ ≫ a.hom
    have : Epi (ModuleCat.ofHom N.mkQ) :=
      (ModuleCat.epi_iff_surjective _).mpr N.mkQ_surjective
    have hg : g ≠ 0 := fun hz ↦ Simple.not_isZero _ (IsZero.of_epi_eq_zero g hz)
    refine ⟨j, h j g hg, _, (D.cover j).comp a.symm.toLinearEquiv.surjective ?_⟩
    rw [LinearEquiv.ker]
    exact isSuperfluous_bot
  obtain ⟨n, P, _, _, N, p, f, hN, hp, -, hf⟩ :=
    exists_isProjectiveCover_pi_of_forall_isCoatom_exists_isProjectiveCover.{u, v, v}
      (R := R) (M := M) fun N hN ↦ by
        obtain ⟨j, -, q, hq⟩ := covers N hN
        exact ⟨D.P j, inferInstance, inferInstance, q, hq⟩
  have factors (k : Fin n) : ∃ j ∈ s, Nonempty (P k ≃ₗ[R] D.P j) := by
    obtain ⟨j, hj, q, hq⟩ := covers (N k) (hN k)
    obtain ⟨e, -⟩ := (hp k).exists_linearEquiv hq
    exact ⟨j, hj, ⟨e⟩⟩
  choose j hj e using factors
  -- Use categorical projectivity here so the ring need not be small in the module universe.
  let π : ModuleCat.of R (∀ k, P k) ⟶ M := ModuleCat.ofHom f
  have : IsEssentialEpi π := IsProjectiveCover.isEssentialEpi hf
  have := this.isIso_of_projective_target
  exact ⟨n, j, hj, ⟨(asIso π).symm ≪≫
    (LinearEquiv.piCongrRight fun k ↦ (e k).some).toModuleIso ≪≫
    (ModuleCat.biproductIsoPi fun k ↦ D.P (j k)).symm⟩⟩

end TauCeti.LabelledCovers
