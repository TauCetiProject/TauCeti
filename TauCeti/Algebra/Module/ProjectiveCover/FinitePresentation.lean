/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Module.ProjectiveCover.LabelledCovers
import TauCeti.Algebra.Category.ModuleCat.Simple
import TauCeti.CategoryTheory.Abelian.Projective.Cover

/-!
# Detecting projectivity of finitely presented modules

With labelled covers, finite presentation makes the kernel of a projective cover
finitely generated. This lets us test projectivity against the labelled simples
without assuming that the ring is left perfect.

The argument adapts the degree-one case of
`LabelledCovers.hasProjectiveDimensionLT_iff_forall_ext_simple_eq_zero`.
As in `LabelledCovers.exists_iso_biproduct_of_projective`, the covers of the
simple quotients supply a cover in the given module universe.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- A finitely presented module is projective if all its first extensions
by labelled simples vanish. -/
theorem projective_of_ext_simple_eq_zero [HasExt.{t} (ModuleCat.{v} R)]
    {M : ModuleCat.{v} R} [Module.FinitePresentation R M]
    (h : ∀ i, ∀ x : Ext.{t} M (D.L i) 1, x = 0) : Projective M := by
  obtain ⟨n, P, _, _, _, _, f, -, -, -, hf⟩ :=
    exists_isProjectiveCover_pi_of_forall_isCoatom_exists_isProjectiveCover.{u, v, v}
      (R := R) (M := M) fun N hN ↦ by
        have := isSimpleModule_iff_isCoatom.mpr hN
        obtain ⟨i, ⟨e⟩⟩ := D.complete (ModuleCat.of R (M ⧸ N))
        refine ⟨D.P i, inferInstance, inferInstance, _,
          (D.cover i).comp e.symm.toLinearEquiv.surjective ?_⟩
        rw [LinearEquiv.ker]
        exact isSuperfluous_bot
  let π : ModuleCat.of R (∀ k, P k) ⟶ M := ModuleCat.ofHom f
  have hπ : IsEssentialEpi π := IsProjectiveCover.isEssentialEpi hf
  have := hπ.epi
  -- Any simple quotient of the kernel would extend over the cover by Ext vanishing.
  -- Essentiality forces every such extension to vanish on the kernel.
  have hK : IsZero (kernel π) := by
    have := hf.finite
    have := Module.Finite.of_fg (Module.FinitePresentation.fg_ker f hf.surjective)
    have := Module.Finite.equiv (ModuleCat.kernelIsoKer π).symm.toLinearEquiv
    by_contra hn
    obtain ⟨S, hS, p, hp⟩ := ModuleCat.exists_epi_simple (kernel π) hn
    obtain ⟨i, ⟨e⟩⟩ := D.complete S
    obtain ⟨g, hg⟩ :=
      (kernelSequence_shortExact π).exists_f_comp_eq_of_ext_eq_zero (h i) (p ≫ e.hom)
    exact Simple.not_isZero _ (IsZero.of_epi_eq_zero (p ≫ e.hom)
      (hg.symm.trans (hπ.kernel_ι_comp_eq_zero_of_simple g)))
  have : Mono π := Abelian.mono_of_kernel_ι_eq_zero π (hK.eq_of_src _ _)
  have := isIso_of_mono_of_epi π
  exact Projective.of_iso (asIso π) (IsProjectiveCover.projective_obj hf)

end TauCeti.LabelledCovers
