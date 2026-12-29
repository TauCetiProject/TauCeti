/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Detecting support by morphisms to extensions of simple modules

For a finite-length source, embed each excluded simple into its test module.
If maps to the excluded test modules vanish, all simple quotients have allowed labels. Vanishing of
first extensions from these quotients to the excluded test modules permits
repeating the test on the kernel. Only labels occurring in the given module
need to satisfy the extension condition.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  {M : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

variable [HasExt.{t} (ModuleCat.{v} R)] {s : Set I}

/-- Detect support of a finite-length module by testing morphisms to modules
containing the excluded simples, assuming the relevant first extensions vanish. -/
theorem supportedOn_of_hom_eq_zero {C : I → ModuleCat.{v} R}
    (hC : ∀ i ∉ s, ∃ f : D.L i ⟶ C i, Mono f)
    (hh : ∀ i, i ∉ s → ∀ f : M ⟶ C i, f = 0)
    (he : ∀ j ∈ s, (∃ f : D.P j ⟶ M, f ≠ 0) →
      ∀ i, i ∉ s → ∀ x : Ext.{t} (D.L j) (C i) 1, x = 0) :
    D.supportedOn s M := by
  revert hh he
  refine D.induction_on_simple_quotient (M := M) (fun X ↦
    (∀ i, i ∉ s → ∀ f : X ⟶ C i, f = 0) →
    (∀ j ∈ s, (∃ f : D.P j ⟶ X, f ≠ 0) →
      ∀ i, i ∉ s → ∀ x : Ext.{t} (D.L j) (C i) 1, x = 0) →
    D.supportedOn s X) (fun _ hz _ _ ↦ (D.supportedOn s).prop_of_isZero hz) ?_
  intro S hS j e ih hh he
  have := hS.epi_g
  have := hS.mono_f
  have hj : j ∈ s := by
    by_contra hn
    obtain ⟨t, ht⟩ := hC j hn
    exact Simple.not_isZero _ (IsZero.of_mono_eq_zero t
      (zero_of_epi_comp (S.g ≫ e.hom) (hh j hn _)))
  refine ObjectProperty.prop_X₂_of_shortExact _ hS (ih ?_ ?_)
    ((D.supportedOn s).prop_of_iso e.symm ((D.supportedOn_simple_iff s j).mpr hj))
  · intro i hi f
    obtain ⟨g, hg⟩ := Projective.factors (D.projection j) (S.g ≫ e.hom)
    have hne : g ≠ 0 := by
      rintro rfl
      exact D.projection_ne_zero j (hg.symm.trans zero_comp)
    obtain ⟨b, hb⟩ := hS.exists_f_comp_eq_of_ext_eq_zero
      (ext_eq_zero_of_iso e (he j hj ⟨g, hne⟩ i hi)) f
    rw [← hb, hh i hi b, comp_zero]
  · rintro k hk ⟨f, hf⟩
    exact he k hk ⟨f ≫ S.f, fun h ↦ hf (zero_of_comp_mono S.f h)⟩

end TauCeti.LabelledCovers
