/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support
public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Category.ModuleCat.FiniteLength.Basic
import TauCeti.CategoryTheory.Exact.ExtOrthogonal

/-!
# Detecting support by morphisms to extensions of simple modules

For a finite-length source, choose an embedding of each simple into a test module. If maps to the excluded
test modules vanish, all simple quotients have allowed labels. Vanishing of
first extensions from these quotients to the excluded test modules permits
repeating the test on the kernel. Only labels occurring in the given module
need to satisfy the extension condition.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace TauCeti.LabelledCovers

universe t u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)
  {M N : ModuleCat.{v} R} [IsNoetherian R M] [IsArtinian R M]

/-- Prove a property of a finite-length module by removing one labelled simple
quotient at a time, starting from the zero modules. -/
theorem induction_simple_quotient (P : ModuleCat.{v} R → Prop)
    (hz : ∀ X, IsZero X → P X)
    (hs : ∀ (S : ShortComplex (ModuleCat.{v} R)), S.ShortExact →
      ∀ j, (S.X₃ ≅ D.L j) → P S.X₁ → P S.X₂) : P M := by
  suffices ∀ (X : Type v) [AddCommGroup X] [Module R X],
      IsFiniteLength R X → P (ModuleCat.of R X) from
    this M (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
  intro X _ _ h
  induction h with
  | of_subsingleton => exact hz _ (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
  | @of_simple_quotient X _ _ K _ _ ih =>
    obtain ⟨j, ⟨e⟩⟩ := D.complete (ModuleCat.of R (X ⧸ K))
    exact hs _ K.shortExact_quotientShortComplex j e ih

variable [HasExt.{t} (ModuleCat.{v} R)] {s : Set I}

/-- Detect support of a finite-length module by testing morphisms to modules
containing the excluded simples, assuming the relevant first extensions vanish. -/
theorem supportedOn_of_hom_eq_zero {C : I → ModuleCat.{v} R}
    (ι : ∀ i, D.L i ⟶ C i) [∀ i, Mono (ι i)]
    (hh : ∀ i, i ∉ s → ∀ f : M ⟶ C i, f = 0)
    (he : ∀ j ∈ s, (∃ f : D.P j ⟶ M, f ≠ 0) →
      ∀ i, i ∉ s → ∀ x : Ext.{t} (D.L j) (C i) 1, x = 0) :
    D.supportedOn s M := by
  revert hh he
  refine D.induction_simple_quotient (M := M) (fun X ↦
    (∀ i, i ∉ s → ∀ f : X ⟶ C i, f = 0) →
    (∀ j ∈ s, (∃ f : D.P j ⟶ X, f ≠ 0) →
      ∀ i, i ∉ s → ∀ x : Ext.{t} (D.L j) (C i) 1, x = 0) →
    D.supportedOn s X) (fun _ hz _ _ ↦ (D.supportedOn s).prop_of_isZero hz) ?_
  intro S hS j e ih hh he
  have := hS.epi_g
  have := hS.mono_f
  have hj : j ∈ s := by
    by_contra hn
    have h := zero_of_comp_mono (ι j) (hh j hn ((S.g ≫ e.hom) ≫ ι j))
    exact Simple.not_isZero _ (IsZero.of_epi_eq_zero _ h)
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

/-- Ext vanishing from the simple labels of a support bound suffices for
vanishing from any finite-length module with that bound, in every degree. -/
theorem ext_eq_zero_of_supportedOn {n : ℕ} (hM : D.supportedOn s M)
    (he : ∀ j ∈ s, ∀ x : Ext.{t} (D.L j) N n, x = 0) (x : Ext.{t} M N n) :
    x = 0 := by
  let Q := ObjectProperty.ofObj fun _ : Unit ↦ N
  have hfl : IsFiniteLength R M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  suffices D.supportedOn s M → Q.extLeftOrthogonal n M from
    ObjectProperty.extLeftOrthogonal_iff.mp (this hM) ⟨()⟩ x
  refine ModuleCat.prop_of_isFiniteLength M hfl
    (fun X ↦ D.supportedOn s X → Q.extLeftOrthogonal n X) ?_ ?_ ?_
  · intro X hz _
    rw [ObjectProperty.extLeftOrthogonal_iff]
    intro Y _ y
    have := subsingleton_ext_of_isZero_left.{t} hz Y n
    exact Subsingleton.elim _ _
  · intro X hX h
    rw [ObjectProperty.extLeftOrthogonal_iff]
    rintro _ ⟨_⟩ y
    obtain ⟨j, ⟨e⟩⟩ := D.complete (ModuleCat.of R X)
    have hj := (D.supportedOn_simple_iff s j).mp ((D.supportedOn s).prop_of_epi e.hom h)
    exact ext_eq_zero_of_iso e (he j hj) y
  intro S hS h₁ h₃ h
  have := hS.mono_f
  have := hS.epi_g
  exact (Q.isExtensionClosed_extLeftOrthogonal n).prop_X₂
    ((ExactStructure.abelian_conflation S).mpr hS)
    (h₁ ((D.supportedOn s).prop_of_mono S.f h)) (h₃ ((D.supportedOn s).prop_of_epi S.g h))

end TauCeti.LabelledCovers
