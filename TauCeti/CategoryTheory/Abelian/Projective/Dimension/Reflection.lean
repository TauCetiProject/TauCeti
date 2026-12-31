/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic

/-!
# Reflecting projective dimension bounds

A fully faithful exact functor need not send projectives to projectives. To reflect
projective dimension bounds it suffices to have enough objects whose images are left
orthogonal in positive degrees to the essential image. These objects are automatically
projective in the source.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  [HasExt.{w} D] (F : C ⥤ D) [F.Full] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For a fully faithful exact functor `F`, if `Ext¹(F X, F Y)` vanishes for every object
`Y` in the source category, then `X` is projective. -/
theorem projective_of_ext_one_obj_eq_zero {X : C}
    (h : ∀ Y : C, ∀ e : Ext.{w} (F.obj X) (F.obj Y) 1, e = 0) : Projective X where
  factors {E Z} f p _ := by
    have hs := (TauCeti.kernelSequence_shortExact p).map_of_exact F
    obtain ⟨s, he⟩ := (hs.mk₀_comp_extClass_eq_zero_iff (F.map f)).mp
      (h (Limits.kernel p) _)
    -- Expose the middle object of the mapped kernel sequence so preimage can infer E.
    change F.obj X ⟶ F.obj E at s
    refine ⟨F.preimage s, F.map_injective ?_⟩
    rw [F.map_comp, F.map_preimage]
    exact he

/-- A fully faithful exact functor reflects projective dimension bounds if each object
admits an epimorphism from an object whose image has vanishing positive Ext to every
object in the image. -/
theorem projectiveDimension_le_obj_of_exists_epi
    (h : ∀ X : C, ∃ (P : C) (p : P ⟶ X), Epi p ∧
      ∀ (Y : C) (n : ℕ), ∀ e : Ext.{w} (F.obj P) (F.obj Y) (n + 1), e = 0)
    (X : C) : projectiveDimension X ≤ projectiveDimension (F.obj X) := by
  refine projectiveDimension_le_projectiveDimension_iff.mpr fun n hn ↦ ?_
  cases n with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero, IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id, F.map_zero]
    exact ((hasProjectiveDimensionLT_zero_iff_isZero _).mp hn).eq_of_src _ _
  | succ n =>
    suffices ∀ X : C, (∀ Y : C, ∀ e : Ext.{w} (F.obj X) (F.obj Y) (n + 1), e = 0) →
        HasProjectiveDimensionLT X (n + 1) from
      this X fun _ e ↦ e.eq_zero_of_hasProjectiveDimensionLT (n + 1) le_rfl
    clear hn X
    induction n with
    | zero =>
      intro X hx
      exact projective_iff_hasProjectiveDimensionLT_one.mp (F.projective_of_ext_one_obj_eq_zero hx)
    | succ n ih =>
      intro X hx
      obtain ⟨P, p, hp, hP⟩ := h X
      have hs := TauCeti.kernelSequence_shortExact p
      have hproj : Projective P := F.projective_of_ext_one_obj_eq_zero fun Y ↦ hP Y 0
      refine (hs.hasProjectiveDimensionLT_X₃_iff n hproj).mpr (ih _ ?_)
      intro Y e
      obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ (hs.map_of_exact F) (F.obj Y)
        e (add_comm 1 (n + 1)) (hx Y _)
      have hz₀ : z = 0 := hP Y n z
      rw [← hz, hz₀, Ext.comp_zero]

end CategoryTheory.Functor
