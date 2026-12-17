/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.CategoryTheory.Exact.Abelian

/-!
# Realizing Ext¹ by short exact sequences

Given a short exact sequence with projective middle term, every class in `Ext¹` out of
its final term is represented by a short exact sequence with the prescribed endpoints.
The middle term is obtained by pushing out the given presentation.

A pair of maps on the endpoints of two short exact sequences extends to a map of
sequences exactly when it respects their extension classes. In particular, equal
extension classes give isomorphic sequences with the identity on both endpoints, and a short
exact sequence has zero extension class exactly when its epimorphism has a section.

This uses `TauCeti.homBoundary_surjective` to express a class as a boundary,
and `ShortComplex.ShortExact.extClass_naturality` to identify the pushout class. In
particular, the result can turn extension classes with annihilation properties into
sequences with lifting properties.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Section 3.4.
-/

public section

namespace CategoryTheory.ShortComplex.ShortExact

open CategoryTheory.Abelian CategoryTheory.Limits TauCeti

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C}

/-- Every degree-one extension class out of the last term of a projective presentation
has a short exact representative with exactly the specified endpoints. -/
theorem exists_extClass_eq (hS : S.ShortExact) [Projective S.X₂]
    (Y : C) (α : Ext.{w} S.X₃ Y 1) :
    ∃ (E : C) (i : Y ⟶ E) (p : E ⟶ S.X₃) (h : i ≫ p = 0)
      (hT : (ShortComplex.mk i p h).ShortExact), hT.extClass = α := by
  obtain ⟨f, rfl⟩ := homBoundary_surjective ℤ hS Y α
  let sq := IsPushout.of_hasPushout S.f f
  have hT := shortExact_cobaseChange hS sq
  refine ⟨pushout S.f f, pushout.inr S.f f, cobaseChangeπ S sq, by simp, hT, ?_⟩
  let φ : S ⟶ ShortComplex.mk (pushout.inr S.f f) (cobaseChangeπ S sq) (by simp) :=
    ⟨f, pushout.inl S.f f, 𝟙 S.X₃, pushout.condition.symm, by simp⟩
  calc
    hT.extClass = hS.extClass.comp (Ext.mk₀ f) (add_zero 1) := by
      simpa only [φ, Ext.mk₀_id_comp] using (hS.extClass_naturality hT φ).symm
    _ = homBoundary ℤ hS Y f := (homBoundary_apply ℤ hS Y f).symm

/-- Maps on the endpoints extend to a morphism of short exact sequences if and only if
they respect the associated degree-one extension classes. -/
theorem exists_hom_iff_extClass_comp_eq {T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (a : S.X₁ ⟶ T.X₁) (c : S.X₃ ⟶ T.X₃) :
    (∃ φ : S ⟶ T, φ.τ₁ = a ∧ φ.τ₃ = c) ↔
      hS.extClass.comp (Ext.mk₀ a) (add_zero 1) =
        (Ext.mk₀ c).comp hT.extClass (zero_add 1) := by
  constructor
  · rintro ⟨φ, rfl, rfl⟩
    exact hS.extClass_naturality hT φ
  · intro h
    let := HasDerivedCategory.standard C
    have hδ : hS.singleδ ≫ ((DerivedCategory.singleFunctor C 0).map a)⟦(1 : ℤ)⟧' =
        (DerivedCategory.singleFunctor C 0).map c ≫ hT.singleδ := by
      simpa only [Ext.comp_hom, Ext.mk₀_hom, extClass_hom,
        CategoryTheory.ShiftedHom.comp_mk₀, CategoryTheory.ShiftedHom.mk₀_comp] using!
          congrArg Ext.hom h
    obtain ⟨b, hb₁, hb₂⟩ := Pretriangulated.complete_distinguished_triangle_morphism₂
      hS.singleTriangle hT.singleTriangle hS.singleTriangle_distinguished
      hT.singleTriangle_distinguished ((DerivedCategory.singleFunctor C 0).map a)
      ((DerivedCategory.singleFunctor C 0).map c) hδ
    let b₀ := (DerivedCategory.singleFunctor C 0).preimage b
    have hb₀ : (DerivedCategory.singleFunctor C 0).map b₀ = b :=
      Functor.map_preimage _ _
    refine ⟨⟨a, b₀, c, ?_, ?_⟩, rfl, rfl⟩
    · apply (DerivedCategory.singleFunctor C 0).map_injective
      simpa only [Functor.map_comp, hb₀, singleTriangle_mor₁] using hb₁.symm
    · apply (DerivedCategory.singleFunctor C 0).map_injective
      simpa only [Functor.map_comp, hb₀, singleTriangle_mor₂] using hb₂.symm

/-- Short exact sequences with the same end terms have equal extension classes precisely
when there is a morphism between them that fixes both end terms. -/
theorem exists_hom_iff_extClass_eq {X Y E F : C} {i : Y ⟶ E} {p : E ⟶ X}
    {j : Y ⟶ F} {q : F ⟶ X} {hip : i ≫ p = 0} {hjq : j ≫ q = 0}
    (hS : (ShortComplex.mk i p hip).ShortExact) (hT : (ShortComplex.mk j q hjq).ShortExact) :
    (∃ φ : ShortComplex.mk i p hip ⟶ ShortComplex.mk j q hjq, φ.τ₁ = 𝟙 Y ∧ φ.τ₃ = 𝟙 X) ↔
      hS.extClass = hT.extClass := by
  simpa only [Ext.comp_mk₀_id, Ext.mk₀_id_comp] using
    hS.exists_hom_iff_extClass_comp_eq hT (𝟙 Y) (𝟙 X)

/-- Isomorphisms on the endpoints extend to an isomorphism of short exact sequences if
and only if they respect the associated degree-one extension classes. -/
theorem exists_iso_iff_extClass_comp_eq {T : ShortComplex C}
    (hS : S.ShortExact) (hT : T.ShortExact) (a : S.X₁ ≅ T.X₁) (c : S.X₃ ≅ T.X₃) :
    (∃ e : S ≅ T, e.hom.τ₁ = a.hom ∧ e.hom.τ₃ = c.hom) ↔
      hS.extClass.comp (Ext.mk₀ a.hom) (add_zero 1) =
        (Ext.mk₀ c.hom).comp hT.extClass (zero_add 1) := by
  constructor
  · rintro ⟨e, h₁, h₃⟩
    exact (hS.exists_hom_iff_extClass_comp_eq hT a.hom c.hom).mp ⟨e.hom, h₁, h₃⟩
  · intro h
    obtain ⟨φ, h₁, h₃⟩ := (hS.exists_hom_iff_extClass_comp_eq hT a.hom c.hom).mpr h
    have : IsIso φ.τ₁ := h₁ ▸ inferInstance
    have : IsIso φ.τ₃ := h₃ ▸ inferInstance
    have : IsIso φ.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hS hT
    have : IsIso φ := ShortComplex.isIso_of_isIso φ
    exact ⟨asIso φ, h₁, h₃⟩

/-- A short exact sequence has zero extension class if and only if its epimorphism has a section,
that is, if and only if it splits. -/
theorem extClass_eq_zero_iff_exists_section (hS : S.ShortExact) :
    hS.extClass = 0 ↔ ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  constructor
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1)
      (by rw [Ext.mk₀_id_comp, h])
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective S.X₃ S.X₂).2 x₂
    rw [Ext.mk₀_comp_mk₀] at hx₂
    exact ⟨s, (Ext.mk₀_bijective S.X₃ S.X₃).1 hx₂⟩
  · rintro ⟨s, hs⟩
    calc hS.extClass = (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) :=
          (Ext.mk₀_id_comp hS.extClass).symm
      _ = ((Ext.mk₀ s).comp (Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass (zero_add 1) := by
          rw [Ext.mk₀_comp_mk₀, hs]
      _ = (Ext.mk₀ s).comp ((Ext.mk₀ S.g).comp hS.extClass (zero_add 1)) (zero_add 1) :=
          Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add 1)
      _ = 0 := by rw [hS.comp_extClass, Ext.comp_zero]

end CategoryTheory.ShortComplex.ShortExact
