/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.BaerSum
import TauCeti.Algebra.Homology.Ext.Efface

/-!
# Realizing Ext¹ by short exact sequences

In any abelian category, every class in `Ext¹(X, Y)` is represented by a short exact sequence
with end terms `Y` and `X`. No projective or injective objects are needed: a monomorphism out of
`Y` kills the class, and the middle term is obtained by pulling back its cokernel sequence.

A pair of maps on the endpoints of two short exact sequences extends to a map of
sequences exactly when it respects their extension classes. In particular, equal
extension classes give isomorphic sequences with the identity on both endpoints, and a short
exact sequence has zero extension class exactly when its epimorphism has a section, that is, when it
splits.

This uses `CategoryTheory.Abelian.Ext.exists_mono_comp_mk₀_eq_zero` to express a class as a
boundary, and `ShortComplex.ShortExact.extClass_pull` to identify the pullback class. In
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

/-- Every class in `Ext¹(X, Y)` is the class of a short exact sequence `0 ⟶ Y ⟶ E ⟶ X ⟶ 0`. -/
theorem _root_.CategoryTheory.Abelian.Ext.exists_extClass_eq {X Y : C} (α : Ext.{w} X Y 1) :
    ∃ (E : C) (i : Y ⟶ E) (p : E ⟶ X) (h : i ≫ p = 0)
      (hT : (ShortComplex.mk i p h).ShortExact), hT.extClass = α := by
  -- A monomorphism `f` out of `Y` kills `α`, so `α` is the pullback of the class of `coker f`.
  obtain ⟨Z, f, _, hf⟩ := Ext.exists_mono_comp_mk₀_eq_zero α
  have hS := cokernelSequence_shortExact f
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ X hS α hf (zero_add 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
  exact ⟨_, _, _, _, hS.pull a, (hS.extClass_pull a).trans hx⟩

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
  rw [← hS.mk₀_comp_extClass_eq_zero_iff (𝟙 S.X₃), Ext.mk₀_id_comp]

/-- A short exact sequence has zero extension class if and only if it has a splitting. In
particular, it splits if `Ext¹(X₃, X₁)` vanishes. -/
theorem extClass_eq_zero_iff_nonempty_splitting (hS : S.ShortExact) :
    hS.extClass = 0 ↔ Nonempty S.Splitting :=
  hS.extClass_eq_zero_iff_exists_section.trans
    ⟨fun ⟨s, hs⟩ ↦ ⟨.ofExactOfSection S hS.exact s hs hS.mono_f⟩, fun ⟨σ⟩ ↦ ⟨σ.s, σ.s_g⟩⟩

/-- A short exact sequence splits if the first extension group of its end terms vanishes. -/
theorem nonempty_splitting_of_ext_eq_zero (hS : S.ShortExact)
    (he : ∀ x : Ext.{w} S.X₃ S.X₁ 1, x = 0) : Nonempty S.Splitting :=
  hS.extClass_eq_zero_iff_nonempty_splitting.mp (he hS.extClass)

end CategoryTheory.ShortComplex.ShortExact
