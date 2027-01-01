/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
import Mathlib.Algebra.FiveLemma
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.FiniteLength
import TauCeti.Algebra.Homology.Ext.Map.Surjective
import TauCeti.CategoryTheory.Abelian.Length

/-!
# Equivalence criterion for finite-length abelian categories

Let `F : C ⥤ D` be an exact functor between abelian categories in which every object has finite
length (equivalently, is both Noetherian and Artinian). Assume that `Ext²(S, T) = 0` for all
simple objects `S, T` of `C` (for instance, `C` has global dimension at most one), that every
simple object of `D` lies in the essential image of `F`, and that `F` induces bijections on `Hom`
and `Ext¹` between all pairs of simple objects of `C`. Then `F` is an equivalence of categories.

The proof extends the bijections on `Ext⁰` and `Ext¹` from simples to all finite-length objects
by induction using the five lemma on the long exact sequences of `Ext`, and lifts successive
extensions in `D` to prove essential surjectivity.

## References

* T. Bridgeland and M. van der Put, *Riemann–Hilbert for linear q-difference equations*,
  arXiv:2612.33045v1 (2026), Lemma 3.6.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits ZeroObject

universe u v u' v' w w'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Bijectivity of an exact functor on `Ext⁰(X, Y)` is equivalent to bijectivity on `Hom(X, Y)`. -/
theorem mapExtAddHom_zero_bijective_iff (X Y : C) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y 0) ↔
      Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  rw [mapExtAddHom_coe, Ext.mapExactFunctor₀,
    Ext.homEquiv₀.symm.bijective.of_comp_iff',
    Ext.homEquiv₀.bijective.of_comp_iff]

private lemma function_exact_zero_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {f : A →+ B} (hf : Function.Injective f) :
    Function.Exact (0 : PUnit.{1} →+ A) f := fun x ↦ by
  simp only [Set.mem_range, zero_apply, exists_const]
  exact ⟨fun hx ↦ (hf (hx.trans (map_zero f).symm)).symm, fun hx ↦ hx ▸ map_zero f⟩

private lemma mapExtAddHom_precomp_eq {X X' Y : C} {a b c : ℕ} (h : a + b = c)
    (α : Ext.{w} X' X a) :
    (F.mapExtAddHom.{w, w'} X' Y c).comp (α.precomp Y h) =
      ((α.mapExactFunctor F).precomp (F.obj Y) h).comp (F.mapExtAddHom.{w, w'} X Y b) := by
  ext β
  simp only [AddMonoidHom.comp_apply, mapExtAddHom_apply, Ext.bilinearComp_apply_apply,
    Ext.mapExactFunctor_comp]

private lemma mapExtAddHom_postcomp_eq {X Y Y' : C} {a b c : ℕ} (h : a + b = c)
    (β : Ext.{w} Y Y' b) :
    (F.mapExtAddHom.{w, w'} X Y' c).comp (β.postcomp X h) =
      ((β.mapExactFunctor F).postcomp (F.obj X) h).comp (F.mapExtAddHom.{w, w'} X Y a) := by
  ext α
  exact Ext.mapExactFunctor_comp F α β h

/-- Bijectivity on `Ext⁰(-, Y)` passes from the outer terms of a short exact sequence to the
middle term when the functor is injective on `Ext¹(S.X₃, Y)`. -/
theorem mapExtAddHom_zero_bijective_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C)
    (h₃₀ : Function.Bijective (F.mapExtAddHom.{w, w'} S.X₃ Y 0))
    (h₁₀ : Function.Bijective (F.mapExtAddHom.{w, w'} S.X₁ Y 0))
    (h₃₁ : Function.Injective (F.mapExtAddHom.{w, w'} S.X₃ Y 1)) :
    Function.Bijective (F.mapExtAddHom.{w, w'} S.X₂ Y 0) := by
  have := hS.epi_g
  have := (hS.map_of_exact F).epi_g
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (0 : PUnit.{1} →+ _) ((Ext.mk₀ S.g).precomp Y (zero_add 0))
    ((Ext.mk₀ S.f).precomp Y (zero_add 0)) (hS.extClass.precomp Y (add_zero 1))
    (0 : PUnit.{1} →+ _) ((Ext.mk₀ (F.map S.g)).precomp (F.obj Y) (zero_add 0))
    ((Ext.mk₀ (F.map S.f)).precomp (F.obj Y) (zero_add 0))
    ((hS.map_of_exact F).extClass.precomp (F.obj Y) (add_zero 1))
    (0 : PUnit.{1} →+ PUnit.{1}) (F.mapExtAddHom S.X₃ Y 0) (F.mapExtAddHom S.X₂ Y 0)
    (F.mapExtAddHom S.X₁ Y 0) (F.mapExtAddHom S.X₃ Y 1)
    (by ext; simp)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (zero_add 0) (Ext.mk₀ S.g)).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (zero_add 0) (Ext.mk₀ S.f)).symm)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (add_zero 1) hS.extClass).symm)
    (function_exact_zero_of_injective (Ext.precomp_mk₀_injective_of_epi Y S.g))
    ((ShortComplex.ab_exact_iff_function_exact _).1 (Ext.contravariant_sequence_exact₂' hS Y 0))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' hS Y 0 1 (add_zero 1)))
    (function_exact_zero_of_injective (Ext.precomp_mk₀_injective_of_epi (F.obj Y) (F.map S.g)))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₂' (hS.map_of_exact F) (F.obj Y) 0))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' (hS.map_of_exact F) (F.obj Y) 0 1 (add_zero 1)))
    (fun _ ↦ ⟨0, rfl⟩) h₃₀ h₁₀ h₃₁

/-- Bijectivity on `Ext¹(-, Y)` passes from the outer terms of a short exact sequence to the
middle term when the functor is surjective on `Ext⁰(S.X₁, Y)` and injective on `Ext²(S.X₃, Y)`. -/
theorem mapExtAddHom_one_bijective_of_shortExact_left {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C)
    (h₁₀ : Function.Surjective (F.mapExtAddHom.{w, w'} S.X₁ Y 0))
    (h₃₁ : Function.Bijective (F.mapExtAddHom.{w, w'} S.X₃ Y 1))
    (h₁₁ : Function.Bijective (F.mapExtAddHom.{w, w'} S.X₁ Y 1))
    (h₃₂ : Function.Injective (F.mapExtAddHom.{w, w'} S.X₃ Y 2)) :
    Function.Bijective (F.mapExtAddHom.{w, w'} S.X₂ Y 1) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (hS.extClass.precomp Y (add_zero 1)) ((Ext.mk₀ S.g).precomp Y (zero_add 1))
    ((Ext.mk₀ S.f).precomp Y (zero_add 1)) (hS.extClass.precomp Y (rfl : 1 + 1 = 2))
    ((hS.map_of_exact F).extClass.precomp (F.obj Y) (add_zero 1))
    ((Ext.mk₀ (F.map S.g)).precomp (F.obj Y) (zero_add 1))
    ((Ext.mk₀ (F.map S.f)).precomp (F.obj Y) (zero_add 1))
    ((hS.map_of_exact F).extClass.precomp (F.obj Y) (rfl : 1 + 1 = 2))
    (F.mapExtAddHom S.X₁ Y 0) (F.mapExtAddHom S.X₃ Y 1) (F.mapExtAddHom S.X₂ Y 1)
    (F.mapExtAddHom S.X₁ Y 1) (F.mapExtAddHom S.X₃ Y 2)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (add_zero 1) hS.extClass).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (zero_add 1) (Ext.mk₀ S.g)).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (zero_add 1) (Ext.mk₀ S.f)).symm)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_precomp_eq (Y := Y) (rfl : 1 + 1 = 2) hS.extClass).symm)
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₃' hS Y 0 1 (add_zero 1)))
    ((ShortComplex.ab_exact_iff_function_exact _).1 (Ext.contravariant_sequence_exact₂' hS Y 1))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' hS Y 1 2 rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₃' (hS.map_of_exact F) (F.obj Y) 0 1 (add_zero 1)))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₂' (hS.map_of_exact F) (F.obj Y) 1))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' (hS.map_of_exact F) (F.obj Y) 1 2 rfl))
    h₁₀ h₃₁ h₁₁ h₃₂

/-- Bijectivity on `Ext⁰(X, -)` passes from the outer terms of a short exact sequence to the
middle term when the functor is injective on `Ext¹(X, S.X₁)`. -/
theorem mapExtAddHom_zero_bijective_of_shortExact_right (X : C) {S : ShortComplex C}
    (hS : S.ShortExact)
    (h₁₀ : Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₁ 0))
    (h₃₀ : Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₃ 0))
    (h₁₁ : Function.Injective (F.mapExtAddHom.{w, w'} X S.X₁ 1)) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₂ 0) := by
  have := hS.mono_f
  have := (hS.map_of_exact F).mono_f
  exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (0 : PUnit.{1} →+ _) ((Ext.mk₀ S.f).postcomp X (add_zero 0))
    ((Ext.mk₀ S.g).postcomp X (add_zero 0)) (hS.extClass.postcomp X (zero_add 1))
    (0 : PUnit.{1} →+ _) ((Ext.mk₀ (F.map S.f)).postcomp (F.obj X) (add_zero 0))
    ((Ext.mk₀ (F.map S.g)).postcomp (F.obj X) (add_zero 0))
    ((hS.map_of_exact F).extClass.postcomp (F.obj X) (zero_add 1))
    (0 : PUnit.{1} →+ PUnit.{1}) (F.mapExtAddHom X S.X₁ 0) (F.mapExtAddHom X S.X₂ 0)
    (F.mapExtAddHom X S.X₃ 0) (F.mapExtAddHom X S.X₁ 1)
    (by ext; simp)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_postcomp_eq (X := X) (add_zero 0) (Ext.mk₀ S.f)).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_postcomp_eq (X := X) (add_zero 0) (Ext.mk₀ S.g)).symm)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_postcomp_eq (X := X) (zero_add 1) hS.extClass).symm)
    (function_exact_zero_of_injective (Ext.postcomp_mk₀_injective_of_mono X S.f))
    ((ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₂' X hS 0))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' X hS 0 1 (zero_add 1)))
    (function_exact_zero_of_injective (Ext.postcomp_mk₀_injective_of_mono (F.obj X) (F.map S.f)))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₂' (F.obj X) (hS.map_of_exact F) 0))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' (F.obj X) (hS.map_of_exact F) 0 1 (zero_add 1)))
    (fun _ ↦ ⟨0, rfl⟩) h₁₀ h₃₀ h₁₁

/-- Bijectivity on `Ext¹(X, -)` passes from the outer terms of a short exact sequence to the
middle term when the functor is surjective on `Ext⁰(X, S.X₃)` and injective on `Ext²(X, S.X₁)`. -/
theorem mapExtAddHom_one_bijective_of_shortExact_right (X : C) {S : ShortComplex C}
    (hS : S.ShortExact)
    (h₃₀ : Function.Surjective (F.mapExtAddHom.{w, w'} X S.X₃ 0))
    (h₁₁ : Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₁ 1))
    (h₃₁ : Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₃ 1))
    (h₁₂ : Function.Injective (F.mapExtAddHom.{w, w'} X S.X₁ 2)) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X S.X₂ 1) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (hS.extClass.postcomp X (zero_add 1)) ((Ext.mk₀ S.f).postcomp X (add_zero 1))
    ((Ext.mk₀ S.g).postcomp X (add_zero 1)) (hS.extClass.postcomp X (rfl : 1 + 1 = 2))
    ((hS.map_of_exact F).extClass.postcomp (F.obj X) (zero_add 1))
    ((Ext.mk₀ (F.map S.f)).postcomp (F.obj X) (add_zero 1))
    ((Ext.mk₀ (F.map S.g)).postcomp (F.obj X) (add_zero 1))
    ((hS.map_of_exact F).extClass.postcomp (F.obj X) (rfl : 1 + 1 = 2))
    (F.mapExtAddHom X S.X₃ 0) (F.mapExtAddHom X S.X₁ 1) (F.mapExtAddHom X S.X₂ 1)
    (F.mapExtAddHom X S.X₃ 1) (F.mapExtAddHom X S.X₁ 2)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_postcomp_eq (X := X) (zero_add 1) hS.extClass).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_postcomp_eq (X := X) (add_zero 1) (Ext.mk₀ S.f)).symm)
    (by simpa [Ext.mapExactFunctor_mk₀] using
      (F.mapExtAddHom_postcomp_eq (X := X) (add_zero 1) (Ext.mk₀ S.g)).symm)
    (by simpa [Ext.mapExactFunctor_extClass] using
      (F.mapExtAddHom_postcomp_eq (X := X) (rfl : 1 + 1 = 2) hS.extClass).symm)
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₁' X hS 0 1 (zero_add 1)))
    ((ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₂' X hS 1))
    ((ShortComplex.ab_exact_iff_function_exact _).1 (Ext.covariant_sequence_exact₃' X hS 1 2 rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₁' (F.obj X) (hS.map_of_exact F) 0 1 (zero_add 1)))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₂' (F.obj X) (hS.map_of_exact F) 1))
    ((ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' (F.obj X) (hS.map_of_exact F) 1 2 rfl))
    h₃₀ h₁₁ h₃₁ h₁₂

/-- If an exact functor induces bijections on `Hom` and `Ext¹` between simple objects of `C`, and
`Ext²` vanishes between simple objects of `C`, then it induces bijections on `Ext⁰` and `Ext¹`
between all pairs of finite-length objects of `C`. -/
theorem mapExtAddHom_zero_and_one_bijective_of_length_ne_top
    (hHom : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.map : (S ⟶ T) → (F.obj S ⟶ F.obj T)))
    (hExt₁ : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} S T 1))
    (hExt₂ : ∀ ⦃S T : C⦄, Simple S → Simple T → Subsingleton (Ext.{w} S T 2))
    {X Y : C} (hX : length X ≠ ⊤) (hY : length Y ≠ ⊤) :
    Function.Bijective (F.mapExtAddHom.{w, w'} X Y 0) ∧
      Function.Bijective (F.mapExtAddHom.{w, w'} X Y 1) := by
  have hleft : ∀ ⦃T : C⦄, Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} X T 0) ∧
        Function.Bijective (F.mapExtAddHom.{w, w'} X T 1) := fun T hT ↦
    induction_of_length_ne_top
      (fun Z hZ ↦
        ⟨have := TauCeti.subsingleton_ext_of_isZero_left.{w} hZ T 0
         have := TauCeti.subsingleton_ext_of_isZero_left.{w'} (F.map_isZero hZ) (F.obj T) 0
         ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
         have := TauCeti.subsingleton_ext_of_isZero_left.{w} hZ T 1
         have := TauCeti.subsingleton_ext_of_isZero_left.{w'} (F.map_isZero hZ) (F.obj T) 1
         ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩)
      (fun S hS _ ih hS₃ ↦ by
        have h₃₀ := (F.mapExtAddHom_zero_bijective_iff S.X₃ T).2 (hHom hS₃ hT)
        have h₃₁ := hExt₁ hS₃ hT
        have := hExt₂ hS₃ hT
        exact ⟨F.mapExtAddHom_zero_bijective_of_shortExact_left hS T h₃₀ ih.1 h₃₁.1,
          F.mapExtAddHom_one_bijective_of_shortExact_left hS T ih.1.2 h₃₁ ih.2
            (Function.injective_of_subsingleton _)⟩)
      hX
  exact induction_of_length_ne_top
    (fun Z hZ ↦
      ⟨have := TauCeti.subsingleton_ext_of_isZero_right.{w} X hZ 0
       have := TauCeti.subsingleton_ext_of_isZero_right.{w'} (F.obj X) (F.map_isZero hZ) 0
       ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
       have := TauCeti.subsingleton_ext_of_isZero_right.{w} X hZ 1
       have := TauCeti.subsingleton_ext_of_isZero_right.{w'} (F.obj X) (F.map_isZero hZ) 1
       ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩)
    (fun S hS hS₁ ih hS₃ ↦ by
      have h₃ := hleft hS₃
      have := Ext.subsingleton_of_length_ne_top hExt₂ hX hS₁
      exact ⟨F.mapExtAddHom_zero_bijective_of_shortExact_right X hS ih.1 h₃.1 ih.2.1,
        F.mapExtAddHom_one_bijective_of_shortExact_right X hS h₃.1.2 ih.2 h₃.2
          (Function.injective_of_subsingleton _)⟩)
    hY

/-- The essential image of an exact functor is closed under extensions whose source map on `Ext¹`
is surjective. -/
theorem mem_essImage_of_shortExact {S : ShortComplex D} (hS : S.ShortExact) {X₁ X₃ : C}
    (e₁ : F.obj X₁ ≅ S.X₁) (e₃ : F.obj X₃ ≅ S.X₃)
    (hsurj : Function.Surjective (F.mapExtAddHom.{w, w'} X₃ X₁ 1)) :
    F.essImage S.X₂ := by
  let T : ShortComplex D := ShortComplex.mk (e₁.hom ≫ S.f) (S.g ≫ e₃.inv) (by simp)
  have hT : T.ShortExact :=
    ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁.symm (Iso.refl S.X₂) e₃.symm
      (by simp [T]) (by simp [T])) hS
  obtain ⟨E₀, _, _, _, _, e, _, _⟩ :=
    F.exists_shortExact_map_of_mapExt_one_surjective X₃ X₁ hsurj _ _ _ hT
  exact ⟨E₀, ⟨e⟩⟩

/-- Under the simple-object hypotheses, every finite-length object of `D` lies in the essential
image of `F`. -/
theorem mem_essImage_of_length_ne_top (hC : ∀ X : C, length X ≠ ⊤)
    (hHom : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.map : (S ⟶ T) → (F.obj S ⟶ F.obj T)))
    (hExt₁ : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} S T 1))
    (hExt₂ : ∀ ⦃S T : C⦄, Simple S → Simple T → Subsingleton (Ext.{w} S T 2))
    (hEss : ∀ ⦃Y : D⦄, Simple Y → F.essImage Y)
    {Y : D} (hY : length Y ≠ ⊤) : F.essImage Y :=
  induction_of_length_ne_top
    (fun Z hZ ↦ ⟨0, ⟨(F.map_isZero (isZero_zero C)).iso hZ⟩⟩)
    (fun S hS _ ih hS₃ ↦ by
      obtain ⟨X₁, ⟨e₁⟩⟩ := ih
      obtain ⟨X₃, ⟨e₃⟩⟩ := hEss hS₃
      have hsurj :=
        (F.mapExtAddHom_zero_and_one_bijective_of_length_ne_top hHom hExt₁ hExt₂
          (hC X₃) (hC X₁)).2.2
      exact F.mem_essImage_of_shortExact hS e₁ e₃ hsurj)
    hY

/-- **Equivalence criterion for finite-length abelian categories.** Let `F : C ⥤ D` be an exact
functor between abelian categories whose objects all have finite length. If `Ext²(S, T) = 0` for
all simple objects `S, T` of `C`, every simple object of `D` lies in the essential image of `F`,
and `F` induces bijections on `Hom` and `Ext¹` between all pairs of simple objects of `C`, then
`F` is an equivalence of categories. -/
theorem isEquivalence_of_bijective_mapExt_simple
    (hC : ∀ X : C, length X ≠ ⊤) (hD : ∀ Y : D, length Y ≠ ⊤)
    (hExt₂ : ∀ ⦃S T : C⦄, Simple S → Simple T → Subsingleton (Ext.{w} S T 2))
    (hHom : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.map : (S ⟶ T) → (F.obj S ⟶ F.obj T)))
    (hExt₁ : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} S T 1))
    (hEss : ∀ ⦃Y : D⦄, Simple Y → F.essImage Y) : F.IsEquivalence := by
  have hbij (X Y : C) : Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
    (F.mapExtAddHom_zero_bijective_iff X Y).1
      (F.mapExtAddHom_zero_and_one_bijective_of_length_ne_top hHom hExt₁ hExt₂ (hC X) (hC Y)).1
  have : F.Full := ⟨fun f ↦ ⟨((hbij _ _).2 f).choose, ((hbij _ _).2 f).choose_spec⟩⟩
  have : F.Faithful := ⟨fun h ↦ (hbij _ _).1 h⟩
  have : F.EssSurj := ⟨fun Y ↦ F.mem_essImage_of_length_ne_top hC hHom hExt₁ hExt₂ hEss (hD Y)⟩
  exact {}

/-- **Equivalence criterion for Noetherian and Artinian abelian categories of global dimension at
most one.** Specialization of `isEquivalence_of_bijective_mapExt_simple` to the global-dimension
bound and the Noetherian–Artinian characterization of finite length. -/
theorem isEquivalence_of_globalDimension_le_one
    [∀ X : C, IsNoetherianObject X] [∀ X : C, IsArtinianObject X]
    [∀ Y : D, IsNoetherianObject Y] [∀ Y : D, IsArtinianObject Y]
    (hgd : Abelian.globalDimension C ≤ 1)
    (hHom : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.map : (S ⟶ T) → (F.obj S ⟶ F.obj T)))
    (hExt₁ : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} S T 1))
    (hEss : ∀ ⦃Y : D⦄, Simple Y → F.essImage Y) : F.IsEquivalence :=
  F.isEquivalence_of_bijective_mapExt_simple
    (fun _ ↦ length_ne_top_of_isNoetherianObject_isArtinianObject)
    (fun _ ↦ length_ne_top_of_isNoetherianObject_isArtinianObject)
    (fun S T _ _ ↦ by
      have := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE C 1).1 hgd S
      exact HasProjectiveDimensionLT.subsingleton S 2 2 le_rfl T)
    hHom hExt₁ hEss

end CategoryTheory.Functor
