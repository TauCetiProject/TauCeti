/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.CategoryTheory.Abelian.Subobject.JordanHolder
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Homology.Ext.Map.DegreeZero
import TauCeti.Algebra.Homology.Ext.Map.LongExactSeq
import TauCeti.Algebra.Homology.Ext.Map.Surjective
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Ext
import TauCeti.CategoryTheory.Filtration.FiniteFlag.Length

/-!
# Equivalence criterion for finite-length abelian categories

Let `F : C ⥤ D` be an exact functor between abelian categories in which every object has finite
length (equivalently, is both Noetherian and Artinian). Assume that `Ext²(S, T) = 0` for all
simple objects `S, T` of `C` (for instance, `C` has global dimension at most one), that every
simple object of `D` lies in the essential image of `F`, and that `F` induces bijections on `Hom`
and `Ext¹` between all pairs of simple objects of `C`. Then `F` is an equivalence of categories.

The proof extends the bijections on `Ext⁰` and `Ext¹` from simples to all finite-length objects
by induction along finite simple flags using the four lemma on the long exact sequences of `Ext`,
and lifts successive extensions in `D` to prove essential surjectivity.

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
  have hXflag := TauCeti.ExactStructure.hasFiniteFlag_simple_iff_length_ne_top.2 hX
  have hYflag := TauCeti.ExactStructure.hasFiniteFlag_simple_iff_length_ne_top.2 hY
  have hleft : ∀ ⦃T : C⦄, Simple T →
      TauCeti.BijectiveUpTo (fun n ↦ F.mapExtAddHom.{w, w'} X T n) 4 := fun T hT ↦
    hXflag.induction_on
      (fun hZ ↦ TauCeti.forall_bijective_iff_forall_bijectiveUpTo.1
        (fun n ↦
          have := TauCeti.subsingleton_ext_of_isZero_left.{w} hZ T n
          have := TauCeti.subsingleton_ext_of_isZero_left.{w'} (F.map_isZero hZ) (F.obj T) n
          Function.bijective_of_subsingleton' _) 4)
      (fun {S} hS ih hS₃ ↦ by
        have h₃₀ := (F.mapExtAddHom_zero_bijective_iff S.X₃ T).2 (hHom hS₃ hT)
        have h₃₁ := hExt₁ hS₃ hT
        have := hExt₂ hS₃ hT
        have ha : TauCeti.BijectiveUpTo (fun n ↦ F.mapExtAddHom.{w, w'} S.X₃ T n) 5 :=
          TauCeti.bijectiveUpTo_def.2 fun n ↦ match n with
            | 0 => ⟨fun _ ↦ h₃₀.1, fun _ ↦ h₃₀.2⟩
            | 1 => ⟨fun _ ↦ h₃₁.1, fun _ ↦ h₃₁.2⟩
            | 2 => ⟨fun _ ↦ Function.injective_of_subsingleton _, fun h ↦ absurd h (by decide)⟩
            | _ + 3 => ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
        exact (F.isHom_mapExtAddHom_extContravariantLongExactSeq
          ((TauCeti.ExactStructure.abelian_conflation S).1 hS) T).four_lemma_mid ha ih)
  have hXY : (TauCeti.ExactStructure.abelian C).hasFiniteFlag Simple Y ∧
      TauCeti.BijectiveUpTo (fun n ↦ F.mapExtAddHom.{w, w'} X Y n) 4 :=
    hYflag.induction_on
      (fun hZ ↦ ⟨ObjectProperty.prop_of_isZero _ hZ,
        TauCeti.forall_bijective_iff_forall_bijectiveUpTo.1
          (fun n ↦
            have := TauCeti.subsingleton_ext_of_isZero_right.{w} X hZ n
            have := TauCeti.subsingleton_ext_of_isZero_right.{w'} (F.obj X) (F.map_isZero hZ) n
            Function.bijective_of_subsingleton' _) 4⟩)
      (fun {S} hS ⟨hS₁, ih⟩ hS₃ ↦ by
        have hS₂ := ((TauCeti.ExactStructure.abelian C).isExtensionClosed_hasFiniteFlag Simple)
          |>.prop_X₂ hS hS₁ ((TauCeti.ExactStructure.abelian C).le_hasFiniteFlag Simple _ hS₃)
        have : Subsingleton (Ext.{w} X S.X₁ 2) :=
          subsingleton_of_forall_eq 0 (hXflag.ext_eq_zero hS₁ fun _ _ hS hT x ↦
            (hExt₂ hS hT).elim x 0)
        have ha : TauCeti.BijectiveUpTo (fun n ↦ F.mapExtAddHom.{w, w'} X S.X₁ n) 5 :=
          TauCeti.bijectiveUpTo_def.2 fun n ↦ match n with
            | 0 => ⟨fun _ ↦ ih.injective (by decide), fun _ ↦ ih.surjective (by decide)⟩
            | 1 => ⟨fun _ ↦ ih.injective (by decide), fun _ ↦ ih.surjective (by decide)⟩
            | 2 => ⟨fun _ ↦ Function.injective_of_subsingleton _, fun h ↦ absurd h (by decide)⟩
            | _ + 3 => ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
        exact ⟨hS₂, (F.isHom_mapExtAddHom_extCovariantLongExactSeq X
          ((TauCeti.ExactStructure.abelian_conflation S).1 hS)).four_lemma_mid ha (hleft hS₃)⟩)
  exact ⟨hXY.2.bijective (n := 0) (by decide), hXY.2.bijective (n := 1) (by decide)⟩

/-- Suppose every object of `C` has finite length, `F` induces bijections on `Hom` and `Ext¹`
between simple objects of `C`, `Ext²` vanishes between simple objects of `C`, and every simple
object of `D` lies in the essential image of `F`. Then every finite-length object of `D` lies in
the essential image of `F`. -/
theorem mem_essImage_of_length_ne_top (hC : ∀ X : C, length X ≠ ⊤)
    (hHom : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.map : (S ⟶ T) → (F.obj S ⟶ F.obj T)))
    (hExt₁ : ∀ ⦃S T : C⦄, Simple S → Simple T →
      Function.Bijective (F.mapExtAddHom.{w, w'} S T 1))
    (hExt₂ : ∀ ⦃S T : C⦄, Simple S → Simple T → Subsingleton (Ext.{w} S T 2))
    (hEss : ∀ ⦃Y : D⦄, Simple Y → F.essImage Y)
    {Y : D} (hY : length Y ≠ ⊤) : F.essImage Y :=
  (TauCeti.ExactStructure.hasFiniteFlag_simple_iff_length_ne_top.2 hY).induction_on
    (fun hZ ↦ ⟨0, ⟨(F.map_isZero (isZero_zero C)).iso hZ⟩⟩)
    (fun {S} hS ih hS₃ ↦ by
      obtain ⟨X₁, ⟨e₁⟩⟩ := ih
      obtain ⟨X₃, ⟨e₃⟩⟩ := hEss hS₃
      have hsurj :=
        (F.mapExtAddHom_zero_and_one_bijective_of_length_ne_top hHom hExt₁ hExt₂
          (hC X₃) (hC X₁)).2.2
      exact F.mem_essImage_of_shortExact
        ((TauCeti.ExactStructure.abelian_conflation S).1 hS) e₁ e₃ hsurj)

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
  have : F.Full := ⟨(hbij _ _).2⟩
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
