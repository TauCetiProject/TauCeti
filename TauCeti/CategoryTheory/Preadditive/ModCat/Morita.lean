/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Presentable
public import TauCeti.CategoryTheory.Preadditive.ModCat.Restriction
import Mathlib.Algebra.Category.Grp.Biproducts
import TauCeti.CategoryTheory.Idempotents.AdditiveFunctor
import TauCeti.CategoryTheory.Idempotents.Karoubi

/-!
# Module categories and finitely generated projectives

Restriction of modules along the Yoneda embedding into finitely generated projectives is
an equivalence. Finitely generated projectives are obtained by
adjoining finite biproducts and splitting idempotents, and both completions leave the category
of additive functors to abelian groups invariant. The equivalence works in any module-value
universe, regardless of the size of the original category.

Consequently, Morita equivalence of preadditive categories is decided by finitely generated
projectives. An equivalence `e` of module categories over essentially small categories restricts
to their finitely generated projectives (`CategoryTheory.Equivalence.congrProj`), as these are
the projective finitely presentable modules. Conversely, an equivalence of finitely generated
projectives induces one of module categories in every universe
(`CategoryTheory.Equivalence.modCatOfProj`). Hence an equivalence `Mod C ≌ Mod D` exists if
and only if there is an equivalence `proj C ≌ proj D`, or equivalently one
`Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)`; such an equivalence then exists in every module
universe.

## Main results

* `TauCeti.ModCat.nonempty_equivalence_iff_nonempty_projEquivalence`: `Mod C ≌ Mod D` if and only
  if `proj C ≌ proj D`.
* `TauCeti.ModCat.nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence`:
  `proj C ≌ proj D` if and only if `Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)`.
* `TauCeti.ModCat.nonempty_equivalence_of_nonempty_equivalence`: an equivalence of module
  categories in the morphism universe gives one in every module universe.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18
  (Freyd's version of Morita equivalence: for idempotent complete additive categories,
  equivalent additive functor categories force equivalent categories, since the finitely
  generated projectives are the representables).
* D. Simson, *On pure global dimension of locally finitely presented Grothendieck categories*,
  Fund. Math. 96 (1977), proof of Theorem 5.6, p. 110.
-/

public section

open CategoryTheory Idempotents Limits

namespace TauCeti.ModCat

universe w v u

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- Restriction along Yoneda is an equivalence on contravariant additive functors to a
preadditive category with finite biproducts and split idempotents. -/
instance (E : Type*) [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    [IsIdempotentComplete E] : ((projYoneda C).op.additiveWhiskeringLeft E).IsEquivalence := by
  let F := (karoubiMatEquivProj C).functor
  let J := Mat_.embedding C ⋙ toKaroubi (Mat_ C) ⋙ F
  have : F.Additive := Functor.additive_of_preserves_binary_products F
  have : (J.op.additiveWhiskeringLeft E).IsEquivalence := by
    -- The opposite of a composite of functors is pointwise the composite of their opposites.
    change Functor.IsEquivalence
      (((Mat_.embedding C).op ⋙ (toKaroubi (Mat_ C)).op ⋙ F.op).additiveWhiskeringLeft E)
    rw [Functor.additiveWhiskeringLeft_comp, Functor.additiveWhiskeringLeft_comp]
    infer_instance
  exact Functor.isEquivalence_of_iso
    (NatIso.additiveWhiskeringLeft (E := E)
      (NatIso.op (embeddingCompKaroubiMatEquivProjIso C)).symm)

/-- Restriction of modules along `projYoneda C` is an equivalence in every value universe. -/
noncomputable def modCatProjEquiv : ModCat.{w} (proj C).FullSubcategory ≌ ModCat.{w} C :=
  ((projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w}).asEquivalence

/-- The forward functor of the equivalence is precomposition with the opposite of Yoneda. -/
@[simp]
theorem modCatProjEquiv_functor :
    (modCatProjEquiv.{w} C).functor = (projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w} :=
  (rfl)

end TauCeti.ModCat

namespace CategoryTheory.Equivalence

open TauCeti.ModCat

universe u₁ u₂

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- An equivalence of module categories over essentially small preadditive categories restricts
to an equivalence of their finitely generated projectives. These are the projective finitely
presentable modules, a property preserved by every equivalence. -/
@[expose] noncomputable def congrProj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) :
    (proj C).FullSubcategory ≌ (proj D).FullSubcategory :=
  e.congrFullSubcategory <| by
    ext F
    simp only [ObjectProperty.prop_inverseImage_iff, proj_iff_projective_and_isFinitelyPresentable,
      e.map_projective_iff, isCardinalPresentable_iff_of_isEquivalence]

/-- On objects, the restricted equivalence applies the module equivalence. -/
@[simp]
theorem congrProj_functor_obj_obj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) (P : (proj C).FullSubcategory) :
    (e.congrProj.functor.obj P).obj = e.functor.obj P.obj :=
  (rfl)

/-- On morphisms, the restricted equivalence applies the module equivalence. -/
@[simp]
theorem congrProj_functor_map_hom [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) {P Q : (proj C).FullSubcategory}
    (f : P ⟶ Q) : (e.congrProj.functor.map f).hom = e.functor.map f.hom :=
  (rfl)

/-- On objects, the inverse of the restricted equivalence applies the inverse module
equivalence. -/
@[simp]
theorem congrProj_inverse_obj_obj [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) (P : (proj D).FullSubcategory) :
    (e.congrProj.inverse.obj P).obj = e.inverse.obj P.obj :=
  (rfl)

/-- On morphisms, the inverse of the restricted equivalence applies the inverse module
equivalence. -/
@[simp]
theorem congrProj_inverse_map_hom [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) {P Q : (proj D).FullSubcategory}
    (f : P ⟶ Q) : (e.congrProj.inverse.map f).hom = e.inverse.map f.hom :=
  (rfl)

/-- Every equivalence of finitely generated projectives is additive, since these categories
have finite biproducts. -/
instance functor_additive_of_proj
    (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) : e.functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- An equivalence between the finitely generated projectives of two preadditive categories
induces an equivalence of their module categories, in every module universe: both module
categories are equivalent to modules over the finitely generated projectives. -/
noncomputable def modCatOfProj (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    TauCeti.ModCat.{w} C ≌ TauCeti.ModCat.{w} D :=
  (modCatProjEquiv.{w} C).symm.trans (e.restrictModCat.symm.trans (modCatProjEquiv.{w} D))

/-- The induced functor on modules extends a module to the finitely generated projectives,
transports it along `e`, and restricts it to representables. -/
theorem modCatOfProj_functor (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).functor = (modCatProjEquiv.{w} C).inverse ⋙
      e.restrictModCat.inverse ⋙ (modCatProjEquiv.{w} D).functor :=
  (rfl)

/-- The inverse functor on modules extends a module to the finitely generated projectives,
restricts it along `e`, and restricts it to representables. -/
theorem modCatOfProj_inverse (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).inverse = (modCatProjEquiv.{w} D).inverse ⋙
      e.restrictModCat.functor ⋙ (modCatProjEquiv.{w} C).functor :=
  (rfl)

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

universe u₁ u₂

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- **Morita equivalence of preadditive categories.** Two essentially small preadditive
categories have equivalent module categories if and only if their categories of finitely
generated projective modules are equivalent. -/
theorem nonempty_equivalence_iff_nonempty_projEquivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] :
    Nonempty (ModCat.{v} C ≌ ModCat.{v} D) ↔
      Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.congrProj⟩, fun ⟨e⟩ ↦ ⟨e.modCatOfProj⟩⟩

/-- Two preadditive categories have equivalent categories of finitely generated projective
modules if and only if their idempotent completions of finite matrices are equivalent. -/
theorem nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence :
    Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) ↔
      Nonempty (Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)) :=
  ⟨fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).trans (e.trans (karoubiMatEquivProj D).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).symm.trans (e.trans (karoubiMatEquivProj D))⟩⟩

/-- Morita equivalence of essentially small preadditive categories transfers between module
universes: an equivalence of module categories in the morphism universe induces one in every
module universe. -/
theorem nonempty_equivalence_of_nonempty_equivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] (h : Nonempty (ModCat.{v} C ≌ ModCat.{v} D)) :
    Nonempty (ModCat.{w} C ≌ ModCat.{w} D) :=
  let ⟨e⟩ := h
  ⟨e.congrProj.modCatOfProj⟩

end TauCeti.ModCat
