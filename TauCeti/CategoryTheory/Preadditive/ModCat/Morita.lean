/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Adjunction.Additive
public import TauCeti.CategoryTheory.Linear.LinearFunctor
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Assoc
public import TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Central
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
projectives. Let `C` and `D` share the morphism universe `v` and be essentially small in `v`.
An equivalence `e` of their module categories with values in the same universe `v` restricts to
their finitely generated projectives (`CategoryTheory.Equivalence.congrProj`), as these are the
projective finitely presentable modules. Conversely, an equivalence of finitely generated
projectives induces one of module categories in every module universe, with no smallness
assumption and for arbitrary morphism universes (`CategoryTheory.Equivalence.modCatOfProj`).
Hence, for such `C` and `D`, an equivalence `ModCat.{v} C ≌ ModCat.{v} D` exists if and only if
there is an equivalence `proj C ≌ proj D`, or equivalently one
`Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)`; such an equivalence then exists in every module
universe.

Invertible bimodules also give Morita equivalences: if a `(D, C)`-bimodule `P` and a
`(C, D)`-bimodule `Q` satisfy `Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`, then tensoring with
`P` is an equivalence `ModCat C ≌ ModCat D` whose inverse is tensoring with `Q`
(`TauCeti.ModCat.Bimod.tensorLeftEquivalence`). Its unit and counit come from the associativity
and unit isomorphisms of `TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Assoc`. Conversely, by
the Eilenberg–Watts theorem both functors of an equivalence `e` are tensoring with bimodules, and
these bimodules are mutually inverse because a bimodule is determined up to isomorphism by
tensoring with it. Together this is the Morita theorem `TauCeti.ModCat.morita_tfae`.

Over a ring `R`, the first three conditions have `R`-linear forms. Modules over an `R`-linear
category carry the `R`-linear structure induced by the source (`TauCeti.ModCat.linear`). Each
construction above is then `R`-linear when its input is: restriction along Yoneda into finitely
generated projectives, the restriction `congrProj` of an equivalence of module categories, and the
extension `modCatOfProj` of an equivalence of finitely generated projectives. So `R`-linear
equivalences of module categories, of finitely generated projectives, and of the idempotent
completions `Karoubi (Mat_ C)` exist together. When `R` is commutative, they also exist exactly
when there are invertible `R`-central bimodules (`TauCeti.ModCat.LinearBimod`): tensoring with an
`R`-central bimodule is `R`-linear, and the Eilenberg–Watts bimodules of an `R`-linear
equivalence are `R`-central (`TauCeti.CategoryTheory.Preadditive.ModCat.Bimod.Central`). This is
the `R`-linear Morita theorem `TauCeti.ModCat.linear_morita_tfae`.

## Main results

* `TauCeti.ModCat.nonempty_equivalence_iff_nonempty_projEquivalence`: for `C` and `D` with
  common morphism universe `v` and essentially small in `v`, `ModCat.{v} C ≌ ModCat.{v} D` if
  and only if `proj C ≌ proj D`.
* `TauCeti.ModCat.nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence`:
  `proj C ≌ proj D` if and only if `Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)`.
* `TauCeti.ModCat.nonempty_equivalence_univ_of_nonempty_equivalence`: for such `C` and `D`, an
  equivalence of module categories in the morphism universe `v` gives one in every module
  universe.
* `TauCeti.ModCat.Bimod.tensorLeftEquivalence`: invertible bimodules `P`, `Q` give the
  equivalence `ModCat C ≌ ModCat D` tensoring with `P`.
* `TauCeti.ModCat.nonempty_equivalence_iff_exists_invertible_bimod`: `ModCat.{v} C ≌ ModCat.{v} D`
  if and only if there are invertible bimodules `P : Bimod D C` and `Q : Bimod C D`.
* `TauCeti.ModCat.morita_tfae`: the **Morita theorem**, equating these four conditions.
* `TauCeti.ModCat.exists_linear_equivalence_iff_exists_linear_projEquivalence` and
  `TauCeti.ModCat.exists_linear_projEquivalence_iff_exists_linear_karoubiMatEquivalence`: the
  `R`-linear forms of the first two equivalences.
* `TauCeti.ModCat.Bimod.nonempty_tensor_eilenbergWatts_iso`: the Eilenberg–Watts bimodules of
  the two functors of an equivalence are mutually inverse.
* `TauCeti.ModCat.exists_linear_equivalence_iff_exists_invertible_linearBimod`: `ModCat.{v} C`
  and `ModCat.{v} D` are `R`-linearly equivalent if and only if there are invertible `R`-central
  bimodules.
* `TauCeti.ModCat.linear_morita_tfae`: the **`R`-linear Morita theorem**, equating the `R`-linear
  forms of the four conditions.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §1, pp. 10–12 and §3, p. 18
  (Freyd's version of Morita equivalence: for idempotent complete additive categories,
  equivalent additive functor categories force equivalent categories, since the finitely
  generated projectives are the representables).
* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §6, Theorem 6.1 and its
  Remark 2, pp. 24–25 (colimit-preserving functors are determined by their values on the
  representables), and pp. 26–29 (the tensor product over `C`, its unit isomorphism
  `F ⊗_C C(-, p) ≅ F(p)` and its associativity).
* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §11, pp. 50–52 (over a
  commutative ring `K`, the constructions of §6, among them the tensor product over a category and
  its natural equivalences, carry over to `K`-categories and `K`-functors).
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

open scoped TauCeti.ModCat in
/-- For an `R`-linear category `C`, restriction of modules along `projYoneda C` is `R`-linear, for
the structures on modules induced by `proj C` and by `C` (`TauCeti.ModCat.linear`). -/
instance modCatProjEquiv_functor_linear (R : Type*) [Ring R] [Linear R C] :
    (modCatProjEquiv.{w} C).functor.Linear R :=
  inferInstanceAs (((projYoneda C).op.additiveWhiskeringLeft AddCommGrpCat.{w}).Linear R)

end TauCeti.ModCat

namespace CategoryTheory.Equivalence

open TauCeti.ModCat

universe v₁ v₂ u₁ u₂

section congrProj

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- An equivalence of module categories over preadditive categories with common morphism
universe `v`, essentially small in `v`, with module values in `v`, restricts to an equivalence of
their finitely generated projectives. These are the projective finitely presentable modules, a
property preserved by every equivalence. -/
-- `@[expose]` is needed by `congrProj_functor_map_hom` and `congrProj_inverse_map_hom`: their
-- statements typecheck only because `congrProj_functor_obj_obj` and `congrProj_inverse_obj_obj`
-- hold by `rfl`, through the `ObjectProperty.lift` inside Mathlib's `congrFullSubcategory`.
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

open scoped TauCeti.ModCat in
/-- The restriction to finitely generated projectives of an `R`-linear equivalence of module
categories is `R`-linear. -/
instance congrProj_functor_linear (R : Type*) [Ring R] [Linear R C] [Linear R D]
    [EssentiallySmall.{v} C] [EssentiallySmall.{v} D]
    (e : TauCeti.ModCat.{v} C ≌ TauCeti.ModCat.{v} D) [e.functor.Linear R] :
    e.congrProj.functor.Linear R where
  map_smul f r := ObjectProperty.hom_ext _ (e.functor.map_smul r f.hom)

end congrProj

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- An equivalence between the finitely generated projectives of two preadditive categories
induces an equivalence of their module categories, in every module universe: both module
categories are equivalent to modules over the finitely generated projectives. -/
-- The functor `e.functor` is additive by `CategoryTheory.Functor.additive_of_isRightAdjoint`.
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

open scoped TauCeti.ModCat in
/-- An `R`-linear equivalence of finitely generated projectives induces an `R`-linear
equivalence of module categories, in every module universe. -/
instance modCatOfProj_functor_linear (R : Type*) [Ring R] [Linear R C] [Linear R D]
    (e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory) [e.functor.Linear R] :
    (e.modCatOfProj : TauCeti.ModCat.{w} C ≌ _).functor.Linear R :=
  inferInstanceAs (((modCatProjEquiv.{w} C).inverse ⋙ e.restrictModCat.inverse ⋙
    (modCatProjEquiv.{w} D).functor).Linear R)

end CategoryTheory.Equivalence

namespace TauCeti.ModCat

universe v₁ v₂ u₁ u₂

section

variable {C : Type u₁} [Category.{v} C] [Preadditive C] {D : Type u₂} [Category.{v} D]
  [Preadditive D]

/-- **Morita equivalence of preadditive categories.** Two preadditive categories with common
morphism universe `v`, essentially small in `v`, have equivalent module categories with values in
`v` if and only if their categories of finitely generated projective modules are equivalent. -/
theorem nonempty_equivalence_iff_nonempty_projEquivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] :
    Nonempty (ModCat.{v} C ≌ ModCat.{v} D) ↔
      Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) :=
  ⟨fun ⟨e⟩ ↦ ⟨e.congrProj⟩, fun ⟨e⟩ ↦ ⟨e.modCatOfProj⟩⟩

/-- Morita equivalence of essentially small preadditive categories transfers between module
universes: an equivalence of module categories in the morphism universe induces one in every
module universe. -/
theorem nonempty_equivalence_univ_of_nonempty_equivalence [EssentiallySmall.{v} C]
    [EssentiallySmall.{v} D] (h : Nonempty (ModCat.{v} C ≌ ModCat.{v} D)) :
    Nonempty (ModCat.{w} C ≌ ModCat.{w} D) :=
  let ⟨e⟩ := h
  ⟨e.congrProj.modCatOfProj⟩

open scoped TauCeti.ModCat in
/-- **`R`-linear Morita equivalence of preadditive categories.** Two `R`-linear categories with
common morphism universe `v`, essentially small in `v`, have `R`-linearly equivalent module
categories with values in `v` if and only if their categories of finitely generated projective
modules are `R`-linearly equivalent. Modules carry the `R`-linear structure induced by the source
(`TauCeti.ModCat.linear`). -/
theorem exists_linear_equivalence_iff_exists_linear_projEquivalence (R : Type*) [Ring R]
    [Linear R C] [Linear R D] [EssentiallySmall.{v} C] [EssentiallySmall.{v} D] :
    (∃ e : ModCat.{v} C ≌ ModCat.{v} D, e.functor.Linear R) ↔
      ∃ e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory, e.functor.Linear R :=
  ⟨fun ⟨e, _⟩ ↦ ⟨e.congrProj, inferInstance⟩, fun ⟨e, _⟩ ↦ ⟨e.modCatOfProj, inferInstance⟩⟩

end

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D]

/-- Two preadditive categories have equivalent categories of finitely generated projective
modules if and only if their idempotent completions of finite matrices are equivalent. -/
theorem nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence :
    Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory) ↔
      Nonempty (Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)) :=
  ⟨fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).trans (e.trans (karoubiMatEquivProj D).symm)⟩,
    fun ⟨e⟩ ↦ ⟨(karoubiMatEquivProj C).symm.trans (e.trans (karoubiMatEquivProj D))⟩⟩

open scoped TauCeti.ModCat in
/-- For `R`-linear categories, the categories of finitely generated projective modules are
`R`-linearly equivalent if and only if the idempotent completions of finite matrices are. -/
theorem exists_linear_projEquivalence_iff_exists_linear_karoubiMatEquivalence (R : Type*)
    [Ring R] [Linear R C] [Linear R D] :
    (∃ e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory, e.functor.Linear R) ↔
      ∃ e : Karoubi (Mat_ C) ≌ Karoubi (Mat_ D), e.functor.Linear R :=
  ((karoubiMatEquivProj C).exists_linear_congr R (karoubiMatEquivProj D)).symm

section Invertible

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [EssentiallySmall.{v} D]

/-- **Invertible bimodules give Morita equivalences.** If a `(D, C)`-bimodule `P` and a
`(C, D)`-bimodule `Q` satisfy `Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`, then tensoring with
`P` is an equivalence of module categories whose inverse is tensoring with `Q`. -/
noncomputable def Bimod.tensorLeftEquivalence (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) : ModCat.{v} C ≌ ModCat.{v} D :=
  CategoryTheory.Equivalence.mk (Bimod.tensorLeft P) (Bimod.tensorLeft Q)
    ((Bimod.tensorLeftRegularIso C).symm ≪≫ (Bimod.tensorLeftMapIso eQP).symm ≪≫
      Bimod.tensorLeftTensorIso Q P)
    ((Bimod.tensorLeftTensorIso P Q).symm ≪≫ Bimod.tensorLeftMapIso ePQ ≪≫
      Bimod.tensorLeftRegularIso D)

/-- The forward functor of the equivalence tensors with `P`. -/
@[simp]
theorem Bimod.tensorLeftEquivalence_functor (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) :
    (Bimod.tensorLeftEquivalence P Q eQP ePQ).functor = Bimod.tensorLeft P :=
  (rfl)

/-- The inverse functor of the equivalence tensors with `Q`. -/
@[simp]
theorem Bimod.tensorLeftEquivalence_inverse (P : Bimod.{v} D C) (Q : Bimod.{v} C D)
    (eQP : (Bimod.tensor.obj Q).obj P ≅ regularBimod C)
    (ePQ : (Bimod.tensor.obj P).obj Q ≅ regularBimod D) :
    (Bimod.tensorLeftEquivalence P Q eQP ePQ).inverse = Bimod.tensorLeft Q :=
  (rfl)

/-- **The Eilenberg–Watts bimodules of an equivalence are mutually inverse.** For an equivalence
`e : ModCat C ≌ ModCat D`, the bimodules `P = eilenbergWatts e.functor` and
`Q = eilenbergWatts e.inverse` satisfy `Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`. -/
theorem Bimod.nonempty_tensor_eilenbergWatts_iso (e : ModCat.{v} C ≌ ModCat.{v} D) :
    Nonempty ((Bimod.tensor.obj (Bimod.eilenbergWatts e.inverse)).obj
        (Bimod.eilenbergWatts e.functor) ≅ regularBimod C) ∧
      Nonempty ((Bimod.tensor.obj (Bimod.eilenbergWatts e.functor)).obj
        (Bimod.eilenbergWatts e.inverse) ≅ regularBimod D) := by
  -- Both functors of `e` are tensoring with their Eilenberg–Watts bimodules, and the
  -- composites of these bimodules are detected by tensoring.
  let eP := Bimod.tensorLeftEilenbergWattsIso e.functor
  let eQ := Bimod.tensorLeftEilenbergWattsIso e.inverse
  refine ⟨?_, ?_⟩
  · exact Bimod.nonempty_iso_iff_nonempty_tensorLeft_iso.2
      ⟨Bimod.tensorLeftTensorIso _ _ ≪≫ Functor.isoWhiskerRight eP _ ≪≫
        Functor.isoWhiskerLeft _ eQ ≪≫ e.unitIso.symm ≪≫ (Bimod.tensorLeftRegularIso C).symm⟩
  · exact Bimod.nonempty_iso_iff_nonempty_tensorLeft_iso.2
      ⟨Bimod.tensorLeftTensorIso _ _ ≪≫ Functor.isoWhiskerRight eQ _ ≪≫
        Functor.isoWhiskerLeft _ eP ≪≫ e.counitIso ≪≫ (Bimod.tensorLeftRegularIso D).symm⟩

/-- **Morita equivalence via invertible bimodules.** The module categories of `C` and `D` are
equivalent if and only if there are bimodules `P : Bimod D C` and `Q : Bimod C D` with
`Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`. -/
theorem nonempty_equivalence_iff_exists_invertible_bimod :
    Nonempty (ModCat.{v} C ≌ ModCat.{v} D) ↔
      ∃ (P : Bimod.{v} D C) (Q : Bimod.{v} C D),
        Nonempty ((Bimod.tensor.obj Q).obj P ≅ regularBimod C) ∧
          Nonempty ((Bimod.tensor.obj P).obj Q ≅ regularBimod D) :=
  ⟨fun ⟨e⟩ ↦ ⟨_, _, Bimod.nonempty_tensor_eilenbergWatts_iso e⟩,
    fun ⟨P, Q, ⟨eQP⟩, ⟨ePQ⟩⟩ ↦ ⟨Bimod.tensorLeftEquivalence P Q eQP ePQ⟩⟩

open scoped TauCeti.ModCat in
/-- **`R`-linear Morita equivalence via invertible `R`-central bimodules.** For `R`-linear
categories `C` and `D`, the module categories `ModCat C` and `ModCat D` are `R`-linearly
equivalent if and only if there are `R`-central bimodules `P : LinearBimod R D C` and
`Q : LinearBimod R C D` with `Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`. The tensor products are
formed in the underlying bimodules (`TauCeti.ModCat.LinearBimod.toBimod`), and the isomorphisms
are isomorphisms of underlying bimodules. The tensor products are again `R`-central
(`TauCeti.ModCat.Bimod.IsCentral.tensor`), so they underlie `R`-central bimodules
(`TauCeti.ModCat.Bimod.isCentral_iff_exists_toBimod_iso`), and `C(-, -)` underlies the regular
`R`-central bimodule (`TauCeti.ModCat.LinearBimod.toBimodLinearRegularBimodIso`); since `toBimod`
is fully faithful, the isomorphisms therefore come from isomorphisms of `R`-central bimodules.
Modules carry the `R`-linear structure induced by the source (`TauCeti.ModCat.linear`). -/
theorem exists_linear_equivalence_iff_exists_invertible_linearBimod (R : Type*) [CommRing R]
    [Linear R C] [Linear R D] :
    (∃ e : ModCat.{v} C ≌ ModCat.{v} D, e.functor.Linear R) ↔
      ∃ (P : LinearBimod.{v} R D C) (Q : LinearBimod.{v} R C D),
        Nonempty ((Bimod.tensor.obj (LinearBimod.toBimod.obj Q)).obj
            (LinearBimod.toBimod.obj P) ≅ regularBimod C) ∧
          Nonempty ((Bimod.tensor.obj (LinearBimod.toBimod.obj P)).obj
            (LinearBimod.toBimod.obj Q) ≅ regularBimod D) := by
  refine ⟨fun ⟨e, _⟩ ↦ ?_, fun ⟨P, Q, ⟨eQP⟩, ⟨ePQ⟩⟩ ↦
    ⟨Bimod.tensorLeftEquivalence _ _ eQP ePQ,
      by rw [Bimod.tensorLeftEquivalence_functor]; infer_instance⟩⟩
  -- The Eilenberg–Watts bimodules of the two `R`-linear functors of `e` are central, so they
  -- underlie `R`-central bimodules, and they are mutually inverse.
  have hP := Bimod.isCentral_eilenbergWatts (R := R) e.functor
  have hQ := Bimod.isCentral_eilenbergWatts (R := R) e.inverse
  obtain ⟨⟨eQP⟩, ⟨ePQ⟩⟩ := Bimod.nonempty_tensor_eilenbergWatts_iso e
  exact ⟨hP.lift, hQ.lift,
    ⟨(Bimod.tensor.mapIso hQ.toBimodLiftIso).app _ ≪≫
      (Bimod.tensor.obj _).mapIso hP.toBimodLiftIso ≪≫ eQP⟩,
    ⟨(Bimod.tensor.mapIso hP.toBimodLiftIso).app _ ≪≫
      (Bimod.tensor.obj _).mapIso hQ.toBimodLiftIso ≪≫ ePQ⟩⟩

end Invertible

/-- **The Morita theorem for preadditive categories.** For preadditive categories `C` and `D`
with common morphism universe `v`, essentially small in `v`, the following are equivalent:
1. their module categories `ModCat.{v} C` and `ModCat.{v} D` are equivalent;
2. their categories of finitely generated projective modules are equivalent;
3. the idempotent completions `Karoubi (Mat_ C)` and `Karoubi (Mat_ D)` are equivalent;
4. there are bimodules `P : Bimod D C` and `Q : Bimod C D` with `Q ⊗_D P ≅ C(-, -)` and
   `P ⊗_C Q ≅ D(-, -)`. -/
theorem morita_tfae (C : Type u₁) [Category.{v} C] [Preadditive C] [EssentiallySmall.{v} C]
    (D : Type u₂) [Category.{v} D] [Preadditive D] [EssentiallySmall.{v} D] :
    List.TFAE
      [Nonempty (ModCat.{v} C ≌ ModCat.{v} D),
        Nonempty ((proj C).FullSubcategory ≌ (proj D).FullSubcategory),
        Nonempty (Karoubi (Mat_ C) ≌ Karoubi (Mat_ D)),
        ∃ (P : Bimod.{v} D C) (Q : Bimod.{v} C D),
          Nonempty ((Bimod.tensor.obj Q).obj P ≅ regularBimod C) ∧
            Nonempty ((Bimod.tensor.obj P).obj Q ≅ regularBimod D)] := by
  tfae_have 1 ↔ 2 := nonempty_equivalence_iff_nonempty_projEquivalence
  tfae_have 2 ↔ 3 := nonempty_projEquivalence_iff_nonempty_karoubiMatEquivalence
  tfae_have 1 ↔ 4 := nonempty_equivalence_iff_exists_invertible_bimod
  tfae_finish

open scoped TauCeti.ModCat in
/-- **The `R`-linear Morita theorem for linear categories.** For `R`-linear categories `C` and `D`
over a commutative ring `R`, with common morphism universe `v` and essentially small in `v`, the
following are equivalent:
1. their module categories `ModCat.{v} C` and `ModCat.{v} D` are `R`-linearly equivalent;
2. their categories of finitely generated projective modules are `R`-linearly equivalent;
3. the idempotent completions `Karoubi (Mat_ C)` and `Karoubi (Mat_ D)` are `R`-linearly
   equivalent;
4. there are `R`-central bimodules `P : LinearBimod R D C` and `Q : LinearBimod R C D` with
   `Q ⊗_D P ≅ C(-, -)` and `P ⊗_C Q ≅ D(-, -)`.

Modules carry the `R`-linear structure induced by the source (`TauCeti.ModCat.linear`). -/
theorem linear_morita_tfae (R : Type*) [CommRing R] (C : Type u₁) [Category.{v} C]
    [Preadditive C] [Linear R C] [EssentiallySmall.{v} C] (D : Type u₂) [Category.{v} D]
    [Preadditive D] [Linear R D] [EssentiallySmall.{v} D] :
    List.TFAE
      [∃ e : ModCat.{v} C ≌ ModCat.{v} D, e.functor.Linear R,
        ∃ e : (proj C).FullSubcategory ≌ (proj D).FullSubcategory, e.functor.Linear R,
        ∃ e : Karoubi (Mat_ C) ≌ Karoubi (Mat_ D), e.functor.Linear R,
        ∃ (P : LinearBimod.{v} R D C) (Q : LinearBimod.{v} R C D),
          Nonempty ((Bimod.tensor.obj (LinearBimod.toBimod.obj Q)).obj
              (LinearBimod.toBimod.obj P) ≅ regularBimod C) ∧
            Nonempty ((Bimod.tensor.obj (LinearBimod.toBimod.obj P)).obj
              (LinearBimod.toBimod.obj Q) ≅ regularBimod D)] := by
  tfae_have 1 ↔ 2 := exists_linear_equivalence_iff_exists_linear_projEquivalence R
  tfae_have 2 ↔ 3 := exists_linear_projEquivalence_iff_exists_linear_karoubiMatEquivalence R
  tfae_have 1 ↔ 4 := exists_linear_equivalence_iff_exists_invertible_linearBimod R
  tfae_finish

end TauCeti.ModCat
