/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.QConstruction.Extension.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Fiber

/-!
# The fibres of Quillen's category of extensions

Let `E` be an exact category and `ExtQ(E) ⥤ Q(E)` the functor which sends a conflation to its
quotient term. This file describes the fibre of this functor over an object `Z`. Its objects are
the conflations `A ↣ B ↠ Z`, and its morphisms are the isomorphisms of the middle terms over `Z`,
which induce isomorphisms of the kernels. So the fibre is a groupoid. The fibre over the zero object
is equivalent to the groupoid of isomorphisms of the exact category, by sending `A` to `A = A ↠ 0`.

These are the fibres to which Quillen's Theorem B is applied, after localization, in the comparison
of the Q-construction with the group completion of the groupoid of isomorphisms.

## Main definitions

* `TauCeti.ExactStructure.ExtQ.fiberMk`: the object of the fibre over `Z` given by a conflation
  `A ↣ B ↠ Z`.
* `TauCeti.ExactStructure.ExtQ.fiberHomEquiv`: morphisms of the fibre over `Z` are the isomorphisms
  of middle terms over `Z`.
* `TauCeti.ExactStructure.ExtQ.ofCore`: the functor `A ↦ (A = A ↠ 0)`.
* `TauCeti.ExactStructure.ExtQ.coreEquivalenceFiberZero`: the fibre over zero is the groupoid of
  isomorphisms.

## Main results

* `TauCeti.ExactStructure.ExtQ.quotient_map_eq_ofIso_hom_iff`: the morphisms over an isomorphism of
  quotient terms.
* `TauCeti.ExactStructure.ExtQ.isIso_quotient_map_iff`: the quotient functor detects isomorphisms,
  so that its fibres are groupoids.

## References

* Daniel Grayson, *Higher algebraic K-theory: II (after Daniel Quillen)*, in *Algebraic K-theory
  (Evanston 1976)*, Lecture Notes in Mathematics **551** (1976), 217--240.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter IV,
  Definition 7.3 and the discussion of its fibres `E_C` in 7.4.
-/

public section

open CategoryTheory Limits Functor

universe v u

namespace TauCeti.ExactStructure.ExtQ

open QConstruction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  {E : ExactStructure C} {S T : E.ExtQ}

/-! ### Morphisms over isomorphisms -/

/-- A morphism of `ExtQ(E)` lies over the isomorphism `e` of quotient terms exactly when its map of
middle terms is an isomorphism compatible with `e`. -/
theorem quotient_map_eq_ofIso_hom_iff (h : S ⟶ T) (e : S.X₃ ≅ T.X₃) :
    (quotient E).map h = (ofIso e).hom ↔
      IsIso h.middleMap ∧ h.middleMap ≫ T.g = S.g ≫ e.hom := by
  have he : (ofIso e).hom ≫ ofDeflation T.g T.isDeflation_g =
      homMk (T.g ≫ e.inv) (E.isDeflation_comp _ _ T.isDeflation_g (E.isDeflation_of_isIso _))
        (𝟙 T.X₂) (E.isInflation_id _) := by
    rw [← ofDeflation_inv, ← ofDeflation_comp, homMk_id_right]
  rw [quotient_map_eq_iff, he, homMk_eq_homMk_iff]
  constructor
  · rintro ⟨e', h₁, h₂⟩
    have hm : h.middleMap = e'.inv := e'.hom_comp_eq_id.1 h₂
    exact ⟨hm ▸ inferInstance, by rw [hm, e'.inv_comp_eq, reassoc_of% h₁]; simp⟩
  · rintro ⟨_, w⟩
    exact ⟨(asIso h.middleMap).symm, by simp [reassoc_of% w], by simp⟩

/-- The quotient functor sends the isomorphism given by isomorphisms of the middle and of the
quotient terms to the latter. -/
@[simp]
theorem quotient_map_isoOfMiddle_hom (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) :
    (quotient E).map (isoOfMiddle e₂ e₃ w).hom = (ofIso e₃).hom :=
  (quotient_map_eq_ofIso_hom_iff _ _).2
    (by rw [isoOfMiddle_hom_middleMap]; exact ⟨inferInstance, w⟩)

@[simp]
theorem quotient_map_isoOfMiddle_inv (e₂ : S.X₂ ≅ T.X₂) (e₃ : S.X₃ ≅ T.X₃)
    (w : e₂.hom ≫ T.g = S.g ≫ e₃.hom) :
    (quotient E).map (isoOfMiddle e₂ e₃ w).inv = (ofIso e₃).inv :=
  congrArg Iso.inv (Iso.ext (quotient_map_isoOfMiddle_hom e₂ e₃ w) :
    (quotient E).mapIso (isoOfMiddle e₂ e₃ w) = ofIso e₃)

/-- A morphism of `ExtQ(E)` is invertible exactly when its image in `Q(E)` is. -/
@[simp]
theorem isIso_quotient_map_iff (h : S ⟶ T) : IsIso ((quotient E).map h) ↔ IsIso h := by
  refine ⟨fun hh ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨e, he⟩ := (isIso_iff_exists_iso _).1 hh
  obtain ⟨_, w⟩ := (quotient_map_eq_ofIso_hom_iff h e).1 he
  have : h = (isoOfMiddle (asIso h.middleMap) e w).hom :=
    hom_ext (isoOfMiddle_hom_middleMap (asIso h.middleMap) e w).symm
  exact this ▸ inferInstance

instance : (quotient E).ReflectsIsomorphisms where
  reflects h _ := (isIso_quotient_map_iff h).1 inferInstance

/-! ### The fibre over an object -/

section Fiber

variable {A B A' B' Z : C} {i : A ⟶ B} {p : B ⟶ Z} {w : i ≫ p = 0} {i' : A' ⟶ B'} {p' : B' ⟶ Z}
  {w' : i' ≫ p' = 0}

/-- The object of the fibre of `ExtQ(E) ⥤ Q(E)` over `Z` given by a conflation `A ↣ B ↠ Z`.
Its body is exposed because the statements on morphisms between such objects typecheck only by
unfolding it. -/
@[expose]
noncomputable def fiberMk (h : E.Conflation (ShortComplex.mk i p w)) :
    Fiber (quotient E) (QConstruction.mk E Z) :=
  Fiber.mk (a := ⟨_, h⟩) rfl

@[simp]
theorem fiberInclusion_obj_fiberMk (h : E.Conflation (ShortComplex.mk i p w)) :
    Fiber.fiberInclusion.obj (fiberMk h) = ⟨_, h⟩ :=
  rfl

/-- Every object of the fibre over `Z` is given by a conflation `A ↣ B ↠ Z`. -/
theorem exists_fiberMk_eq (X : Fiber (quotient E) (QConstruction.mk E Z)) :
    ∃ (A B : C) (i : A ⟶ B) (p : B ⟶ Z) (w : i ≫ p = 0)
      (h : E.Conflation (ShortComplex.mk i p w)), fiberMk h = X := by
  obtain ⟨⟨⟨i, p, w⟩, h⟩, hX⟩ := X
  obtain rfl := mk_injective E hX
  exact ⟨_, _, i, p, w, h, rfl⟩

/-- A morphism of `ExtQ(E)` between conflations `A ↣ B ↠ Z` and `A' ↣ B' ↠ Z` lies over the
identity of `Z` exactly when its map of middle terms is an isomorphism over `Z`. -/
theorem isHomLift_id_iff {h : E.Conflation (ShortComplex.mk i p w)}
    {h' : E.Conflation (ShortComplex.mk i' p' w')} (φ : (⟨_, h⟩ : E.ExtQ) ⟶ ⟨_, h'⟩) :
    (quotient E).IsHomLift (𝟙 (QConstruction.mk E Z)) φ ↔
      IsIso φ.middleMap ∧ φ.middleMap ≫ p' = p := by
  have key := quotient_map_eq_ofIso_hom_iff φ (Iso.refl Z)
  rw [ofIso_refl, Iso.refl_hom, Iso.refl_hom, Category.comp_id] at key
  refine Iff.trans ⟨fun H ↦ ?_, fun H ↦ ?_⟩ key
  · -- The quotient terms of the source and target are `Z` by definition, hence `eqToHom_refl`.
    rw [IsHomLift.fac' (quotient E) (𝟙 (QConstruction.mk E Z)) φ, Category.id_comp, eqToHom_trans]
    exact eqToHom_refl _ _
  · exact H ▸ IsHomLift.map (quotient E) φ

/-- Morphisms of the fibre over `Z` from `A ↣ B ↠ Z` to `A' ↣ B' ↠ Z` are the isomorphisms `B ≅ B'`
over `Z`. -/
noncomputable def fiberHomEquiv (h : E.Conflation (ShortComplex.mk i p w))
    (h' : E.Conflation (ShortComplex.mk i' p' w')) :
    (fiberMk h ⟶ fiberMk h') ≃ {e : B ≅ B' // e.hom ≫ p' = p} where
  toFun φ :=
    have H := (isHomLift_id_iff φ.val).1 φ.property
    have := H.1
    ⟨asIso φ.val.middleMap, H.2⟩
  invFun e :=
    let φ : (⟨_, h⟩ : E.ExtQ) ≅ ⟨_, h'⟩ :=
      isoOfMiddle (S := ⟨_, h⟩) (T := ⟨_, h'⟩) e.val (Iso.refl Z)
        (e.property.trans (Category.comp_id p).symm)
    ⟨φ.hom, (isHomLift_id_iff _).2
      (by rw [isoOfMiddle_hom_middleMap]; exact ⟨inferInstance, e.property⟩)⟩
  left_inv φ := Subtype.ext (hom_ext (isoOfMiddle_hom_middleMap _ _ _))
  right_inv e := Subtype.ext <| Iso.ext <|
    isoOfMiddle_hom_middleMap (S := ⟨_, h⟩) (T := ⟨_, h'⟩) _ _ _

/-- The isomorphism attached to a morphism of the fibre is its map of middle terms. -/
@[simp]
theorem fiberHomEquiv_apply_val_hom (h : E.Conflation (ShortComplex.mk i p w))
    (h' : E.Conflation (ShortComplex.mk i' p' w')) (φ : fiberMk h ⟶ fiberMk h') :
    (fiberHomEquiv h h' φ).val.hom = (Fiber.fiberInclusion.map φ).middleMap :=
  (rfl)

/-- The map of middle terms of the morphism of the fibre attached to an isomorphism. -/
@[simp]
theorem fiberInclusion_map_fiberHomEquiv_symm_middleMap
    (h : E.Conflation (ShortComplex.mk i p w)) (h' : E.Conflation (ShortComplex.mk i' p' w'))
    (e : {e : B ≅ B' // e.hom ≫ p' = p}) :
    (Fiber.fiberInclusion.map ((fiberHomEquiv h h').symm e)).middleMap = e.val.hom := by
  rw [← fiberHomEquiv_apply_val_hom, Equiv.apply_symm_apply]

end Fiber

/-! ### The fibre over zero -/

open ZeroObject

variable (E) in
/-- The functor from the groupoid of isomorphisms of `C` to `ExtQ(E)` which sends `A` to the
conflation `A = A ↠ 0`. Its body is exposed because the statements on its values on morphisms
typecheck only by its values on objects. -/
@[expose]
noncomputable def ofCore : Core C ⥤ E.ExtQ where
  obj A := ⟨_, E.conflation_id_zero A.of⟩
  map {A B} f := (isoMk (S := ⟨_, E.conflation_id_zero A.of⟩) (T := ⟨_, E.conflation_id_zero B.of⟩)
    f.iso f.iso (by simp)).hom
  map_id A := hom_ext rfl
  map_comp f g := hom_ext rfl

@[simp]
theorem ofCore_obj (A : Core C) : (ofCore E).obj A = ⟨_, E.conflation_id_zero A.of⟩ := rfl

@[simp]
theorem ofCore_map_kernelMap {A B : Core C} (f : A ⟶ B) :
    ((ofCore E).map f).kernelMap = f.iso.inv := rfl

@[simp]
theorem ofCore_map_middleMap {A B : Core C} (f : A ⟶ B) :
    ((ofCore E).map f).middleMap = f.iso.hom := rfl

instance : (ofCore E).Faithful where
  map_injective h := Core.hom_ext (by simpa using congrArg Hom.middleMap h)

/-- Every morphism of `ExtQ(E)` between conflations `A = A ↠ 0` is given by an isomorphism, since
there is at most one Q-morphism into zero. -/
instance : (ofCore E).Full where
  map_surjective {A B} h := by
    have : IsIso (X := A.of) (Y := B.of) h.middleMap :=
      ((quotient_map_eq_ofIso_hom_iff h (Iso.refl _)).1
        ((subsingleton_hom_of_isZero (E := E) 0 (isZero_zero C)).elim _ _)).1
    exact ⟨⟨asIso (X := A.of) (Y := B.of) h.middleMap⟩, hom_ext (ofCore_map_middleMap _)⟩

theorem ofCore_comp_quotient :
    ofCore E ⋙ quotient E = (CategoryTheory.Functor.const (Core C)).obj (QConstruction.mk E 0) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
    (subsingleton_hom_of_isZero (E := E) 0 (isZero_zero C)).elim _ _

variable (E) in
/-- The functor `A ↦ (A = A ↠ 0)` from the groupoid of isomorphisms of `C` to the fibre of
`ExtQ(E) ⥤ Q(E)` over zero. Its body is exposed because the statement on its values on morphisms
typechecks only by its values on objects. -/
@[expose]
noncomputable def coreToFiberZero :
    Core C ⥤ Fiber (quotient E) (QConstruction.mk E 0) :=
  Fiber.inducedFunctor ofCore_comp_quotient

@[simp]
theorem coreToFiberZero_comp_fiberInclusion :
    coreToFiberZero E ⋙ Fiber.fiberInclusion = ofCore E :=
  Fiber.inducedFunctor_comp _

@[simp]
theorem fiberInclusion_obj_coreToFiberZero_obj (A : Core C) :
    Fiber.fiberInclusion.obj ((coreToFiberZero E).obj A) = (ofCore E).obj A :=
  (rfl)

@[simp]
theorem fiberInclusion_map_coreToFiberZero_map {A B : Core C} (f : A ⟶ B) :
    Fiber.fiberInclusion.map ((coreToFiberZero E).map f) = (ofCore E).map f :=
  (rfl)

instance : (coreToFiberZero E).Faithful :=
  have : (coreToFiberZero E ⋙ Fiber.fiberInclusion).Faithful := by
    rw [coreToFiberZero_comp_fiberInclusion]; infer_instance
  Functor.Faithful.of_comp _ Fiber.fiberInclusion

instance : (coreToFiberZero E).Full :=
  have : (coreToFiberZero E ⋙ Fiber.fiberInclusion).Full := by
    rw [coreToFiberZero_comp_fiberInclusion]; infer_instance
  Functor.Full.of_comp_faithful _ Fiber.fiberInclusion

instance : (coreToFiberZero E).EssSurj where
  mem_essImage X := by
    obtain ⟨A, B, i, p, w, h, rfl⟩ := exists_fiberMk_eq X
    let φ : fiberMk (E.conflation_id_zero B) ⟶ fiberMk h :=
      (fiberHomEquiv _ h).symm ⟨Iso.refl B, (isZero_zero C).eq_of_tgt _ _⟩
    let e : fiberMk (E.conflation_id_zero B) ≅ fiberMk h := asIso φ
    -- The value of `coreToFiberZero E` at `B` is the source of `e` by definition.
    exact ⟨⟨B⟩, ⟨e⟩⟩

variable (E) in
/-- **The fibre over zero.** The functor `A ↦ (A = A ↠ 0)` is an equivalence from the groupoid of
isomorphisms of `C` to the fibre of `ExtQ(E) ⥤ Q(E)` over the zero object. -/
noncomputable def coreEquivalenceFiberZero :
    Core C ≌ Fiber (quotient E) (QConstruction.mk E 0) :=
  have : (coreToFiberZero E).IsEquivalence := {}
  (coreToFiberZero E).asEquivalence

@[simp]
theorem coreEquivalenceFiberZero_functor :
    (coreEquivalenceFiberZero E).functor = coreToFiberZero E :=
  (rfl)

end TauCeti.ExactStructure.ExtQ
