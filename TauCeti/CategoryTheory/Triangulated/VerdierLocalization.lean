/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Localization.Equivalence
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import TauCeti.CategoryTheory.Localization.Triangulated
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Verdier localizations: kernels and comparison functors

Let `C` be a pretriangulated category and `P` a class of objects. Mathlib's Verdier localization
inverts the class `P.trW` of morphisms whose cone satisfies `P`. This file records the
elementary facts relating `P` to the localization and to triangle functors, and the comparison
functors between two Verdier localizations.

The statements about `P.trW` itself hold for arbitrary `P` in a pretriangulated `C`:

* A triangle functor `F` inverts `P.trW` exactly when it sends every object of `P` to zero.
* The zero objects of a pretriangulated category form a thick triangulated subcategory, so the
  objects killed by a triangle functor do as well.
* For `P ≤ Q` the identity functor is a localizer morphism from `P.trW` to `Q.trW`.

Mathlib only constructs the triangulated structure on the localization at `P.trW` (through the
calculus of fractions and the compatibility with the triangulation) when `C` is triangulated and
`P` is a triangulated subcategory. Under these hypotheses the statements above have the following
consequences for Verdier quotients:

* Together with the localization universal property, the first statement says that the Verdier
  quotient by `P` is the universal triangulated category in which the objects of `P` vanish: a
  triangle functor that kills `P` factors through the quotient by a triangle functor.
* An object becomes zero in the Verdier quotient by a thick triangulated subcategory `P` exactly
  when it belongs to `P`. A morphism becomes zero in the Verdier quotient by `P` exactly when it
  factors through an object of `P`.
* A Verdier quotient functor is additive for every preadditive structure on its target, and this
  target has a pretriangulated structure for which the functor is triangulated.
* If moreover `Q` is triangulated, then for `P ≤ Q` the localizer morphism induces a comparison
  triangle functor between the Verdier quotients by `P` and by `Q`
  (`CategoryTheory.LocalizerMorphism.isTriangulated_localizedFunctor`), compatible with the two
  localization functors up to natural isomorphism.
* **Approximation.** Let `δᵢ : Xᵢ ⟶ X₀` be morphisms such that every morphism from `X₀` to an
  object of `P` is killed by some `δᵢ`. Then every morphism `L X₀ ⟶ L Y` of the Verdier quotient
  becomes, after precomposition with some `L δᵢ`, the image of a morphism `Xᵢ ⟶ Y`, and every
  morphism `X₀ ⟶ Y` vanishing in the Verdier quotient is killed by some `δᵢ`. Both follow from
  the calculus of fractions: the denominator of a fraction out of `X₀` has its cone in `P`.

## Main definitions

* `CategoryTheory.ObjectProperty.trWLocalizerMorphismOfLE`: the identity functor, as a localizer
  morphism from `P.trW` to `Q.trW` when `P ≤ Q`.
* `CategoryTheory.ObjectProperty.trWLocalizerMorphismOfLEFac`: localizing at `P.trW` and then
  applying the induced comparison functor agrees naturally with localizing at `Q.trW`.
* `CategoryTheory.ObjectProperty.TrWLocalization.lift`: the triangle functor out of a Verdier
  localization induced by a triangle functor that kills `P`.

## Main results

* `CategoryTheory.ObjectProperty.trW_isInvertedBy_iff`: a triangle functor inverts `P.trW` if and
  only if it kills `P`.
* `CategoryTheory.ObjectProperty.TrWLocalization.functor_additive` and
  `CategoryTheory.ObjectProperty.TrWLocalization.exists_isTriangulated`: a localization functor at
  `P.trW` is additive for every preadditive structure on its target, and a triangle functor for some
  pretriangulated structure with this preadditive structure.
* `CategoryTheory.ObjectProperty.TrWLocalization.isTriangulated_map`: the image of a triangulated
  subcategory `A` is a triangulated subcategory if `A` is left or right localizing for `P` in the
  sense of Verdier.
* `CategoryTheory.ObjectProperty.TrWLocalization.isLocalization_trW_kernel`: a triangulated
  localization functor at `P.trW` is one at the morphisms with cone in its kernel.
* `CategoryTheory.ObjectProperty.TrWLocalization.isZero_obj_iff`: the kernel of the Verdier
  localization at a thick triangulated subcategory `P` is `P`.
* `CategoryTheory.ObjectProperty.isZero_localizedFunctor_trWLocalizerMorphismOfLE_obj_iff`: for
  `P ≤ Q` with `Q` thick triangulated, the kernel of the comparison functor is `Q`.
* `CategoryTheory.ObjectProperty.TrWLocalization.map_eq_zero_iff_factorsThrough`: a morphism
  vanishes in the Verdier localization at a triangulated subcategory `P` if and only if it factors
  through an object of `P`.
* `CategoryTheory.ObjectProperty.TrWLocalization.exists_map_comp_eq_map` and
  `CategoryTheory.ObjectProperty.TrWLocalization.exists_comp_eq_zero_of_map_eq_zero`: morphisms
  out of an object approximated by morphisms `δᵢ` as above, and their kernel.
* `CategoryTheory.ObjectProperty.isLocalizedEquivalence_trWLocalizerMorphismOfLE` and
  `TauCeti.isLocalizedEquivalence_trWLocalizerMorphismOfLE_iff`: when
  `P ≤ Q` and `Q ≤ P`, `trWLocalizerMorphismOfLE` is a localized equivalence; when the ambient
  category is triangulated, `P` is thick triangulated, and `Q` satisfies `P ≤ Q`, it is a
  localized equivalence if and only if `P = Q`.
* `TauCeti.isEquivalence_localizedFunctor_trWLocalizerMorphismOfLE_iff`: when the ambient
  category is triangulated, `P` is thick triangulated, and `Q` satisfies `P ≤ Q`, the comparison
  functor between Verdier localizations is an equivalence if and only if `P = Q`.

## References

* J.-L. Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque **239** (1996),
  Chapitre II, §2.
* A. Neeman, *Triangulated categories*, Annals of Mathematics Studies 148, Princeton University
  Press (2001), Chapter 2.
-/

public section

namespace CategoryTheory

open Limits Pretriangulated ZeroObject

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)

/-- The zero objects of a pretriangulated category form a triangulated subcategory. -/
instance : ObjectProperty.IsTriangulated (IsZero (C := C)) where
  isStableUnderShiftBy a := ⟨fun _ hX ↦ (shiftFunctor C a).map_isZero hX⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

/-- A triangle functor inverts the morphisms whose cone lies in `P` if and only if it sends every
object of `P` to a zero object. When `C` is triangulated and `P` is a triangulated subcategory,
so that the localization at `P.trW` is triangulated, this together with the localization
universal property identifies the triangle functors that factor through the Verdier quotient by
`P`. -/
theorem trW_isInvertedBy_iff {E : Type*} [Category* E] [HasZeroObject E] [Preadditive E]
    [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated] :
    P.trW.IsInvertedBy F ↔ ∀ X, P X → IsZero (F.obj X) := by
  refine ⟨fun hF X hX ↦ ?_, fun hF X Y f ⟨Z, g, h, hT, hZ⟩ ↦
    (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).1 (hF Z hZ)⟩
  have : IsIso (F.map (0 : 0 ⟶ X)) := hF _ (trW.mk P (contractible_distinguished₁ X) hX)
  exact (F.map_isZero (isZero_zero C)).of_iso (asIso (F.map (0 : 0 ⟶ X))).symm

namespace TrWLocalization

variable {D : Type*} [Category* D] (L : C ⥤ D) [L.IsLocalization P.trW] [HasZeroMorphisms D]
  [L.PreservesZeroMorphisms]

include P in
/-- An object of `P` becomes zero in the Verdier localization at `P`. -/
theorem isZero_obj {X : C} (hX : P X) : IsZero (L.obj X) := by
  have : IsIso (L.map (0 : 0 ⟶ X)) :=
    Localization.inverts L P.trW _ (trW.mk P (contractible_distinguished₁ X) hX)
  exact (L.map_isZero (isZero_zero C)).of_iso (asIso (L.map (0 : 0 ⟶ X))).symm

include P in
/-- **The kernel of the Verdier localization.** If `P` is a thick triangulated subcategory of a
triangulated category, an object becomes zero in the Verdier localization at `P` if and only if
it belongs to `P`. -/
theorem isZero_obj_iff [IsTriangulated C] [P.IsTriangulated] [P.IsStableUnderRetracts]
    (X : C) : IsZero (L.obj X) ↔ P X := by
  refine ⟨fun hX ↦ ?_, isZero_obj P L⟩
  -- Some `s : X ⟶ Z` in `P.trW` satisfies `𝟙 X ≫ s = 0 ≫ s`, so `s = 0`. The cone of the zero
  -- morphism `X ⟶ Z` is `Z ⊞ X⟦1⟧`, so `X⟦1⟧` is a retract of an object of `P`.
  obtain ⟨Z, s, hs, hs0⟩ := (MorphismProperty.map_eq_iff_postcomp L P.trW (𝟙 X) 0).1
    (by rw [L.map_zero]; exact hX.eq_of_src _ _)
  rw [Category.id_comp, zero_comp] at hs0
  obtain ⟨W, g, h, hT, hW⟩ := hs
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ hT)
    (by subst hs0; exact neg_eq_zero.2 ((shiftFunctor C (1 : ℤ)).map_zero X Z))
  have hX₁ : P (Triangle.mk s g h).rotate.obj₃ := P.prop_of_retract
    { i := biprod.inr ≫ e.inv
      r := e.hom ≫ biprod.snd
      retract := by simp } hW
  exact (P.prop_shift_iff_of_isStableUnderShift X (1 : ℤ)).1 hX₁

/-- **Morphisms killed by the Verdier localization.** If `P` is a triangulated subcategory of a
triangulated category, a morphism vanishes in the Verdier localization at `P` if and only if it
factors through an object of `P`. -/
theorem map_eq_zero_iff_factorsThrough [IsTriangulated C] [P.IsTriangulated] {X Y : C}
    (f : X ⟶ Y) : L.map f = 0 ↔ P.FactorsThrough f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · -- Some `s` in `P.trW` kills `f`, so `f` factors through the cone of `s`, an object of `P`.
    obtain ⟨Z, s, ⟨K, a, b, hT, hK⟩, hs⟩ :=
      (MorphismProperty.map_eq_iff_precomp L P.trW f 0).1 (by rw [hf, L.map_zero])
    rw [comp_zero] at hs
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f hs
    exact P.factorsThrough_comp hK _ _
  · obtain ⟨K, hK, a, b, rfl⟩ := (P.factorsThrough_iff f).1 hf
    rw [L.map_comp, (isZero_obj P L hK).eq_of_src (L.map b) 0, comp_zero]

section Approximation

variable [IsTriangulated C] [P.IsTriangulated] {ι : Type*} {X : ι → C} {X₀ : C}
  (δ : ∀ i, X i ⟶ X₀) (H : ∀ K, P K → ∀ a : X₀ ⟶ K, ∃ i, δ i ≫ a = 0)
include P H

omit [HasZeroMorphisms D] [L.PreservesZeroMorphisms] in
/-- **Morphisms out of an approximated object.** Let `δᵢ : Xᵢ ⟶ X₀` be morphisms such that every
morphism from `X₀` to an object of `P` is killed by some `δᵢ`. Then every morphism
`L X₀ ⟶ L Y` in the Verdier localization becomes, after precomposition with some `L δᵢ`, the
image of a morphism `Xᵢ ⟶ Y`. -/
theorem exists_map_comp_eq_map {Y : C} (g : L.obj X₀ ⟶ L.obj Y) :
    ∃ (i : ι) (h : X i ⟶ Y), L.map (δ i) ≫ g = L.map h := by
  -- Write `g` as a right fraction `X₀ ← X' → Y`; the cone `K` of its denominator lies in `P`.
  obtain ⟨φ, rfl⟩ := Localization.exists_rightFraction L P.trW g
  obtain ⟨K, a, b, hT, hK⟩ := φ.hs
  obtain ⟨i, hi⟩ := H K hK a
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hT (δ i) hi
  exact ⟨i, u ≫ φ.f, by
    rw [hu, L.map_comp, Category.assoc, Triangle.mk_mor₁,
      MorphismProperty.RightFraction.map_s_comp_map, L.map_comp]⟩

/-- **The kernel on an approximated object.** Let `δᵢ : Xᵢ ⟶ X₀` be morphisms such that every
morphism from `X₀` to an object of `P` is killed by some `δᵢ`. A morphism `f : X₀ ⟶ Y` that
vanishes in the Verdier localization is killed by some `δᵢ`. -/
theorem exists_comp_eq_zero_of_map_eq_zero {Y : C} (f : X₀ ⟶ Y) (hf : L.map f = 0) :
    ∃ i, δ i ≫ f = 0 := by
  obtain ⟨K, hK, a, b, rfl⟩ := (P.factorsThrough_iff f).1
    ((map_eq_zero_iff_factorsThrough P L f).1 hf)
  obtain ⟨i, hi⟩ := H K hK a
  exact ⟨i, by rw [reassoc_of% hi, zero_comp]⟩

end Approximation

/-! ### The triangulated structure -/

section Triangulated

variable [IsTriangulated C] [P.IsTriangulated] {D : Type*} [Category* D] (L : C ⥤ D)
  [L.IsLocalization P.trW]

include P in
/-- A localization functor at `P.trW` is additive for every preadditive structure on its target. -/
theorem functor_additive [Preadditive D] : L.Additive := by
  -- `D` has a unique preadditive structure, and `L` is additive for the localized one.
  have := Localization.hasFiniteProducts L P.trW
  have := HasBinaryBiproducts.of_hasBinaryProducts (C := D)
  have h : Localization.preadditive L P.trW = ‹Preadditive D› := Subsingleton.elim _ _
  exact h ▸ Localization.functor_additive L P.trW

include P in
/-- Let `L : C ⥤ D` be a localization functor at `P.trW`, and let `D` have a preadditive structure.
Then `D` has a shift and a pretriangulated structure for which `L` is a triangle functor. This is
used in proofs of statements that do not mention a triangulation of `D`. -/
theorem exists_isTriangulated [Preadditive D] :
    ∃ (_ : HasShift D ℤ) (_ : L.CommShift ℤ) (_ : HasZeroObject D)
      (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D), L.IsTriangulated := by
  have := functor_additive P L
  let := HasShift.localized L P.trW ℤ
  let := Functor.CommShift.localized L P.trW ℤ
  have : HasZeroObject D := L.hasZeroObject_of_additive
  have (n : ℤ) : (shiftFunctor D n).Additive := by
    rw [Localization.functor_additive_iff L P.trW]
    exact Functor.additive_of_iso (L.commShiftIso n)
  let := Triangulated.Localization.pretriangulated L P.trW
  exact ⟨_, _, inferInstance, inferInstance, _, inferInstance⟩

include P in
/-- Let `A` be a triangulated subcategory whose localization at `P` embeds fully faithfully in the
localization of `C`. This holds if `A` is left or right localizing for `P` in the sense of Verdier.
Then the objects isomorphic to the image of an object of `A` form a triangulated subcategory. -/
theorem isTriangulated_map [P.IsClosedUnderIsomorphisms] (A : ObjectProperty C) [A.IsTriangulated]
    [(A.triangulatedLocalizerMorphism P).IsLocalizedFullyFaithful] [HasZeroObject D]
    [Preadditive D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [L.CommShift ℤ] [L.IsTriangulated] : (A.map L).IsTriangulated := by
  rw [← L.essImage_ι_comp]
  exact (A.triangulatedLocalizerMorphism P).isTriangulated_essImage_comp L

end Triangulated

end TrWLocalization

namespace TrWLocalization

/-! ### The universal property -/

section Lift

variable {D E : Type*} [Category* D] [Category* E] [HasZeroObject E] [Preadditive E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] (L : C ⥤ D) [L.IsLocalization P.trW]
  (F : C ⥤ E) [F.CommShift ℤ] [F.IsTriangulated] (hF : P ≤ F.kernel)

include P in
/-- A triangle functor that is a localization functor at the morphisms with cone in `P` is also a
localization functor at the morphisms with cone in its kernel. -/
theorem isLocalization_trW_kernel [F.IsLocalization P.trW] : F.IsLocalization F.kernel.trW :=
  .of_equivalence_source F P.trW F F.kernel.trW .refl
    (fun _ _ f hf ↦ F.kernel.trW.le_isoClosure f (trW_monotone (fun _ ↦ isZero_obj P F) f hf))
    ((F.kernel.trW_isInvertedBy_iff F).2 fun _ ↦ id) F.leftUnitor

/-- The functor out of the Verdier localization at `P` induced by a triangle functor `F` that kills
the objects of `P`. -/
noncomputable def lift : D ⥤ E :=
  Localization.lift F ((P.trW_isInvertedBy_iff F).2 hF) L

@[no_expose]
noncomputable instance : Localization.Lifting L P.trW F (lift P L F hF) :=
  Localization.liftingLift F ((P.trW_isInvertedBy_iff F).2 hF) L

/-- The functor `lift P L F hF` extends `F` along `L`. -/
noncomputable abbrev fac : L ⋙ lift P L F hF ≅ F := Localization.Lifting.iso L P.trW F _

/-- The image under `L` of an object is killed by the extension of `F` exactly when the object is
killed by `F`. -/
@[simp]
theorem inverseImage_kernel_lift : (lift P L F hF).kernel.inverseImage L = F.kernel := by
  ext X
  exact ((fac P L F hF).app X).isZero_iff

/-- If `F` is itself a Verdier localization at `P`, then the induced functor between the two
localizations is an equivalence. -/
instance [F.IsLocalization P.trW] : (lift P L F hF).IsEquivalence :=
  Functor.isEquivalence_of_iso
    (Localization.isoUniqFunctor L F P.trW (lift P L F hF) (fac P L F hF)).symm

variable [HasShift D ℤ] [L.CommShift ℤ]

noncomputable instance : (lift P L F hF).CommShift ℤ :=
  Functor.commShiftOfLocalization L P.trW ℤ F _

/-- The identification of `F` with the extension `lift P L F hF` commutes with shifts. -/
instance : NatTrans.CommShift (fac P L F hF).hom ℤ :=
  NatTrans.commShift_iso_hom_of_localization L P.trW ℤ F _

/-- The functor out of a Verdier localization induced by a triangle functor is a triangle
functor. -/
instance [IsTriangulated C] [P.IsTriangulated] [HasZeroObject D] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [L.IsTriangulated] :
    (lift P L F hF).IsTriangulated :=
  have := Localization.essSurj_mapArrow L P.trW
  Functor.isTriangulated_of_precomp_iso (fac P L F hF)

end Lift

end TrWLocalization

variable {P} {Q : ObjectProperty C}

/-- For `P ≤ Q`, the identity functor of `C`, as a morphism of localizers from the morphisms with
cone in `P` to the morphisms with cone in `Q`. It induces a comparison functor between any
localizations at `P.trW` and `Q.trW`; when `C` is triangulated and `P`, `Q` are triangulated
subcategories, this is the comparison triangle functor between the Verdier quotients. -/
def trWLocalizerMorphismOfLE (h : P ≤ Q) : LocalizerMorphism P.trW Q.trW where
  functor := 𝟭 C
  map := trW_monotone h

/-- The localizer morphism `trWLocalizerMorphismOfLE h` is given by the identity functor. -/
@[simp]
theorem trWLocalizerMorphismOfLE_functor (h : P ≤ Q) :
    (trWLocalizerMorphismOfLE h).functor = 𝟭 C :=
  (rfl)

/-- The identity functor underlying `trWLocalizerMorphismOfLE h` commutes with the shift. -/
instance (h : P ≤ Q) : (trWLocalizerMorphismOfLE h).functor.CommShift ℤ :=
  inferInstanceAs ((𝟭 C).CommShift ℤ)

/-- The identity functor underlying `trWLocalizerMorphismOfLE h` is a triangle functor. -/
instance (h : P ≤ Q) : (trWLocalizerMorphismOfLE h).functor.IsTriangulated :=
  inferInstanceAs (𝟭 C).IsTriangulated

/-- If `P ≤ Q` and `Q ≤ P`, the localizer morphism `trWLocalizerMorphismOfLE` is a localized
equivalence, so the induced comparison functor between any localizations at `P.trW` and `Q.trW`
is an equivalence of categories. -/
theorem isLocalizedEquivalence_trWLocalizerMorphismOfLE {h : P ≤ Q} (h' : Q ≤ P) :
    (trWLocalizerMorphismOfLE h).IsLocalizedEquivalence := by
  obtain rfl := le_antisymm h h'
  exact inferInstanceAs (LocalizerMorphism.id P.trW).IsLocalizedEquivalence

/-- For `P ≤ Q`, localizing at `P.trW` and then applying the comparison functor induced by
`trWLocalizerMorphismOfLE h` agrees naturally with localizing directly at `Q.trW`. -/
noncomputable def trWLocalizerMorphismOfLEFac (h : P ≤ Q) {D₁ D₂ : Type*} [Category* D₁]
    [Category* D₂] (L₁ : C ⥤ D₁) [L₁.IsLocalization P.trW] (L₂ : C ⥤ D₂)
    [L₂.IsLocalization Q.trW] :
    L₁ ⋙ (trWLocalizerMorphismOfLE h).localizedFunctor L₁ L₂ ≅ L₂ :=
  Localization.fac _ ((trWLocalizerMorphismOfLE h).inverts L₂) L₁ ≪≫
    Functor.isoWhiskerRight (eqToIso (trWLocalizerMorphismOfLE_functor h)) L₂ ≪≫
    Functor.leftUnitor L₂

/-- **The kernel of the comparison functor.** For `P ≤ Q` with `Q` a thick triangulated
subcategory of a triangulated category, the comparison functor between the localizations at
`P.trW` and `Q.trW` sends the image of `X` to zero exactly when `X` belongs to `Q`. -/
theorem isZero_localizedFunctor_trWLocalizerMorphismOfLE_obj_iff [IsTriangulated C]
    [Q.IsTriangulated] [Q.IsStableUnderRetracts] (h : P ≤ Q) {D₁ D₂ : Type*} [Category* D₁]
    [Category* D₂] (L₁ : C ⥤ D₁) [L₁.IsLocalization P.trW] (L₂ : C ⥤ D₂)
    [L₂.IsLocalization Q.trW] [HasZeroMorphisms D₂] [L₂.PreservesZeroMorphisms] (X : C) :
    IsZero (((trWLocalizerMorphismOfLE h).localizedFunctor L₁ L₂).obj (L₁.obj X)) ↔ Q X :=
  ((trWLocalizerMorphismOfLEFac h L₁ L₂).app X).isZero_iff.trans
    (TrWLocalization.isZero_obj_iff Q L₂ X)

end ObjectProperty

end CategoryTheory

namespace TauCeti

open CategoryTheory Pretriangulated

section

variable {C : Type*} [Category* C] [Limits.HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {P Q : CategoryTheory.ObjectProperty C}

/-- When `P` is a thick triangulated subcategory of a triangulated category and `P ≤ Q`,
`trWLocalizerMorphismOfLE h` is a localized equivalence if and only if `P = Q`. -/
theorem isLocalizedEquivalence_trWLocalizerMorphismOfLE_iff
    [IsTriangulated C] [P.IsTriangulated] [P.IsStableUnderRetracts] (h : P ≤ Q) :
    (ObjectProperty.trWLocalizerMorphismOfLE h).IsLocalizedEquivalence ↔ P = Q := by
  refine ⟨fun hEqv ↦ le_antisymm h fun X hX ↦ ?_, fun hEq ↦ ?_⟩
  · have : ((ObjectProperty.trWLocalizerMorphismOfLE h).functor ⋙ Q.trW.Q).IsLocalization P.trW :=
      LocalizerMorphism.IsLocalizedEquivalence.isLocalization
        (ObjectProperty.trWLocalizerMorphismOfLE h) Q.trW.Q
    have : Q.trW.Q.IsLocalization P.trW :=
      Functor.IsLocalization.of_iso (W := P.trW)
        (Functor.isoWhiskerRight (eqToIso (ObjectProperty.trWLocalizerMorphismOfLE_functor h))
          Q.trW.Q ≪≫ Functor.leftUnitor Q.trW.Q)
    let : Preadditive Q.trW.Localization := Localization.preadditive Q.trW.Q P.trW
    have : Q.trW.Q.Additive := Localization.functor_additive Q.trW.Q P.trW
    exact (ObjectProperty.TrWLocalization.isZero_obj_iff P Q.trW.Q X).1
      (ObjectProperty.TrWLocalization.isZero_obj Q Q.trW.Q hX)
  · exact ObjectProperty.isLocalizedEquivalence_trWLocalizerMorphismOfLE (h := h) hEq.ge

/-- When `P` is a thick triangulated subcategory of a triangulated category and `P ≤ Q`, the
comparison functor induced by `trWLocalizerMorphismOfLE h` between Verdier localizations at `P` and
`Q` is an equivalence if and only if `P = Q`. -/
theorem isEquivalence_localizedFunctor_trWLocalizerMorphismOfLE_iff
    [IsTriangulated C] [P.IsTriangulated] [P.IsStableUnderRetracts] (h : P ≤ Q)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (L₁ : C ⥤ D₁) [L₁.IsLocalization P.trW]
    (L₂ : C ⥤ D₂) [L₂.IsLocalization Q.trW] :
    ((ObjectProperty.trWLocalizerMorphismOfLE h).localizedFunctor L₁ L₂).IsEquivalence ↔ P = Q :=
  ⟨fun _ ↦ (isLocalizedEquivalence_trWLocalizerMorphismOfLE_iff h).1
    (LocalizerMorphism.IsLocalizedEquivalence.mk' (ObjectProperty.trWLocalizerMorphismOfLE h) L₁ L₂
      ((ObjectProperty.trWLocalizerMorphismOfLE h).localizedFunctor L₁ L₂)),
   fun hEq ↦ by
     have := ObjectProperty.isLocalizedEquivalence_trWLocalizerMorphismOfLE (h := h) hEq.ge
     infer_instance⟩

end

end TauCeti
