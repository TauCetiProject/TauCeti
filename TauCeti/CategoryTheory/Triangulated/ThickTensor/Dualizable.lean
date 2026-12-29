/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import TauCeti.CategoryTheory.Monoidal.Rigid.Dualizable
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Yoneda
import TauCeti.CategoryTheory.Monoidal.Closed.Dualizable
import TauCeti.CategoryTheory.Monoidal.Shift
import TauCeti.CategoryTheory.NatTrans.IsoLocus
import TauCeti.CategoryTheory.Preadditive.Compact.Dualizable
import TauCeti.CategoryTheory.Triangulated.Compact.Factorization
import TauCeti.CategoryTheory.Triangulated.FiveLemma

/-!
# Dualizable objects of a tensor triangulated category

Let `C` be a closed monoidal pretriangulated category such that the functors `- ⊗ Y` and the
duality functor `[-, 𝟙_ C]` are triangle functors. This file proves that the dualizable objects of
`C` form a thick subcategory: they are closed under shifts, extensions and retracts, and contain the
zero objects. They also contain the unit and are closed under tensor products.

The shift `X⟦n⟧` is the tensor product of `X` with the invertible object `(𝟙_ C)⟦n⟧`, so it is
dualizable if `X` is. For the closure under extensions, fix an object `Z`. An object `X` is
dualizable if and only if the comparison `[X, 𝟙_ C] ⊗ Z ⟶ [X, Z]` is an isomorphism for each `Z`.
The comparison is a natural transformation in `X`. For each object `t`, the functors
`Hom(t, [-, 𝟙_ C] ⊗ Z)` and `Hom(t, [-, Z]) ≅ Hom(- ⊗ t, Z)` are cohomological, so the five lemma
shows that the comparison is an isomorphism at the middle vertex of a distinguished triangle if it
is one at the outer vertices and their shifts. The comparison is not assumed to respect the shifts.

Now let `C` have a compact unit and be generated, as a localizing subcategory, by dualizable
objects. Then the dualizable objects are exactly the compact objects. If moreover `C` is
triangulated and locally small, and the generating class is essentially small, then so is the class
of dualizable objects. If `C` is also braided, then its compact objects thus form an essentially
small rigid tensor triangulated category: the full subcategory is rigid by
`TauCeti.IsLeftDualizable.rigidCategory`, and its tensor product is exact by
`CategoryTheory.Functor.exists_commShift_isTriangulated_tensorLeft`.

## Main results

* `TauCeti.isTriangulated_isLeftDualizable`: the dualizable objects form a triangulated subcategory.
  It is thick by `TauCeti.isStableUnderRetracts_isLeftDualizable_of_monoidalClosed`.
* `TauCeti.isTriangulated_isLeftDualizable_of_braided`: the same result for a braided category with
  exact functors `X ⊗ -`.
* `TauCeti.isLeftDualizable_eq_isCompactForCoproducts`: the dualizable objects are the compact
  objects, if the unit is compact and dualizable objects generate.
* `TauCeti.essentiallySmall_isLeftDualizable`: the class of dualizable objects is essentially small
  under these assumptions, if the generating class is.

## References

* M. Hovey, J. H. Palmieri and N. P. Strickland, *Axiomatic stable homotopy theory*,
  Mem. Amer. Math. Soc. 128 (1997), no. 610, Theorem 2.1.3 and Appendix A.2.
* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Proc. Lond. Math. Soc. 102 (2011), Hypotheses 1.1.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Pretriangulated
  Pretriangulated.Opposite

universe w v u

namespace TauCeti

section Shift

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : Type*} [AddGroup A] [HasShift C A]

/-- If the functors `- ⊗ Y` commute with the shifts, then the shifts of a dualizable object are
dualizable. -/
instance isStableUnderShift_isLeftDualizable [∀ Y : C, (tensorRight Y).CommShift A] :
    (IsLeftDualizable (C := C)).IsStableUnderShift A where
  isStableUnderShiftBy a := ⟨fun X hX ↦
    -- The shift of `X` is the tensor product of the shift of the unit with `X`.
    IsLeftDualizable.prop_of_iso (((tensorRight X).commShiftIso a).app (𝟙_ C) ≪≫
      (shiftFunctor C a).mapIso (λ_ X))
        (ObjectProperty.prop_tensor (IsLeftDualizable.of_isInvertible ((𝟙_ C)⟦a⟧)) hX)⟩

end Shift

section Triangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]
  [MonoidalClosed C]

/-- If `- ⊗ t` is a triangle functor, then the functor `X ↦ Hom(t, [X, Z])` is cohomological, since
it is isomorphic to `X ↦ Hom(X ⊗ t, Z)`. -/
instance isHomological_internalHom_flip_comp_preadditiveCoyoneda (t Z : C)
    [(tensorRight t).CommShift ℤ] [(tensorRight t).IsTriangulated] :
    ((internalHom (C := C)).flip.obj Z ⋙ preadditiveCoyoneda.obj (op t)).IsHomological := by
  have (X : C) : (tensorLeft X).Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft X)
    Functor.additive_of_preservesBinaryBiproducts _
  refine Functor.IsHomological.of_iso (F₁ := (tensorRight t).op ⋙ preadditiveYoneda.obj Z)
    (NatIso.ofComponents (fun X ↦ ((ihom.adjunction X.unop).homAddEquiv t Z).toAddCommGrpIso) ?_)
  intro X Y f
  ext x
  -- Both sides are by definition the two sides of naturality of currying in the first variable.
  exact (curry_pre_app f.unop x).symm

variable [((internalHom (C := C)).flip.obj (𝟙_ C)).CommShift ℤ]
  [((internalHom (C := C)).flip.obj (𝟙_ C)).IsTriangulated]

section

variable [∀ Y : C, (tensorRight Y).CommShift ℤ] [∀ Y : C, (tensorRight Y).IsTriangulated]

/-- **The dualizable objects form a triangulated subcategory.** Let `C` be a closed monoidal
pretriangulated category such that the functors `- ⊗ Y` and the duality functor `[-, 𝟙_ C]` are
triangle functors. Then the class of dualizable objects contains the zero objects and is closed
under shifts and extensions, and hence under cones. -/
instance isTriangulated_isLeftDualizable : (IsLeftDualizable (C := C)).IsTriangulated where
  exists_zero := ⟨_, isZero_zero C, IsLeftDualizable.prop_of_retract
    ((isZero_zero C).retract (𝟙_ C)) (IsLeftDualizable (C := C)).prop_unit⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦
    isLeftDualizable_iff_forall_isoLocus_dualTensorIhomFlip.2 fun Z ↦ by
      refine (NatTrans.isoLocus_iff _ _).2 (isIso_of_yoneda_map_bijective _ fun t ↦ ?_)
      -- The comparison induces a transformation of homological functors on `Cᵒᵖ`.
      let τ := Functor.whiskerRight (dualTensorIhomFlip Z) (preadditiveCoyoneda.obj (op t))
      have hτ {X : C} (hX : IsLeftDualizable X) : NatTrans.isoLocus τ (op X) := by
        have := (NatTrans.isoLocus_iff _ _).1
          (isLeftDualizable_iff_forall_isoLocus_dualTensorIhomFlip.1 hX Z)
        rw [NatTrans.isoLocus_iff, Functor.whiskerRight_app]
        infer_instance
      have hτ' {X : C} (n : ℤ) (hX : IsLeftDualizable X) : IsIso (τ.app ((op X)⟦n⟧)) :=
        (NatTrans.isoLocus_iff τ _).1 <| ObjectProperty.prop_of_iso _
          ((shiftFunctorOpIso C n (-n) (by simp)).symm.app (op X))
          (hτ (IsLeftDualizable.le_shift (-n) _ hX))
      have := hτ' (-1) h₁
      have := hτ' 1 h₃
      -- The vertices of the opposite of `T` are by definition the opposites of those of `T`.
      have : IsIso (τ.app (op T.obj₂)) :=
        τ.isIso_app_obj₂_of_distTriang (op_distinguished T hT)
          (IsIso.epi_of_iso (τ.app ((op T.obj₁)⟦(-1 : ℤ)⟧)))
          ((NatTrans.isoLocus_iff τ _).1 (hτ h₃)) ((NatTrans.isoLocus_iff τ _).1 (hτ h₁))
          (IsIso.mono_of_iso (τ.app ((op T.obj₃)⟦(1 : ℤ)⟧)))
      exact ConcreteCategory.bijective_of_isIso (τ.app (op T.obj₂))

end

/-- **The dualizable objects of a braided category form a triangulated subcategory.** This is
`TauCeti.isTriangulated_isLeftDualizable` in terms of the functors `X ⊗ -`, which are isomorphic to
the functors `- ⊗ X`. -/
instance isTriangulated_isLeftDualizable_of_braided [BraidedCategory C]
    [∀ X : C, (tensorLeft X).CommShift ℤ] [∀ X : C, (tensorLeft X).IsTriangulated] :
    (IsLeftDualizable (C := C)).IsTriangulated := by
  let e (X : C) := BraidedCategory.tensorLeftIsoTensorRight X
  let _ (X : C) : (tensorRight X).CommShift ℤ := Functor.CommShift.ofIso (e X) ℤ
  have (X : C) : NatTrans.CommShift (e X).hom ℤ := Functor.CommShift.ofIso_compatibility (e X) ℤ
  have (X : C) : (tensorRight X).IsTriangulated := Functor.isTriangulated_of_iso (e X)
  exact isTriangulated_isLeftDualizable

end Triangulated

section Compact

variable {T : Type u} [Category.{v} T] [Preadditive T] [MonoidalCategory T] [MonoidalClosed T]

/-- If the unit of a preadditive closed monoidal category is compact, then all dualizable objects
are compact. -/
theorem isLeftDualizable_le_isCompactForCoproducts (hT : IsCompactForCoproducts (𝟙_ T)) :
    IsLeftDualizable (C := T) ≤ IsCompactForCoproducts := fun X hX ↦ by
  obtain ⟨_⟩ := isLeftDualizable_iff.1 hX
  exact hT.of_hasLeftDual X

variable [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] {G : ObjectProperty T}

/-- **Dualizable objects are the compact objects.** Let `T` be a closed monoidal pretriangulated
category whose dualizable objects form a triangulated subcategory. If the unit of `T` is compact and
a class `G` of dualizable objects generates `T` as a localizing subcategory, then an object of `T`
is dualizable if and only if it is compact. -/
theorem isLeftDualizable_eq_isCompactForCoproducts [(IsLeftDualizable (C := T)).IsTriangulated]
    (hT : IsCompactForCoproducts (𝟙_ T)) (hG : G.localizingClosure = ⊤)
    (hG' : G ≤ IsLeftDualizable) :
    IsLeftDualizable (C := T) = IsCompactForCoproducts := by
  have h := isLeftDualizable_le_isCompactForCoproducts hT
  refine le_antisymm h fun X hX ↦ ?_
  rw [← (IsLeftDualizable (C := T)).retractClosure_eq_self]
  refine ObjectProperty.prop_retractClosure_of_prop_localizingClosure h
    (ObjectProperty.monotone_localizingClosure hG' X ?_) hX
  simp [hG]

/-- **The class of dualizable objects is essentially small.** Let `T` be a locally small closed
monoidal triangulated category with compact unit. If an essentially small class `G` of dualizable
objects generates `T` as a localizing subcategory, then the class of all dualizable objects of `T`
is essentially small. -/
theorem essentiallySmall_isLeftDualizable [IsTriangulated T] [LocallySmall.{w} T]
    [ObjectProperty.EssentiallySmall.{w} G]
    (hT : IsCompactForCoproducts (𝟙_ T)) (hG : G.localizingClosure = ⊤)
    (hG' : G ≤ IsLeftDualizable) :
    ObjectProperty.EssentiallySmall.{w} (IsLeftDualizable (C := T)) := by
  have h := isLeftDualizable_le_isCompactForCoproducts hT
  have := ObjectProperty.essentiallySmall_isCompactForCoproducts.{w} (hG'.trans h) hG
  exact .of_le.{w} h

end Compact

end TauCeti
