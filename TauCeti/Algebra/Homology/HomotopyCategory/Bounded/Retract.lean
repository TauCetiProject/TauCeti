/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Functor
import Mathlib.CategoryTheory.Preadditive.Mat
import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Generation
import TauCeti.Algebra.Homology.HomotopyCategory.SingleFunctors
import TauCeti.CategoryTheory.Triangulated.ShiftExtension

/-!
# Retracts of bounded complexes in the homotopy category

Let `F : C ⥤ D` be a fully faithful additive functor between preadditive categories, and suppose
that `C` has binary biproducts and that idempotents split in `C`. Then the complexes homotopy
equivalent to the image of a bounded complex over `C` are stable under retracts in the homotopy
category `K(D)` of all complexes over `D`
(`CategoryTheory.Functor.isStableUnderRetracts_essImage_mapHomotopyCategoryBounded_comp_ι`).

A retract in `K(D)` is a retract up to homotopy, so an idempotent endomorphism of a complex over `C`
arising in this way is idempotent only up to homotopy, and its splitting does not follow degree by
degree from the splitting of idempotents in `C`. The proof applies
`CategoryTheory.ObjectProperty.isStableUnderRetracts_of_shiftExtensionProductIter` to the objects of
`C` placed in degree zero: a bounded complex is a finite extension of its terms, and there are no
nonzero morphisms in `K(D)` between objects placed in different degrees.

## Main results

* `CategoryTheory.Functor.isStableUnderRetracts_essImage_mapHomotopyCategoryBounded_comp_ι`: the
  essential image of `Kᵇ(C) ⥤ K(D)` is stable under retracts.

## References

* P. Balmer and M. Schlichting, *Idempotent completion of triangulated categories*, J. Algebra
  236 (2001), Section 2, for the idempotent completeness of the bounded derived category of an
  idempotent complete exact category.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D]

section Triangulated

variable [Preadditive D] [HasZeroObject D] (F : C ⥤ D)

/-- The objects of `K(D)` isomorphic to `F.obj X` placed in degree zero, for some `X`. -/
private noncomputable abbrev singleImage : ObjectProperty (HomotopyCategory D (.up ℤ)) :=
  (F ⋙ HomotopyCategory.singleFunctor D 0).essImage

/-- Shifting an object placed in degree `n` by `n` places it in degree zero. -/
private lemma shift_singleImage (n : ℤ) (X : C) :
    F.singleImage.shift n ((HomotopyCategory.singleFunctor D n).obj (F.obj X)) :=
  ⟨X, ⟨(((HomotopyCategory.singleFunctors D).shiftIso n 0 n (add_zero n)).app (F.obj X)).symm⟩⟩

/-- There are no nonzero morphisms from objects in degree zero to their nontrivial shifts. -/
private lemma eq_zero_of_singleImage (i : ℤ) (X Y : HomotopyCategory D (.up ℤ)) (f : X ⟶ Y⟦i⟧)
    (hi : 0 < i) (hX : F.singleImage X) (hY : F.singleImage Y) : f = 0 := by
  obtain ⟨A, ⟨e⟩⟩ := hX
  obtain ⟨B, ⟨e'⟩⟩ := hY
  let e'' : Y⟦i⟧ ≅ (HomotopyCategory.singleFunctor D (-i)).obj (F.obj B) :=
    ((shiftFunctor _ i).mapIso e').symm ≪≫
      ((HomotopyCategory.singleFunctors D).shiftIso i (-i) 0 (by lia)).app (F.obj B)
  rw [← cancel_epi e.hom, ← cancel_mono e''.hom, comp_zero, zero_comp]
  exact HomotopyCategory.singleFunctor_hom_eq_zero (by lia) _

variable [Preadditive C] [HasZeroObject C] [F.Additive]

/-- The image in `K(D)` of an object of `C` placed in degree `n` of `Kᵇ(C)`. -/
private noncomputable def mapBoundedSingleIso (n : ℤ) (X : C) :
    (F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D).obj
        ((TauCeti.HomotopyCategory.Bounded.singleFunctor C n).obj X) ≅
      (HomotopyCategory.singleFunctor D n).obj (F.obj X) :=
  (TauCeti.HomotopyCategory.Bounded.ι D).mapIso
      ((F.mapHomotopyCategoryBoundedSingleFunctorIso n).app X) ≪≫
    (TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso D n).app (F.obj X)

variable [HasBinaryBiproducts C] [HasBinaryBiproducts D]

/-- The image of a complex over `C` concentrated in degrees `a, …, a + n` is, after shifting it by
`a`, a finite extension of objects of `C` placed in degrees `0, …, n`. -/
private lemma shiftExtensionProductIter_singleImage (a : ℤ) (n : ℕ) (K : CochainComplex C ℤ)
    (hK : CochainComplex.bounded C K) [K.IsStrictlyGE a] [K.IsStrictlyLE (a + n)] :
    F.singleImage.shiftExtensionProductIter n
      (((F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D).obj
        ((TauCeti.HomotopyCategory.Bounded.quotient C).obj ⟨K, hK⟩))⟦a⟧) := by
  induction n generalizing K with
  | zero =>
    have : K.IsStrictlyLE a := by simpa using ‹K.IsStrictlyLE (a + (0 : ℕ))›
    obtain ⟨X, ⟨e⟩⟩ := K.exists_iso_single a
    let e' : (TauCeti.HomotopyCategory.Bounded.quotient C).obj ⟨K, hK⟩ ≅
        (TauCeti.HomotopyCategory.Bounded.singleFunctor C a).obj X :=
      (TauCeti.HomotopyCategory.Bounded.fullyFaithfulι C).preimageIso
        (eqToIso (TauCeti.HomotopyCategory.Bounded.quotient_obj_obj C _) ≪≫
          (HomotopyCategory.quotient C (.up ℤ)).mapIso e ≪≫
          ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso C a).app X).symm)
    rw [ObjectProperty.shiftExtensionProductIter_zero]
    exact F.singleImage.prop_of_iso ((shiftFunctor _ a).mapIso
      ((F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D).mapIso e' ≪≫
        F.mapBoundedSingleIso a X)).symm (F.shift_singleImage a X)
  | succ n ih =>
    have : K.IsStrictlyLE (a + n + 1) := by
      simpa [add_assoc] using ‹K.IsStrictlyLE (a + (n + 1 : ℕ))›
    obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ :=
      TauCeti.HomotopyCategory.Bounded.exists_distTriang_top K hK (a + n)
    let G := F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D
    refine ObjectProperty.prop_of_iso _ ((shiftFunctor _ a).mapIso (G.mapIso e₂)) ?_
    rw [ObjectProperty.shiftExtensionProductIter_succ]
    refine ⟨_, _, _, _, _, Triangle.shift_distinguished _ (G.map_distinguished _ hT) a, ?_,
      ObjectProperty.prop_of_iso _ ((shiftFunctor _ a).mapIso (G.mapIso e₃)).symm (ih _ _)⟩
    refine ObjectProperty.prop_of_iso _ ((shiftFunctor _ a).mapIso (G.mapIso e₁ ≪≫
      F.mapBoundedSingleIso _ _)).symm ?_
    exact F.singleImage.prop_of_iso ((shiftFunctorAdd' _ a ((n + 1 : ℕ) : ℤ) (a + n + 1)
      (by lia)).app _) (F.shift_singleImage _ _)

/-- The case of `isStableUnderRetracts_essImage_mapHomotopyCategoryBounded_comp_ι` in which the
homotopy categories are pretriangulated. -/
private lemma isStableUnderRetracts_essImage_of_hasBinaryBiproducts [F.Full] [F.Faithful]
    [IsIdempotentComplete C] :
    (F.mapHomotopyCategoryBounded ⋙
      TauCeti.HomotopyCategory.Bounded.ι D).essImage.IsStableUnderRetracts := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts
    (F ⋙ HomotopyCategory.singleFunctor D 0)
  refine ObjectProperty.isStableUnderRetracts_of_shiftExtensionProductIter
    F.eq_zero_of_singleImage ?_ ?_
  · rintro Y ⟨X, ⟨e⟩⟩
    exact ⟨_, ⟨F.mapBoundedSingleIso 0 X ≪≫ e⟩⟩
  · rintro Y ⟨K, ⟨e⟩⟩
    obtain ⟨K, rfl⟩ := TauCeti.HomotopyCategory.Bounded.quotient_obj_surjective K
    obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff C K.obj).1 K.property
    have : K.obj.IsStrictlyLE (a + (b - a).toNat) := K.obj.isStrictlyLE_of_le b _ (by lia)
    exact ⟨(b - a).toNat, a, ObjectProperty.prop_of_iso _ ((shiftFunctor _ a).mapIso e)
      (F.shiftExtensionProductIter_singleImage a _ K.obj K.property)⟩

end Triangulated

/-- **Bounded complexes over an idempotent-complete category are stable under retracts up to
homotopy.** Let `F : C ⥤ D` be a fully faithful additive functor, where `C` has binary biproducts
and split idempotents. The objects of `K(D)` isomorphic to the image of a bounded complex over `C`
are stable under retracts. -/
instance isStableUnderRetracts_essImage_mapHomotopyCategoryBounded_comp_ι
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] :
    (F.mapHomotopyCategoryBounded ⋙
      TauCeti.HomotopyCategory.Bounded.ι D).essImage.IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨K, ⟨e⟩⟩
    -- A bounded complex has a zero term.
    have : HasZeroObject C := by
      obtain ⟨a, _, _, _⟩ := K.exists_isStrictlyGE_isStrictlyLE
      exact ⟨_, CochainComplex.isZero_of_isStrictlyGE K.obj.as a (a - 1) (by lia)⟩
    -- Embed `D` in its additive envelope, whose homotopy category is pretriangulated.
    let J := Mat_.embedding D
    have : HasBinaryBiproducts (Mat_ D) := hasBinaryBiproducts_of_finite_biproducts _
    let α (L : TauCeti.HomotopyCategory.Bounded C) :
        ((F ⋙ J).mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι (Mat_ D)).obj L ≅
          (J.mapHomotopyCategory (.up ℤ)).obj
            ((F.mapHomotopyCategoryBounded ⋙ TauCeti.HomotopyCategory.Bounded.ι D).obj L) :=
      (F ⋙ J).mapHomotopyCategoryBoundedCompι.app L ≪≫
        ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ J)) (.up ℤ)).app L.obj).symm ≪≫
          (J.mapHomotopyCategory (.up ℤ)).mapIso (F.mapHomotopyCategoryBoundedCompι.app L).symm
    obtain ⟨L, ⟨e'⟩⟩ := ((F ⋙ J).isStableUnderRetracts_essImage_of_hasBinaryBiproducts).of_retract
      (r.map (J.mapHomotopyCategory (.up ℤ)))
      ⟨K, ⟨α K ≪≫ (J.mapHomotopyCategory (.up ℤ)).mapIso e⟩⟩
    exact ⟨L, ⟨(J.mapHomotopyCategory (.up ℤ)).preimageIso ((α L).symm ≪≫ e')⟩⟩

end CategoryTheory.Functor
