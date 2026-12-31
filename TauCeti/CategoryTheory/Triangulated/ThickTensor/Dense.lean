/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.ThickTensor.Prime.Basic
import TauCeti.CategoryTheory.ObjectProperty.Map
import TauCeti.CategoryTheory.Triangulated.Dense

/-!
# Extension of thick tensor ideals along a dense full subcategory

Let `F : C ⥤ D` be a full monoidal triangle functor such that every object of `D` is a retract of
an object in the image of `F`. This file proves that the retracts of the images of the objects of a
thick tensor ideal of `C` form a thick tensor ideal of `D`. If `F` is moreover faithful and `D` is
braided, with additive functors `X ⊗ -` that commute with the shifts, then a prime ideal of `C`
extends in this way to a prime ideal of `D`.

## Main declarations

* `CategoryTheory.ObjectProperty.isThickTensorIdeal_retractClosure_map`: the extension of a thick
  tensor ideal;
* `CategoryTheory.ObjectProperty.isPrimeThickTensorIdeal_retractClosure_map`: the extension of a
  prime.

## References

* P. Balmer, *The spectrum of prime ideals in tensor triangulated categories*,
  J. Reine Angew. Math. 588 (2005), Proposition 3.13.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits MonoidalCategory Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [MonoidalCategory C] [MonoidalCategory D]
  (P : ObjectProperty C) (F : C ⥤ D) [F.Monoidal] [F.CommShift ℤ] [F.IsTriangulated] [F.Full]

/-- Let `F : C ⥤ D` be a full monoidal triangle functor such that every object of `D` is a retract
of an object in the image of `F`. Then the retracts of the images of the objects of a thick tensor
ideal of `C` form a thick tensor ideal of `D`. -/
lemma isThickTensorIdeal_retractClosure_map [P.IsThickTensorIdeal]
    (hF : F.essImage.retractClosure = ⊤) : (P.map F).retractClosure.IsThickTensorIdeal := by
  refine .mk' _ fun Y Z ⟨_, ⟨X, hX, ⟨i⟩⟩, ⟨r⟩⟩ ↦ ?_
  obtain ⟨W, ⟨s⟩⟩ := (F.prop_retractClosure_essImage_iff (Y := Y)).1 (hF ▸ trivial)
  -- `Y ⊗ Z` is a retract of `F.obj W ⊗ F.obj X`.
  exact prop_retractClosure (P.prop_map_obj F (prop_tensor_of_tensorLE_top W hX))
    (((r.trans i.symm.retract).map (tensorLeft Y)).trans
      ((s.map (tensorRight (F.obj X))).trans (Functor.Monoidal.μIso F W X).retract))

/-- Let `D` be braided, with additive functors `X ⊗ -` that commute with the shifts, and let
`F : C ⥤ D` be a fully faithful monoidal triangle functor such that every object of `D` is a retract
of an object in the image of `F`. Then the retracts of the images of the objects of a prime thick
tensor ideal of `C` form a prime thick tensor ideal of `D`. -/
theorem isPrimeThickTensorIdeal_retractClosure_map [F.Faithful] [BraidedCategory D]
    [∀ X : D, (tensorLeft X).CommShift ℤ] [∀ X : D, (tensorLeft X).Additive]
    [P.IsPrimeThickTensorIdeal] (hF : F.essImage.retractClosure = ⊤) :
    (P.map F).retractClosure.IsPrimeThickTensorIdeal := by
  have := P.isThickTensorIdeal_retractClosure_map F hF
  -- Every `X` can be replaced by `X ⊞ X⟦1⟧`, which is in the image of `F`, also after `Y ⊗ -`.
  have key (X : D) : ∃ W : C, ∀ (G : D ⥤ D) [G.Additive] [G.CommShift ℤ],
      (P.map F).retractClosure (G.obj (F.obj W)) ↔ (P.map F).retractClosure (G.obj X) := by
    obtain ⟨W, ⟨e⟩⟩ := F.essImage.prop_biprod_shift_one_of_retractClosure (X := X) (hF ▸ trivial)
    refine ⟨W, fun G _ _ ↦ ?_⟩
    have := preservesBinaryBiproducts_of_preservesBiproducts G
    rw [← (P.map F).retractClosure.prop_biprod_shift_one_iff (X := G.obj X)]
    exact prop_iff_of_iso _ (G.mapIso e ≪≫ G.mapBiprod _ _ ≪≫
      biprod.mapIso (Iso.refl _) ((G.commShiftIso (1 : ℤ)).app X))
  refine ⟨fun h ↦ P.not_prop_unit ?_, fun {X Y} h ↦ ?_⟩
  · rw [← P.prop_retractClosure_map_obj_iff F, h]
    trivial
  · obtain ⟨V, hV⟩ := key X
    obtain ⟨W, hW⟩ := key Y
    have hV' : P V ↔ (P.map F).retractClosure X := by simpa using hV (𝟭 D)
    have hW' : P W ↔ (P.map F).retractClosure Y := by simpa using hW (𝟭 D)
    refine (IsPrimeThickTensorIdeal.prop_or_prop ((P.prop_retractClosure_map_obj_iff F).1
      (prop_of_iso _ (Functor.Monoidal.μIso F V W) ?_))).imp hV'.1 hW'.1
    have h₁ : (P.map F).retractClosure (Y ⊗ F.obj V) :=
      (hV (tensorLeft Y)).2 (prop_of_iso _ (β_ X Y) h)
    exact (hW (tensorLeft (F.obj V))).2 (prop_of_iso _ (β_ Y (F.obj V)) h₁)

end CategoryTheory.ObjectProperty
