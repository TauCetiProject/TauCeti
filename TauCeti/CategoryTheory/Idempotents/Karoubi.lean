/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Mat
public import TauCeti.CategoryTheory.Functor.SummandDense
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Limits, retracts and biproducts in the idempotent completion

* The embedding `toKaroubi` preserves all limits and colimits.
* `CategoryTheory.Idempotents.Karoubi.retractClosure_essImage_toKaroubi_eq_top`: every object of
  `Karoubi C` is a retract of an object of `C`, and in the additive case it is a direct summand of
  one (`CategoryTheory.Idempotents.Karoubi.isSummandDense_toKaroubi`).
* `CategoryTheory.Idempotents.Karoubi.retract_i_eq_decompId_i` and
  `CategoryTheory.Idempotents.Karoubi.retract_r_eq_decompId_p` identify the maps exhibiting
  `P` as a retract of `(toKaroubi C).obj P.X` with `P.decompId_i` and `P.decompId_p`.
* `CategoryTheory.Idempotents.Karoubi.toKaroubi_map_hom_f`: the underlying morphism of
  `f : P ⟶ Q`, as a composite through `P` and `Q`.
* `CategoryTheory.Idempotents.Karoubi.exists_sum_comp_eq_id_toKaroubi_embedding`: every object of
  `Karoubi (Mat_ C)` is a retract of a finite sum of objects of `C`.
* `HasZeroObject (Karoubi C)` when `C` has a zero object or is nonempty with zero morphisms.
* For preadditive `C`, a binary biproduct of `P.X` and `Q.X` gives one of `P` and `Q`.
  Thus binary biproducts in `C` give binary biproducts in `Karoubi C`, and even finite
  biproducts when `Karoubi C` has a zero object, in particular when `C` is nonempty.
-/

public section

namespace CategoryTheory

open Limits Idempotents

universe w w'

variable {C : Type*} [Category* C]

namespace Idempotents

section Limits

/-- The embedding `toKaroubi` preserves all limits. -/
instance {J : Type*} [Category* J] (K : J ⥤ C) : PreservesLimit K (toKaroubi C) where
  preserves {c} hc := ⟨{
    lift s := ⟨hc.lift ⟨s.pt.X,
        { app j := (s.π.app j).f
          naturality j j' f := by simpa using (congrArg Karoubi.Hom.f (s.w f)).symm }⟩,
      -- The lift is compatible with the idempotent of `s.pt` by uniqueness.
      by simpa using hc.hom_ext fun j ↦ by simp⟩
    fac s j := by
      ext
      simp
    uniq s m hm := by
      ext
      exact hc.hom_ext fun j ↦ by simpa using congrArg Karoubi.Hom.f (hm j) }⟩

/-- The embedding `toKaroubi` preserves all colimits. -/
instance {J : Type*} [Category* J] (K : J ⥤ C) : PreservesColimit K (toKaroubi C) where
  preserves {c} hc := ⟨{
    desc s := ⟨hc.desc ⟨s.pt.X,
        { app j := (s.ι.app j).f
          naturality j j' f := by simpa using congrArg Karoubi.Hom.f (s.w f) }⟩,
      -- The descent is compatible with the idempotent of `s.pt` by uniqueness.
      by simpa using hc.hom_ext fun j ↦ by simp⟩
    fac s j := by
      ext
      simp
    uniq s m hm := by
      ext
      exact hc.hom_ext fun j ↦ by simpa using congrArg Karoubi.Hom.f (hm j) }⟩

instance {J : Type*} [Category* J] : PreservesLimitsOfShape J (toKaroubi C) where

instance {J : Type*} [Category* J] : PreservesColimitsOfShape J (toKaroubi C) where

instance : PreservesLimitsOfSize.{w, w'} (toKaroubi C) where

instance : PreservesColimitsOfSize.{w, w'} (toKaroubi C) where

end Limits

namespace Karoubi

/-- The inclusion of the canonical retract is the Karoubi decomposition inclusion. -/
@[simp]
theorem retract_i_eq_decompId_i (P : Karoubi C) : P.retract.i = P.decompId_i :=
  rfl

/-- The projection of the canonical retract is the Karoubi decomposition projection. -/
@[simp]
theorem retract_r_eq_decompId_p (P : Karoubi C) : P.retract.r = P.decompId_p :=
  rfl

/-- The underlying morphism `X ⟶ Y` of a morphism `f : (X, p) ⟶ (Y, q)` is the projection of `X` to
`(X, p)`, followed by `f` and by the inclusion of `(Y, q)` in `Y`. -/
theorem toKaroubi_map_hom_f {P Q : Karoubi C} (f : P ⟶ Q) :
    (toKaroubi C).map f.f = P.decompId_p ≫ f ≫ Q.decompId_i := by
  ext
  simp

/-- Every object of the idempotent completion is a retract of an object of `C`: the object
`(X, p)` is a retract of `X`. -/
theorem retractClosure_essImage_toKaroubi_eq_top :
    (toKaroubi C).essImage.retractClosure = ⊤ :=
  top_le_iff.1 fun P _ ↦ ⟨_, (toKaroubi C).obj_mem_essImage P.X, ⟨P.retract⟩⟩

/-- In a nonempty category with zero morphisms, the zero idempotent on any object gives a
zero object of the idempotent completion. Compatibility with this idempotent forces every
morphism to or from it to have underlying map zero. -/
instance [Nonempty C] [HasZeroMorphisms C] : HasZeroObject (Karoubi C) := by
  obtain ⟨X⟩ := ‹Nonempty C›
  refine ⟨⟨⟨X, 0, by simp⟩, ?_, ?_⟩⟩
  · intro P
    refine ⟨⟨⟨0, by simp⟩, fun f ↦ ?_⟩⟩
    ext
    simpa using (p_comp f).symm
  · intro P
    refine ⟨⟨⟨0, by simp⟩, fun f ↦ ?_⟩⟩
    ext
    simpa using (comp_p f).symm

/-- A zero object in `C` supplies both an object and zero morphisms for the construction above. -/
instance [HasZeroObject C] : HasZeroObject (Karoubi C) := by
  obtain ⟨Z, hZ⟩ := ‹HasZeroObject C›
  have : Nonempty C := ⟨Z⟩
  let _ : HasZeroMorphisms C := hZ.hasZeroMorphisms
  infer_instance

section Biproducts

variable [Preadditive C]

/-- Two objects of `Karoubi C` have a binary biproduct whenever their underlying objects in `C`
do. -/
instance {P Q : Karoubi C} [HasBinaryBiproduct P.X Q.X] : HasBinaryBiproduct P Q :=
  hasBinaryBiproduct_of_total
    { pt := ⟨P.X ⊞ Q.X, biprod.map P.p Q.p, by ext <;> simp⟩
      fst := ⟨biprod.fst ≫ P.p, by simp⟩
      snd := ⟨biprod.snd ≫ Q.p, by simp⟩
      inl := ⟨P.p ≫ biprod.inl, by simp⟩
      inr := ⟨Q.p ≫ biprod.inr, by simp⟩
      inl_fst := by ext; simp
      inl_snd := by ext; simp
      inr_fst := by ext; simp
      inr_snd := by ext; simp }
    (by ext <;> simp)

/-- The idempotent completion of a preadditive category with binary biproducts has binary
biproducts. -/
instance [HasBinaryBiproducts C] : HasBinaryBiproducts (Karoubi C) where
  has_binary_biproduct _ _ := inferInstance

/-- The embedding `toKaroubi` is summand-dense: the object `(X, p)` is complemented in `X` by
`(X, 1 - p)`. -/
instance isSummandDense_toKaroubi [HasBinaryBiproducts C] : (toKaroubi C).IsSummandDense where
  exists_biprod_mem_essImage P := ⟨P.complement, P.X, ⟨(decomposition P).symm⟩⟩

/-- Binary biproducts in `C` give finite biproducts in `Karoubi C` once the completion has a
zero object. Asking for the zero object in the completion lets instance search use either
`Nonempty C` or `HasZeroObject C`. -/
instance (priority := 100) [HasBinaryBiproducts C] [HasZeroObject (Karoubi C)] :
    HasFiniteBiproducts (Karoubi C) :=
  TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts

end Biproducts

/-- **Every object of the idempotent completion of the matrix category of `C` is a retract of a
finite sum of objects of `C`**: the object `(X, p)` is a retract of `X`, which is the sum of its
entries `X.X i`. -/
theorem exists_sum_comp_eq_id_toKaroubi_embedding [Preadditive C] (Y : Karoubi (Mat_ C)) :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → C)
      (p : ∀ i, Y ⟶ (toKaroubi _).obj ((Mat_.embedding C).obj (Z i)))
      (q : ∀ i, (toKaroubi _).obj ((Mat_.embedding C).obj (Z i)) ⟶ Y), ∑ i, p i ≫ q i = 𝟙 Y := by
  let F (i : Y.X.ι) := (Mat_.embedding C).obj (Y.X.X i)
  let e : Y.X ≅ ⨁ F := Mat_.isoBiproductEmbedding Y.X
  refine ⟨Y.X.ι, inferInstance, Y.X.X,
    fun i ↦ Y.decompId_i ≫ (toKaroubi _).map (e.hom ≫ biproduct.π F i),
    fun i ↦ (toKaroubi _).map (biproduct.ι F i ≫ e.inv) ≫ Y.decompId_p, ?_⟩
  have : ∑ i, (e.hom ≫ biproduct.π F i) ≫ biproduct.ι F i ≫ e.inv = 𝟙 Y.X := by
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    simp only [Category.assoc, ← Preadditive.comp_sum, biproduct.total, Category.comp_id,
      e.hom_inv_id]
  calc _ = Y.decompId_i ≫ (toKaroubi _).map
        (∑ i, (e.hom ≫ biproduct.π F i) ≫ biproduct.ι F i ≫ e.inv) ≫ Y.decompId_p := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 Y := by
        rw [this, Functor.map_id]
        simp

end Karoubi

end Idempotents

end CategoryTheory
