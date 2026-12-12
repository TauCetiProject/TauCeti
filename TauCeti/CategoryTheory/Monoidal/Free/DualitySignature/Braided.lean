/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Free.DualitySignature.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Signed braiding squares for free rigid word comparisons
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.DualitySignature.FreeRigid

variable {S : DualitySignature} {D : Type*} [Category D] [MonoidalCategory D]
  [BraidedCategory D]

noncomputable section

/-- Shared structural square for both signed crossing cases.
No coupon-compatibility premise is needed: the native wordIso tensor equation
and the two target braiding naturality equations precede the full natural isomorphism. -/
theorem wordIso_hom_comp_signed_braiding
    (F G : S.FreeRigid ⥤ D) [F.Monoidal] [G.Monoidal]
    (e : ∀ c : S.Obj, F.obj (DualitySignature.FreeRigid.of c) ≅
      G.obj (DualitySignature.FreeRigid.of c)) (positive : Bool)
    (X Y : S.FreeRigid) :
    (CategoryTheory.Functor.OplaxMonoidal.δ F X Y ≫
      (if positive then (β_ (F.obj X) (F.obj Y)).hom
        else (β_ (F.obj Y) (F.obj X)).inv) ≫
          CategoryTheory.Functor.LaxMonoidal.μ F Y X) ≫
        (DualitySignature.FreeRigid.wordIso F G e (Y ⊗ X).as).hom =
      (DualitySignature.FreeRigid.wordIso F G e (X ⊗ Y).as).hom ≫
        (CategoryTheory.Functor.OplaxMonoidal.δ G X Y ≫
          (if positive then (β_ (G.obj X) (G.obj Y)).hom
            else (β_ (G.obj Y) (G.obj X)).inv) ≫
              CategoryTheory.Functor.LaxMonoidal.μ G Y X) := by
  have hXY := DualitySignature.FreeRigid.wordIso_tensor_hom F G e
    X Y
  have hYX := DualitySignature.FreeRigid.wordIso_tensor_hom F G e
    Y X
  have hB :
      (if positive then (β_ (F.obj X) (F.obj Y)).hom
        else (β_ (F.obj Y) (F.obj X)).inv) ≫
          ((DualitySignature.FreeRigid.wordIso F G e Y.as).hom ⊗ₘ
            (DualitySignature.FreeRigid.wordIso F G e X.as).hom) =
      ((DualitySignature.FreeRigid.wordIso F G e X.as).hom ⊗ₘ
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom) ≫
          (if positive then (β_ (G.obj X) (G.obj Y)).hom
            else (β_ (G.obj Y) (G.obj X)).inv) := by
    cases positive with
    | false =>
      exact (BraidedCategory.braiding_inv_naturality
        (DualitySignature.FreeRigid.wordIso F G e X.as).hom
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom).symm
    | true =>
      exact (BraidedCategory.braiding_naturality
        (DualitySignature.FreeRigid.wordIso F G e X.as).hom
        (DualitySignature.FreeRigid.wordIso F G e Y.as).hom).symm
  rw [hXY, hYX]
  simpa only [Category.assoc, CategoryTheory.Functor.Monoidal.μ_δ_assoc] using
    congrArg (fun k =>
      CategoryTheory.Functor.OplaxMonoidal.δ F X Y ≫ k ≫
        CategoryTheory.Functor.LaxMonoidal.μ G Y X) hB

end

end TauCeti.DualitySignature.FreeRigid
