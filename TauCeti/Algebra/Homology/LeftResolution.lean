/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.LeftResolution.Basic

/-!
# The augmentation of a functorial left resolution

Let `ι : C ⥤ A` be a fully faithful functor to an abelian category and `Λ : LeftResolution ι`.
Mathlib attaches to `X : A` a chain complex `Λ.chainComplex X` in `C`, functorial in `X`, and shows
that its image in `A` is exact in positive degrees. This file adds degree zero: the image of the
complex is augmented towards `X`, naturally in `X`, by an epimorphism whose kernel is the image of
the first differential.

## Main declarations

* `CategoryTheory.Abelian.LeftResolution.augmentation`: the augmentation.
* `CategoryTheory.Abelian.LeftResolution.exact_augmentation`: exactness at the degree zero term.
-/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Abelian.LeftResolution

variable {A C : Type*} [Category* C] [Category* A] {ι : C ⥤ A} (Λ : LeftResolution ι)
  [ι.Full] [ι.Faithful] [HasZeroMorphisms C] [Abelian A] (X : A) {Y : A}

/-- The augmentation of the resolution `Λ.chainComplex X` towards `X`. -/
def augmentation : ι.obj ((Λ.chainComplex X).X 0) ⟶ X :=
  ι.map (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X

/-- The augmentation is the epimorphism `Λ.π.app X`, up to the identification of the degree zero
term of the resolution with `Λ.F.obj X`. -/
theorem augmentation_def :
    Λ.augmentation X = ι.map (Λ.chainComplexXZeroIso X).hom ≫ Λ.π.app X := (rfl)

/-- The augmentation of the resolution is an epimorphism. -/
instance : Epi (Λ.augmentation X) := by
  rw [augmentation_def]
  infer_instance

/-- The first differential of the resolution composes to zero with the augmentation. -/
@[reassoc (attr := simp)]
theorem map_d_comp_augmentation : ι.map ((Λ.chainComplex X).d 1 0) ≫ Λ.augmentation X = 0 := by
  simp [map_chainComplex_d_1_0, augmentation_def]

/-- The resolution is exact at its degree zero term. -/
theorem exact_augmentation : (ShortComplex.mk _ _ (Λ.map_d_comp_augmentation X)).Exact := by
  -- Up to isomorphisms, the first differential is `Λ.F.obj (ker π) ↠ ker π ↪ Λ.F.obj X`.
  let S := ShortComplex.mk _ _ (kernel.condition (Λ.π.app X))
  have hS : S.Exact := S.exact_of_f_is_kernel (kernelIsKernel _)
  let φ : ShortComplex.mk _ _ (Λ.map_d_comp_augmentation X) ⟶ S :=
    { τ₁ := ι.map (Λ.chainComplexXOneIso X).hom ≫ Λ.π.app _
      τ₂ := ι.map (Λ.chainComplexXZeroIso X).hom
      τ₃ := 𝟙 X
      comm₁₂ := by simp [S, map_chainComplex_d_1_0]
      comm₂₃ := by simp [S, augmentation_def] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hS

variable {X} in
/-- The augmentation is natural. -/
@[reassoc]
theorem map_chainComplexMap_f_zero_comp_augmentation (f : X ⟶ Y) :
    ι.map ((Λ.chainComplexMap f).f 0) ≫ Λ.augmentation Y = Λ.augmentation X ≫ f := by
  simp [augmentation_def]

end CategoryTheory.Abelian.LeftResolution
