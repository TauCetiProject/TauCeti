/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Wide pullbacks of closed subschemes

The scheme-theoretic intersection of a finite family of closed subschemes is their wide pullback
over the ambient scheme. It is defined by the supremum of the corresponding ideal sheaves.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- The wide pullback over `X` of closed subschemes `I : J → X.IdealSheafData` is isomorphic to
the closed subscheme of `⨆ j, I j`. -/
noncomputable def widePullbackSubschemeIso {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) :
    widePullback X (fun j ↦ (I j).subscheme) (fun j ↦ (I j).subschemeι) ≅
      (⨆ j : J, I j).subscheme where
  hom := IsClosedImmersion.lift (⨆ j : J, I j).subschemeι (WidePullback.base _) (by
    rw [ker_subschemeι]; refine iSup_le fun j ↦ ?_
    calc I j = (I j).subschemeι.ker := (ker_subschemeι _).symm
      _ ≤ (WidePullback.π (fun j ↦ (I j).subschemeι) j ≫ (I j).subschemeι).ker :=
          Scheme.Hom.le_ker_comp _ _
      _ = (WidePullback.base (fun j ↦ (I j).subschemeι)).ker := by rw [WidePullback.π_arrow])
  inv := WidePullback.lift (⨆ j : J, I j).subschemeι
    (fun j ↦ inclusion (le_iSup I j))
    (fun _ ↦ inclusion_subschemeι _)
  hom_inv_id := by
    ext1
    · rename_i j; rw [← cancel_mono (I j).subschemeι]; simp [WidePullback.π_arrow]
    · simp
  inv_hom_id := by rw [← cancel_mono (⨆ j : J, I j).subschemeι]; simp

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_hom_subschemeι {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) : (widePullbackSubschemeIso I).hom ≫ (⨆ j : J, I j).subschemeι =
      WidePullback.base _ := IsClosedImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_inv_base {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) : (widePullbackSubschemeIso I).inv ≫ WidePullback.base _ =
      (⨆ j : J, I j).subschemeι := by simp [widePullbackSubschemeIso]

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_inv_π {X : Scheme.{u}} {J : Type} [Fintype J]
    (I : J → X.IdealSheafData) (j : J) :
    (widePullbackSubschemeIso I).inv ≫ WidePullback.π _ j = inclusion (le_iSup I j) := by
  simp [widePullbackSubschemeIso]

end AlgebraicGeometry.Scheme.IdealSheafData
