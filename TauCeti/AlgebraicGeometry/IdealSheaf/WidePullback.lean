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

The scheme-theoretic intersection of a family of closed subschemes is their wide pullback
over the ambient scheme. It is defined by the supremum of the corresponding ideal sheaves.
-/

public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {J : Type v} (I : J → X.IdealSheafData)

/-- The wide pullback cone over `X` with vertex `(⨆ j, I j).subscheme` and legs
`inclusion (le_iSup I j)`. -/
noncomputable abbrev widePullbackCone : WidePullbackCone (fun j : J ↦ (I j).subschemeι) :=
  WidePullbackCone.mk (⨆ j : J, I j).subschemeι (fun j ↦ inclusion (le_iSup I j))
    (fun _ ↦ inclusion_subschemeι _)

/-- The cone `widePullbackCone I` is limiting: `(⨆ j, I j).subscheme` is the wide pullback
of the closed subschemes `(I j).subscheme` over `X`. -/
noncomputable def isLimitWidePullbackCone : IsLimit (widePullbackCone I) :=
  let liftCone : ∀ s : WidePullbackCone (fun j : J ↦ (I j).subschemeι),
      s.pt ⟶ (⨆ j : J, I j).subscheme := fun s ↦
    IsClosedImmersion.lift (⨆ j : J, I j).subschemeι s.base (by
      rw [ker_subschemeι]
      refine iSup_le fun j ↦ ?_
      calc I j = (I j).subschemeι.ker := (ker_subschemeι _).symm
        _ ≤ (s.π j ≫ (I j).subschemeι).ker := Scheme.Hom.le_ker_comp _ _
        _ = s.base.ker := by rw [s.condition j])
  WidePullbackCone.IsLimit.mk (widePullbackCone I) liftCone
    (fun s ↦ IsClosedImmersion.lift_fac (⨆ j : J, I j).subschemeι s.base _)
    (fun s j ↦ by
      dsimp only [widePullbackCone, WidePullbackCone.mk, WidePullbackShape.mkCone,
        WidePullbackCone.π]
      rw [← cancel_mono (I j).subschemeι, Category.assoc, inclusion_subschemeι]
      exact (IsClosedImmersion.lift_fac (⨆ j : J, I j).subschemeι s.base _).trans
        (s.condition j).symm)
    (fun s m hm _ ↦ by
      dsimp only [widePullbackCone, WidePullbackCone.mk, WidePullbackShape.mkCone,
        WidePullbackCone.π] at m hm ⊢
      rw [← cancel_mono (⨆ j : J, I j).subschemeι]
      exact hm.trans (IsClosedImmersion.lift_fac (⨆ j : J, I j).subschemeι s.base _).symm)

instance hasWidePullback_subschemeι :
    HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι) :=
  ⟨⟨_, isLimitWidePullbackCone I⟩⟩

/-- The wide pullback over `X` of closed subschemes `I : J → X.IdealSheafData` is isomorphic to
the closed subscheme of `⨆ j, I j`. -/
noncomputable def widePullbackSubschemeIso
    [HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι)] :
    widePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι) ≅
      (⨆ j : J, I j).subscheme :=
  (limit.isLimit _).conePointUniqueUpToIso (isLimitWidePullbackCone I)

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_hom_subschemeι
    [HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι)] :
    (widePullbackSubschemeIso I).hom ≫ (⨆ j : J, I j).subschemeι =
      WidePullback.base (fun j : J ↦ (I j).subschemeι) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitWidePullbackCone I)
    (none : WidePullbackShape J)

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_hom_inclusion
    [HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι)] (j : J) :
    (widePullbackSubschemeIso I).hom ≫ inclusion (le_iSup I j) =
      WidePullback.π (fun j : J ↦ (I j).subschemeι) j :=
  IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (isLimitWidePullbackCone I)
    (some j : WidePullbackShape J)

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_inv_base
    [HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι)] :
    (widePullbackSubschemeIso I).inv ≫ WidePullback.base (fun j : J ↦ (I j).subschemeι) =
      (⨆ j : J, I j).subschemeι :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitWidePullbackCone I)
    (none : WidePullbackShape J)

@[reassoc (attr := simp)]
theorem widePullbackSubschemeIso_inv_π
    [HasWidePullback X (fun j : J ↦ (I j).subscheme) (fun j : J ↦ (I j).subschemeι)] (j : J) :
    (widePullbackSubschemeIso I).inv ≫ WidePullback.π (fun j : J ↦ (I j).subschemeι) j =
      inclusion (le_iSup I j) :=
  IsLimit.conePointUniqueUpToIso_inv_comp (limit.isLimit _) (isLimitWidePullbackCone I)
    (some j : WidePullbackShape J)

end AlgebraicGeometry.Scheme.IdealSheafData
