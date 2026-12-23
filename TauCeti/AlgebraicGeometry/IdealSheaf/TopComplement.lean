/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Complement of the unit ideal sheaf

The open immersion from the complement of the empty closed subscheme is an isomorphism.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

instance isIso_topCompl_ι (X : Scheme.{u}) :
    IsIso (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) := by
  have h : (⊤ : X.IdealSheafData).support.compl = ⊤ := by
    ext x
    simp [Scheme.IdealSheafData.support_top]
  rw [h]
  exact X.topIso.isIso_hom

end AlgebraicGeometry.Scheme
