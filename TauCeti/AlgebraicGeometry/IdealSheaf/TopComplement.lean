/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Complement of the unit ideal sheaf

The complement of the empty closed subscheme canonically identifies with the whole scheme.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The canonical isomorphism identifying the complement of the empty closed subscheme `V(⊤)`
with `X`. -/
noncomputable def topComplIso (X : Scheme.{u}) :
    ((⊤ : X.IdealSheafData).support.compl : Scheme.{u}) ≅ X :=
  X.isoOfEq (by ext x; simp [Scheme.IdealSheafData.support_top]) ≪≫ X.topIso

@[simp]
lemma topComplIso_hom (X : Scheme.{u}) :
    (topComplIso X).hom = Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl := by
  rw [topComplIso, Iso.trans_hom, Scheme.topIso_hom, Scheme.isoOfEq_hom_ι]

instance isIso_topCompl_ι (X : Scheme.{u}) :
    IsIso (Scheme.Opens.ι (⊤ : X.IdealSheafData).support.compl) := by
  rw [← topComplIso_hom]
  infer_instance

end AlgebraicGeometry.Scheme
