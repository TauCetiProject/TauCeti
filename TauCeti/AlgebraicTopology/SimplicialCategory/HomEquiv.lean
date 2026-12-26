/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-! # Vertices and global elements in a simplicial category -/

public section

open CategoryTheory SimplicialCategory Simplicial

variable {C : Type*} [Category* C] [SimplicialCategory C] in
/-- The vertex of a simplicial morphism is obtained from its enriched global element. -/
lemma CategoryTheory.SimplicialCategory.homEquiv'_apply (K L : C) (f : K ⟶ L) :
    homEquiv' K L f = SSet.unitHomEquiv _ (eHomEquiv SSet f) := (rfl)
