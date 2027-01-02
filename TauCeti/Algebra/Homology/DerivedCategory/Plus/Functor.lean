/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Localization of bounded below shifted morphisms

In an abelian category with a derived category, localization of shifted morphisms of bounded
below cochain complexes commutes with inclusion into the unbounded categories.
-/

public section

open CategoryTheory DerivedCategory

namespace CategoryTheory.ShiftedHom

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Localizing a shifted morphism and then including it into the derived category agrees with
first including it into the category of cochain complexes and then localizing. -/
@[simp]
lemma map_Q_map_ι {K L : CochainComplex.Plus C} {i : ℤ} (f : ShiftedHom K L i) :
    (f.map Plus.Q).map Plus.ι = (f.map (CochainComplex.Plus.ι C)).map DerivedCategory.Q := by
  have h := f.map_naturality (Plus.QCompιIso C).hom
  simpa [ShiftedHom.comp_map, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, Plus.Q] using h

end CategoryTheory.ShiftedHom
