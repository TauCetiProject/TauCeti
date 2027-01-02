/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
public import TauCeti.CategoryTheory.Linear.FullSubcategory.Finite
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# The Krull–Schmidt property for finite graded projectives

Over an Artinian coefficient ring, the category of finite graded projectives is Krull–Schmidt if its
endomorphism modules are finitely generated.

This holds over a graded algebra with finitely generated homogeneous pieces: graded maps between
finite projectives then form a finitely generated module over the coefficient ring, by
`TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite`, and this passes to the full subcategory of
finite graded projectives by `CategoryTheory.ObjectProperty.finite_hom`.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory

universe uk uA

/-! ### The Krull–Schmidt property -/

/-- Finite graded projectives with finite endomorphism modules over an Artinian coefficient
ring form a Krull–Schmidt category. In particular, `IsKrullSchmidt.exists_iso_biproduct` gives
finite decompositions into objects with local endomorphism rings. -/
instance {k : Type uk} [CommRing k] [IsArtinianRing k] {A : Type uA} [Ring A] [Algebra k A]
    {𝒜 : ℤ → Submodule k A}
    [∀ X : (gradedFiniteProjectiveModules 𝒜).FullSubcategory, Module.Finite k (X ⟶ X)] :
    IsKrullSchmidt (gradedFiniteProjectiveModules 𝒜).FullSubcategory :=
  isKrullSchmidt_of_module_finite (C := (gradedFiniteProjectiveModules 𝒜).FullSubcategory) k

end TauCeti
