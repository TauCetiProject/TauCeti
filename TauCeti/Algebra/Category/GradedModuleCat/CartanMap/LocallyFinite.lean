/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
public import TauCeti.Algebra.Category.GradedModuleCat.HomLaurentSupport
public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Semiperfect
import TauCeti.CategoryTheory.ObjectProperty.Retract

/-!
# Hom-finiteness and the Krull–Schmidt property for finite graded projectives

Over a graded algebra with finitely generated homogeneous pieces, graded maps between finite
projectives form a finitely generated module over the coefficient ring. Projectivity splits a
finite graded free cover, so no Noetherian hypothesis on the coefficient ring is needed.
Over an Artinian coefficient ring, finite endomorphism modules make the category of finite graded
projectives Krull–Schmidt.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*, Section 2.3.
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory

universe uk uA

/-! ### Hom-finiteness -/

section HomFinite

variable {k : Type uk} {A : Type uA} [Ring A]

/-- **Graded maps between finite graded projectives over a finite-dimensional algebra form a
finite-dimensional space**, as graded maps between finite-dimensional graded modules. -/
instance [Field k] [Algebra k A] [Module.Finite k A] {𝒜 : ℤ → Submodule k A}
    (X Y : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    Module.Finite k (X ⟶ Y) :=
  Module.Finite.equiv InducedCategory.homLinearEquiv.symm

/-- Graded maps between finite graded projectives over a locally finite graded algebra form a
finitely generated module over the coefficient ring. -/
instance [CommRing k] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    [GradedAlgebra 𝒜] [∀ p, Module.Finite k (𝒜 p)]
    (X Y : (gradedFiniteProjectiveModules 𝒜).FullSubcategory) :
    Module.Finite k (X ⟶ Y) :=
  Module.Finite.equiv InducedCategory.homLinearEquiv.symm

end HomFinite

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
