/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.CartanMap.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.LocallyFinite
public import TauCeti.Algebra.Category.GradedModuleCat.HomLaurentSupport

/-!
# Hom-finiteness for finite graded projectives

Over a graded algebra with finitely generated homogeneous pieces, graded maps between finite
projectives form a finitely generated module over the coefficient ring. Projectivity splits a
finite graded free cover, so no Noetherian hypothesis on the coefficient ring is needed.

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
    Module.Finite k (X ⟶ Y) := by
  have := (gradedFiniteProjectiveModules_iff.1 X.property).1
  have := (gradedFiniteProjectiveModules_iff.1 Y.property).1
  obtain ⟨I, hI, d, π, hπ⟩ := GradedModuleCat.exists_finite_free_surjection X.obj
  have : Epi π := (GradedModuleCat.epi_iff_surjective π).2 hπ
  let σ := Projective.factorThru (𝟙 X.obj) π
  have hσ : σ ≫ π = 𝟙 X.obj := Projective.factorThru_comp _ _
  have : Module.Finite k (GradedModuleCat.free 𝒜 d ⟶ Y.obj) :=
    Module.Finite.equiv (GradedModuleCat.freeHomEquiv Y.obj).symm
  have : Module.Finite k (X.obj ⟶ Y.obj) := Module.Finite.of_surjective
    (Linear.leftComp k Y.obj σ) fun f ↦ ⟨π ≫ f, by
      change σ ≫ (π ≫ f) = f
      rw [← Category.assoc, hσ, Category.id_comp]⟩
  exact Module.Finite.equiv InducedCategory.homLinearEquiv.symm

end HomFinite

end TauCeti
