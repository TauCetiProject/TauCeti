/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType

/-!
# Finite type for ideal sheaf modules

An ideal sheaf is of finite type precisely when its ideal on each affine open is finitely
generated. This translates between the module criterion and affine ideal calculations,
including finite generation of image ideals.
-/

public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- An ideal sheaf is a finite-type module exactly when its ideals on affine opens are
finitely generated. This is the ideal-sheaf specialization of
`Scheme.Modules.isFiniteType_iff_finite_sections`. -/
theorem isFiniteType_sheaf_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.sheaf.IsFiniteType ↔ ∀ U : X.affineOpens, (I.ideal U).FG := by
  rw [Scheme.Modules.isFiniteType_iff_finite_sections]
  have h (U : X.affineOpens) :
      Module.Finite Γ(X, U.val) Γ(I.sheaf, U.val) ↔ (I.ideal U).FG := by
    rw [Module.Finite.equiv_iff (I.sheafSectionsEquiv U.val), I.sections_eq_ideal U,
      Module.Finite.iff_fg]
    rfl
  exact ⟨fun H U ↦ (h U).mp (H U.val U.property),
    fun H U hU ↦ (h ⟨U, hU⟩).mpr (H ⟨U, hU⟩)⟩

end AlgebraicGeometry.Scheme.IdealSheafData
