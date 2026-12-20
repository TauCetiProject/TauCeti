/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk

/-!
# Stalks of Fitting ideal sheaves

Taking the stalk of a Fitting ideal sheaf gives the Fitting ideal of the stalk module.
This identifies local algebraic invariants of a coherent sheaf with the stalk ideals of its
globally defined Fitting ideal sheaves.

## References

* The Stacks Project, Tags 0C3C and 07ZA (Fitting ideals and base change).
-/

public section

open AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X : Scheme.{u}}

/-- The stalk of the Fitting ideal sheaf of a quasi-coherent module of finite type is the
Fitting ideal of its stalk module, over the original local ring. -/
@[simp]
theorem stalkIdeal_fittingIdeal (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (n : ℕ) (x : X) :
    (M.fittingIdeal (fun U ↦ finite_sections_of_isAffineOpen _ U.val U.property) n).stalkIdeal x =
      TauCeti.fittingIdeal (X.presheaf.stalk x) (M.presheaf.stalk x) n := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  have := M.finite_sections_of_isAffineOpen U hU
  let := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  let := M.moduleSectionStalk (⟨x, hxU⟩ : U)
  let := M.isScalarTower_sectionStalk (⟨x, hxU⟩ : U)
  rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, fittingIdeal_ideal]
  exact (M.isBaseChange_germₗ ⟨x, hxU⟩ hU).fittingIdeal_eq_map n |>.symm

end AlgebraicGeometry.Scheme.Modules
