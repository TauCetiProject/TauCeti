/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Values of sections of a group scheme at a point of the base

Two sections of a scheme over `S` have the same value at a point `s` of `S` exactly when they have
the same restriction to `Spec κ(s)`
(`TauCeti.AlgebraicGeometry.left_apply_eq_iff_comp_eq`), and restriction is a homomorphism for the
group laws on points. So relations between the values at `s` of sections of a group scheme `G` can
be checked in the group of `κ(s)`-points of `G`:

* `TauCeti.GroupScheme.left_apply_eq_inv_left_apply_iff`: a section `P` and its inverse have the
  same value at `s` exactly when `P ^ 2` meets the unit section at `s`.
* `TauCeti.GroupScheme.pow_left_apply_eq_one_of_left_apply_eq_one`: where a section meets the unit
  section, so do its powers.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S}

/-- **A section and its inverse have the same value at `s` exactly when the square of the section
meets the unit section at `s`.** -/
theorem left_apply_eq_inv_left_apply_iff [GrpObj G] (P : 𝟙_ (Over S) ⟶ G) (s : S) :
    P.left s = P⁻¹.left s ↔ (P ^ 2).left s = (1 : 𝟙_ (Over S) ⟶ G).left s := by
  rw [left_apply_eq_iff_comp_eq, left_apply_eq_iff_comp_eq, GrpObj.comp_inv, comp_pow, comp_one,
    pow_two, mul_eq_one_iff_eq_inv]

/-- If a section of a monoid scheme meets the unit section at `s`, so do its powers. -/
theorem pow_left_apply_eq_one_of_left_apply_eq_one [MonObj G] {P : 𝟙_ (Over S) ⟶ G} {s : S}
    (hP : P.left s = (1 : 𝟙_ (Over S) ⟶ G).left s) (n : ℕ) :
    (P ^ n).left s = (1 : 𝟙_ (Over S) ⟶ G).left s := by
  rw [left_apply_eq_iff_comp_eq, comp_one] at hP ⊢
  rw [comp_pow, hP, one_pow]

end TauCeti.GroupScheme
