/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Group.Submonoid.Finiteness
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
public import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Gordan's lemma for dual semigroups

The integral characters nonnegative on a lattice-rational cone form a finitely generated
additive monoid. Neither salience nor regularity is needed. This gives finite monomial
generating families for the coordinate rings of arbitrary affine toric cones.

A character is in the dual semigroup if and only if it is nonnegative on a finite lattice generating
family of the cone. So the dual semigroup is the set of solutions of finitely many integral linear
inequalities on the character lattice, which is finitely generated, and
`AddSubmonoid.fg_iInf_comap_nonneg` proves that it is finitely generated.

## Main declarations

* `TauCeti.Toric.IsLatticeRational.fg_dualSemigroup`: Gordan's lemma without salience.
* `TauCeti.Toric.IsToricCone.fg_dualSemigroup`: the dual semigroup of every toric cone is
  finitely generated.

## References

* W. Fulton, *Introduction to Toric Varieties*, §1.2, Proposition 1.
* D. Cox, J. Little and H. Schenck, *Toric Varieties*, §1.2, Proposition 1.2.17.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- **Gordan's lemma.** The dual semigroup of a lattice-rational cone in an integral lattice is
finitely generated. Salience is not required. -/
theorem IsLatticeRational.fg_dualSemigroup (hσ : IsLatticeRational i σ)
    (hi : IsIntegralLattice i) : AddMonoid.FG (dualSemigroup hi σ) := by
  apply (AddMonoid.fg_iff_addSubmonoid_fg _).mpr
  have := hi.free
  have := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  let e := (addMonoidHomLequivInt ℤ).trans b.dualBasis.equivFun
  have : AddMonoid.FG (N →+ ℤ) := (isAddFG_congr e.toAddEquiv).mpr inferInstance
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.mp hσ
  convert AddSubmonoid.fg_iInf_comap_nonneg fun a : s ↦ AddMonoidHom.eval a.val
  ext m
  rw [mem_dualSemigroup_hull_image]
  simp [AddSubmonoid.mem_iInf]

/-- The dual semigroup of every toric cone in an integral lattice is finitely generated. -/
theorem IsToricCone.fg_dualSemigroup (hσ : IsToricCone i σ) (hi : IsIntegralLattice i) :
    AddMonoid.FG (dualSemigroup hi σ) :=
  hσ.rational.fg_dualSemigroup hi

end TauCeti.Toric
