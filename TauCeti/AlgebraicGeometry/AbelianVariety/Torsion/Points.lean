/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The geometric points of the torsion of an abelian variety

For an integer `n`, the points over the separable closure of the scheme-theoretic `n`-torsion
`A[n]` of an abelian variety `A` form the `n`-torsion subgroup of the geometric points of `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.torsionPointsEquiv`). This specializes
`TauCeti.GroupScheme.torsionPointsMulEquiv` and is written additively.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The points of the scheme-theoretic `n`-torsion over the separable closure form the
`n`-torsion subgroup of the geometric points. -/
noncomputable def torsionPointsEquiv (A : AbelianVariety K) (n : ℤ) :
    Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) ⟶
      (GroupScheme.torsion (CommGrp.mk A.toOver) n).X) ≃+
        AddSubgroup.torsionBy (A.Points (SeparableClosure K)) n :=
  ((GroupScheme.torsionPointsMulEquiv (CommGrp.mk A.toOver) n _).trans
    (MulEquiv.subgroupCongr (ker_zpowGroupHom_eq_torsionBy n))).toAdditive

/-- The comparison sends each torsion point to its image in the abelian variety. -/
@[simp]
theorem coe_torsionPointsEquiv_apply (A : AbelianVariety K) (n : ℤ)
    (x : Additive (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) ⟶
      (GroupScheme.torsion (CommGrp.mk A.toOver) n).X)) :
    (A.torsionPointsEquiv n x : (A.Points (SeparableClosure K))).toMul =
      x.toMul ≫ GroupScheme.torsionι (CommGrp.mk A.toOver) n := by
  -- The codomain `Additive (S.toSubgroup')` of `MulEquiv.toAdditive` in the definition is the
  -- subtype of `S = torsionBy (A.Points (SeparableClosure K)) n` only up to definitional
  -- unfolding, so the rewrite lemmas for `MulEquiv.toAdditive` and `MulEquiv.subgroupCongr` do not
  -- match syntactically. Both leave the underlying point unchanged, so the coercion is that of
  -- `torsionPointsMulEquiv`.
  exact GroupScheme.coe_torsionPointsMulEquiv_apply (CommGrp.mk A.toOver) n _ x.toMul

/-- The torsion point corresponding to an `n`-torsion geometric point maps to that point in the
abelian variety. -/
@[simp]
theorem torsionPointsEquiv_symm_apply_torsionι (A : AbelianVariety K) (n : ℤ)
    (x : AddSubgroup.torsionBy (A.Points (SeparableClosure K)) n) :
    ((A.torsionPointsEquiv n).symm x).toMul ≫ GroupScheme.torsionι (CommGrp.mk A.toOver) n =
      (x : (A.Points (SeparableClosure K))).toMul := by
  rw [← coe_torsionPointsEquiv_apply, AddEquiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.AbelianVariety
