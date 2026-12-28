/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Geometric points over a perfect field

The inclusion of the separable closure in the algebraic closure intertwines the two
absolute Galois actions. Over a perfect field it identifies the two groups of points.
In particular, for an abelian variety over a finite field, the geometric torsion used
to define the Tate module can also be computed in the algebraic closure.

For every integer `n`, use `A.algebraicClosurePointsEquiv.torsionByCongr n` for the
induced additive equivalence on `n`-torsion. This includes powers of the characteristic:
the comparison is on points and requires no étaleness of the torsion scheme.
-/

public section

open CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- Extension to the algebraic closure intertwines the action of an automorphism of the
separable closure with that of its unique extension, even over an imperfect field. -/
theorem Points.map_separableClosure_val_map (σ : AbsoluteGaloisGroup K)
    (P : A.Points (SeparableClosure K)) :
    map (separableClosure K (AlgebraicClosure K)).val (map σ.toAlgHom P) =
      map (AlgEquiv.toAlgHom (A₁ := AlgebraicClosure K)
        ((absoluteGaloisGroupRestrictEquiv K).symm σ))
        (map (separableClosure K (AlgebraicClosure K)).val P) := by
  rw [map_map, map_map]
  exact map_congr (fun x ↦ (absoluteGaloisGroupRestrictEquiv_symm_apply_coe K σ x).symm) P

variable [PerfectField K]

/-- Over a perfect field the inclusion of the separable closure in the algebraic closure
induces an isomorphism of groups of points. -/
noncomputable def algebraicClosurePointsEquiv (A : AbelianVariety K) :
    A.Points (SeparableClosure K) ≃+ A.Points (AlgebraicClosure K) :=
  Points.mapEquiv ((IntermediateField.equivOfEq
    ((separableClosure.eq_top_iff K (AlgebraicClosure K)).mpr inferInstance)).trans
      IntermediateField.topEquiv)

/-- The comparison is extension of scalars along the inclusion. -/
@[simp]
theorem algebraicClosurePointsEquiv_apply (P : A.Points (SeparableClosure K)) :
    A.algebraicClosurePointsEquiv P =
      Points.map (separableClosure K (AlgebraicClosure K)).val P :=
  -- Both the change of intermediate field by equality and the top equivalence
  -- preserve the underlying element of the algebraic closure.
  (Points.mapEquiv_apply _ P).trans (Points.map_congr (fun _ ↦ rfl) P)

/-- Recover a separable-closure point after extending it along the inclusion. -/
@[simp]
theorem algebraicClosurePointsEquiv_symm_map (P : A.Points (SeparableClosure K)) :
    A.algebraicClosurePointsEquiv.symm
      (Points.map (separableClosure K (AlgebraicClosure K)).val P) = P := by
  rw [← algebraicClosurePointsEquiv_apply, AddEquiv.symm_apply_apply]

/-- The comparison of geometric points is natural in the abelian variety. -/
theorem algebraicClosurePointsEquiv_mapHom (f : A ⟶ B) (P : A.Points (SeparableClosure K)) :
    B.algebraicClosurePointsEquiv (Points.mapHom (SeparableClosure K) f P) =
      Points.mapHom (AlgebraicClosure K) f (A.algebraicClosurePointsEquiv P) := by
  rw [algebraicClosurePointsEquiv_apply, algebraicClosurePointsEquiv_apply, Points.map_mapHom]

end TauCeti.AlgebraicGeometry.AbelianVariety
