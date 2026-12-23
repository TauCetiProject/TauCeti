/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Idele
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Degree

/-!
# Vector bundle degrees from determinant ideles

A determinant idele records the orders of the local basis sections of the top exterior
power in a rational trivialization. For two bundles the degree difference is the negative
degree of the ratio of their determinant ideles. If only one local order changes by `m`,
the bundle degree changes by `-m` times the residue degree of the point.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r s : ℕ} (E : FixedRank X r)

/-- An idele of the local generators of the determinant line, for some rational basis. -/
def IsDeterminantIdele (x : IdeleGroup k X.functionField) : Prop :=
  ∃ (U : X.Opens) (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅
      ((determinant X r).obj E).obj.over U) (hU : Dense (U : Set X)),
    InvertibleSheaf.IsFrameIdele ((determinant X r).obj E) e hU x

/-- Every vector bundle has a determinant idele. -/
theorem exists_isDeterminantIdele : ∃ x : IdeleGroup k X.functionField, IsDeterminantIdele E x := by
  let L := (determinant X r).obj E
  obtain ⟨U, _, hU, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization L.obj
  obtain ⟨x, hx⟩ := InvertibleSheaf.exists_isFrameIdele (k := k) L e hU
  exact ⟨x, U, e, hU, hx⟩

namespace IsDeterminantIdele

variable {E} {F : FixedRank X s} {x z : IdeleGroup k X.functionField}

/-- The degree of the bundle is minus the weighted sum of the orders of its local frames. -/
theorem vectorBundleDegree_eq_neg_degree_divisor (hx : IsDeterminantIdele E x) :
    vectorBundleDegree k E = -Divisor.degree (IdeleGroup.divisor x) := by
  obtain ⟨_, _, _, h⟩ := hx
  exact (vectorBundleDegree_eq_eulerDegree_determinant_obj k E).trans h.eulerDegree

/-- The change of degree is the negative degree of the relative determinant divisor. -/
theorem sub_eq_neg_degree_divisor_div (hx : IsDeterminantIdele E x)
    (hz : IsDeterminantIdele F z) :
    vectorBundleDegree k F - vectorBundleDegree k E =
      -Divisor.degree (IdeleGroup.divisor (z / x)) := by
  rw [hx.vectorBundleDegree_eq_neg_degree_divisor, hz.vectorBundleDegree_eq_neg_degree_divisor,
    IdeleGroup.divisor_div, map_sub, neg_sub, neg_sub_neg]

/-- At one point the order change is weighted by the residue degree. This includes both
upper and lower elementary modifications, with opposite signs. -/
theorem sub_eq_neg_mul_of_single (hx : IsDeterminantIdele E x)
    (hz : IsDeterminantIdele F z) (P : Place k X.functionField) (m : ℤ)
    (h : IdeleGroup.divisor (z / x) = m • WeilDivisor.ofPoint P) :
    vectorBundleDegree k F - vectorBundleDegree k E = -m * P.degree := by
  rw [hx.sub_eq_neg_degree_divisor_div hz, h, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    neg_mul]

end IsDeterminantIdele

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
