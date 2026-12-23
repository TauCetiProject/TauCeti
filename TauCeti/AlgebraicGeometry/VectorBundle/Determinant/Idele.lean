/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Idele
import TauCeti.AlgebraicGeometry.Modules.RationalRescale
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Degree

/-!
# Vector bundle degrees from determinant ideles

A determinant idele records the orders of the local basis sections of the top exterior
power in a rational trivialization. For two bundles the degree difference is the negative
degree of the ratio of their determinant ideles. If that ratio has divisor `m • ofPoint P`,
the difference of the bundle degrees is `-m * P.degree`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

universe u

section Integral

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r s : ℕ} (E : FixedRank X r)

/-- An idele of the local generators of the determinant line, for some rational basis. -/
def IsDeterminantIdele (x : IdeleGroup k X.functionField) : Prop :=
  ∃ (U : X.Opens) (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅
      ((determinant X r).obj E).obj.over U) (hU : Dense (U : Set X)),
    InvertibleSheaf.IsFrameIdele ((determinant X r).obj E) e hU x

/-- A determinant idele is a frame idele of the determinant in some rational basis. -/
theorem isDeterminantIdele_iff (x : IdeleGroup k X.functionField) :
    IsDeterminantIdele E x ↔
  ∃ (U : X.Opens) (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅
      ((determinant X r).obj E).obj.over U) (hU : Dense (U : Set X)),
    InvertibleSheaf.IsFrameIdele ((determinant X r).obj E) e hU x := by
  rw [IsDeterminantIdele]

/-- A frame idele in a given determinant trivialization yields a determinant idele. -/
theorem _root_.TauCeti.AlgebraicGeometry.InvertibleSheaf.IsFrameIdele.isDeterminantIdele
    {E : FixedRank X r} {x : IdeleGroup k X.functionField} {U : X.Opens}
    {e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅
      ((determinant X r).obj E).obj.over U} {hU : Dense (U : Set X)}
    (h : InvertibleSheaf.IsFrameIdele ((determinant X r).obj E) e hU x) :
    IsDeterminantIdele E x :=
  (isDeterminantIdele_iff E x).mpr ⟨U, e, hU, h⟩

/-- Every vector bundle has a determinant idele. -/
theorem exists_isDeterminantIdele [IsNoetherian X] [X.IsSeparated] :
    ∃ x : IdeleGroup k X.functionField, IsDeterminantIdele E x := by
  let L := (determinant X r).obj E
  obtain ⟨U, _, hU, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization L.obj
  obtain ⟨x, hx⟩ := InvertibleSheaf.exists_isFrameIdele (k := k) L e hU
  exact ⟨x, hx.isDeterminantIdele⟩

end Integral

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  {r s : ℕ} (E : FixedRank X r)

namespace IsDeterminantIdele

variable {E} {F : FixedRank X s} {x z : IdeleGroup k X.functionField}

/-- A fixed determinant idele identifies all others by their divisor class. -/
theorem iff_divisorClassHom_eq (hx : IsDeterminantIdele E x) (z : IdeleGroup k X.functionField) :
    IsDeterminantIdele E z ↔ IdeleGroup.divisorClassHom
      (Scheme.IsCurveOver.isFunctionField (k := k)) z =
        IdeleGroup.divisorClassHom (Scheme.IsCurveOver.isFunctionField (k := k)) x := by
  obtain ⟨U, e, hU, h⟩ := (isDeterminantIdele_iff E x).mp hx
  constructor
  · intro hz
    obtain ⟨_, _, _, h'⟩ := (isDeterminantIdele_iff E z).mp hz
    exact (h'.nonempty_iso_iff h).mp ⟨Iso.refl _⟩
  · intro hz
    let L := (determinant X r).obj E
    rw [IdeleGroup.divisorClassHom_apply, IdeleGroup.divisorClassHom_apply,
      Multiplicative.ofAdd.injective.eq_iff, ← sub_eq_zero, ← map_sub,
      Divisor.divisorClass_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    obtain ⟨W, t, hW, ht⟩ := L.obj.exists_rationalFunction_eq_mul_rationalFunction e hU c
    refine (isDeterminantIdele_iff E z).mpr ⟨W, t, hW, ?_⟩
    apply (InvertibleSheaf.isFrameIdele_iff L t hW z).mpr
    intro V _ u y hy
    rw [← eq_sub_iff_add_eq.mp hc, WeilDivisor.coeff_add, Divisor.coeff_principal,
      h.coeff_divisor u hy, Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      Scheme.Modules.coe_trivializationGeneratorRationalUnit, ht, Place.ord_mul _ c.ne_zero]
    exact (Scheme.Modules.isUnit_rationalFunction_trivializationGenerator L.obj e hU u).ne_zero

/-- Bundle degree is minus the weighted sum of local determinant generator orders. -/
theorem vectorBundleDegree_eq_neg_degree_divisor (hx : IsDeterminantIdele E x) :
    vectorBundleDegree k E = -Divisor.degree (IdeleGroup.divisor x) := by
  obtain ⟨_, _, _, h⟩ := (isDeterminantIdele_iff E x).mp hx
  exact (vectorBundleDegree_eq_eulerDegree_determinant_obj k E).trans
    h.eulerDegree_eq_neg_degree_divisor

/-- The change of degree is the negative degree of the relative determinant divisor. -/
theorem sub_eq_neg_degree_divisor_div (hx : IsDeterminantIdele E x)
    (hz : IsDeterminantIdele F z) :
    vectorBundleDegree k F - vectorBundleDegree k E =
      -Divisor.degree (IdeleGroup.divisor (z / x)) := by
  rw [hx.vectorBundleDegree_eq_neg_degree_divisor, hz.vectorBundleDegree_eq_neg_degree_divisor,
    IdeleGroup.divisor_div, map_sub, neg_sub, neg_sub_neg]

/-- If the ratio has divisor `m • ofPoint P`, the degree changes by `-m * P.degree`. The cases
`m = 1` and `m = -1` give opposite changes. -/
theorem sub_eq_neg_mul_of_single (hx : IsDeterminantIdele E x)
    (hz : IsDeterminantIdele F z) (P : Place k X.functionField) (m : ℤ)
    (h : IdeleGroup.divisor (z / x) = m • WeilDivisor.ofPoint P) :
    vectorBundleDegree k F - vectorBundleDegree k E = -m * P.degree := by
  rw [hx.sub_eq_neg_degree_divisor_div hz, h, Divisor.degree_zsmul, Divisor.degree_ofPoint,
    neg_mul]

end IsDeterminantIdele

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
