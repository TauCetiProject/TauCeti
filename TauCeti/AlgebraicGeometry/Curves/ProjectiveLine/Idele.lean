/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Places
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RationallyFramed
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.XSqAddOne

/-!
# Rationally framed line bundles of ideles on the projective line

On a proper curve `X` over `k`, an idele `a` of `k(X)` gives the rationally framed line bundle
`(𝒪_X(-E(a)), ι)`, where `E(a) = Σ_P ord_P(a_P) P` is the divisor of `a`
(`TauCeti.AlgebraicGeometry.RationallyFramedLineBundle.ofIdele`), and its degree is `-deg E(a)`.
This file computes these bundles on the projective line `ℙ¹_k` for the ideles concentrated at one
closed point, which pins down the signs and the weighting by residue degrees.

Let `q ∈ k[X]` be irreducible and `x` the closed point of `ℙ¹_k` where `q(t)` vanishes, `t` being
the affine coordinate. The idele equal to `q(t)ⁿ` at `x` and to `1` elsewhere has divisor `n · [x]`,
so it gives `(𝒪(-n · [x]), ι)`, of degree `-n · deg q`. The point `x` enters through the hypothesis
that its place is the `q`-adic place; closed points and places correspond bijectively
(`TauCeti.AlgebraicGeometry.CodimensionOnePoint.equivPlace`). In particular:

* for `q = X`, the idele `t` at the origin gives `(𝒪(-[x]), ι)` of degree `-1`, and the idele
  `t⁻¹` gives `(𝒪([x]), ι)` of degree `1`; sending an idele `a` to `𝒪(E(a))` instead would exchange
  the two;
* over `ℝ`, at the closed point where `t² + 1` vanishes, the idele `(t² + 1)⁻¹` gives
  `(𝒪([x]), ι)`, of degree `[κ(x) : ℝ] = 2`; counting closed points without their residue degrees
  would give `1`.

## Main results

* `TauCeti.AlgebraicGeometry.projectiveLine.divisor_ofIdele_mulSingle_zpow` and
  `TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_ofIdele_mulSingle_zpow`: the framed bundle
  of the idele `q(t)ⁿ` at the point of `q`, and its degree.
* `TauCeti.AlgebraicGeometry.projectiveLine.divisor_ofIdele_mulSingle_coordinateFunction` and
  `TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_ofIdele_mulSingle_coordinateFunction`: the
  case of the coordinate `t` at the origin.
* `TauCeti.AlgebraicGeometry.projectiveLine.divisor_ofIdele_mulSingle_sq_add_one_inv` and
  `TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_ofIdele_mulSingle_sq_add_one_inv`: the
  idele `(t² + 1)⁻¹` over a field in which `-1` is not a square, such as `ℝ`.

## References

* A. Weil, *Basic Number Theory*, Chapter VI, §1.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.6.
-/

public section

open AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable {k : Type u} [Field k] [DecidableEq (Place k (projectiveLine k).functionField)]

/-- **The idele `q(t)ⁿ` at the point of `q` gives `𝒪(-n · [x])`.** Let `q ∈ k[X]` be irreducible,
`t` the affine coordinate of `ℙ¹_k` and `x` the closed point at which `q(t)` vanishes. The idele
equal to `q(t)ⁿ` at `x` and to `1` elsewhere has rationally framed line bundle
`(𝒪(-n · [x]), ι)`. -/
theorem divisor_ofIdele_mulSingle_zpow {q : k[X]} (hq : Irreducible q)
    {x : CodimensionOnePoint (projectiveLine k)}
    (hx : (projectiveLine k).toPlace (k := k) (x : projectiveLine k) =
      (Place.adicOfIrreducible hq).map (functionFieldEquiv k).symm) (n : ℤ) :
    (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          ((Place.adicOfIrreducible hq).map (functionFieldEquiv k).symm)
          (Units.map
            ((Place.adicOfIrreducible hq).map (functionFieldEquiv k).symm).completionEmbedding
            (Units.mk0 ((functionFieldEquiv k).symm (algebraMap k[X] (RatFunc k) q))
              ((_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hq.ne_zero))) ^ n))).divisor
        (Scheme.IsCurveOver.coheight_le_one (k := k)) =
      -(n • WeilDivisor.ofPoint x) := by
  simp [RationallyFramedLineBundle.divisor_ofIdele_mulSingle _ k hx]

/-- **The degree of the framed bundle of the idele `q(t)ⁿ` at the point of `q` is `-n · deg q`.**
The point of `q` has residue degree `deg q`, so the divisor `n · [x]` of the idele has degree
`n · deg q`. -/
theorem eulerDegree_ofIdele_mulSingle_zpow {q : k[X]} (hq : Irreducible q) (n : ℤ) :
    InvertibleSheaf.eulerDegree k
      (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          ((Place.adicOfIrreducible hq).map (functionFieldEquiv k).symm)
          (Units.map
            ((Place.adicOfIrreducible hq).map (functionFieldEquiv k).symm).completionEmbedding
            (Units.mk0 ((functionFieldEquiv k).symm (algebraMap k[X] (RatFunc k) q))
              ((_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero hq.ne_zero))) ^
            n))).toInvertibleSheaf =
      -(n * q.natDegree) := by
  simp

/-! ### The coordinate at the origin -/

/-- **The idele `tⁿ` at the origin gives `𝒪(-n · [x])`.** For the zero `x` of the affine
coordinate `t` of `ℙ¹_k`, the idele equal to `tⁿ` at `x` and to `1` elsewhere has rationally framed
line bundle `(𝒪(-n · [x]), ι)`: `t` gives `𝒪(-[x])` and `t⁻¹` gives `𝒪([x])`. -/
theorem divisor_ofIdele_mulSingle_coordinateFunction {x : CodimensionOnePoint (projectiveLine k)}
    (hx : (projectiveLine k).toPlace (k := k) (x : projectiveLine k) = coordinateZeroPlace k)
    (n : ℤ) :
    (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          (coordinateZeroPlace k)
          (Units.map (coordinateZeroPlace k).completionEmbedding
            (Units.mk0 (coordinateFunction k) (coordinateFunction_ne_zero k)) ^ n))).divisor
        (Scheme.IsCurveOver.coheight_le_one (k := k)) =
      -(n • WeilDivisor.ofPoint x) := by
  simp [RationallyFramedLineBundle.divisor_ofIdele_mulSingle _ k hx]

/-- **The framed bundle of the idele `tⁿ` at the origin has degree `-n`**: `t` gives a bundle of
degree `-1` and `t⁻¹` one of degree `1`, the origin being a rational point. -/
theorem eulerDegree_ofIdele_mulSingle_coordinateFunction (n : ℤ) :
    InvertibleSheaf.eulerDegree k
      (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          (coordinateZeroPlace k)
          (Units.map (coordinateZeroPlace k).completionEmbedding
            (Units.mk0 (coordinateFunction k) (coordinateFunction_ne_zero k)) ^
            n))).toInvertibleSheaf =
      -n := by
  simp

/-! ### A point of degree two -/

section SqAddOne

variable (h : Irreducible (X ^ 2 + 1 : k[X]))

/-- **The idele `(t² + 1)⁻¹` gives `𝒪([x])`.** Over a field in which `-1` is not a square, such as
`ℝ`, let `x` be the closed point of `ℙ¹_k` at which `t² + 1` vanishes. The idele equal to
`(t² + 1)⁻¹` at `x` and to `1` elsewhere has rationally framed line bundle `(𝒪([x]), ι)`. -/
theorem divisor_ofIdele_mulSingle_sq_add_one_inv {x : CodimensionOnePoint (projectiveLine k)}
    (hx : (projectiveLine k).toPlace (k := k) (x : projectiveLine k) =
      (Place.adicOfIrreducible h).map (functionFieldEquiv k).symm) :
    (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          ((Place.adicOfIrreducible h).map (functionFieldEquiv k).symm)
          (Units.map
            ((Place.adicOfIrreducible h).map (functionFieldEquiv k).symm).completionEmbedding
            (Units.mk0 ((functionFieldEquiv k).symm (algebraMap k[X] (RatFunc k) (X ^ 2 + 1)))
              ((_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero h.ne_zero))))⁻¹)).divisor
        (Scheme.IsCurveOver.coheight_le_one (k := k)) =
      WeilDivisor.ofPoint x := by
  rw [← zpow_neg_one, divisor_ofIdele_mulSingle_zpow h hx, neg_one_zsmul, neg_neg]

/-- **The framed bundle of the idele `(t² + 1)⁻¹` has degree two**, the residue degree
`[k[X] / (X² + 1) : k]` of the point at which `t² + 1` vanishes. -/
theorem eulerDegree_ofIdele_mulSingle_sq_add_one_inv :
    InvertibleSheaf.eulerDegree k
      (RationallyFramedLineBundle.ofIdele (Scheme.IsCurveOver.coheight_le_one (k := k)) k
        (RestrictedProduct.mulSingle _
          ((Place.adicOfIrreducible h).map (functionFieldEquiv k).symm)
          (Units.map
            ((Place.adicOfIrreducible h).map (functionFieldEquiv k).symm).completionEmbedding
            (Units.mk0 ((functionFieldEquiv k).symm (algebraMap k[X] (RatFunc k) (X ^ 2 + 1)))
              ((_root_.map_ne_zero _).2 (RatFunc.algebraMap_ne_zero h.ne_zero))))⁻¹)
        |>.toInvertibleSheaf) =
      2 := by
  rw [← zpow_neg_one, eulerDegree_ofIdele_mulSingle_zpow h]
  have : (X ^ 2 + 1 : k[X]).natDegree = 2 := by compute_degree!
  simp [this]

end SqAddOne

end TauCeti.AlgebraicGeometry.projectiveLine
