/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Picard.BaseChange
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The line bundle of the point `(0, 0)` on `y² = x³ - x`

Let `E` be the elliptic curve `y² = x³ - x` over a field `F` of characteristic other than two, and
`T₀ = (0, 0)`, a point of order two. The line bundle `𝒪(T₀ - O)` on `E` is nontrivial of order two
(`TauCeti.CurveX3SubX.addOrderOf_pointAddEquivPicZero_pointZero`).

Let `K / F` be an extension of fields. The line bundle `𝒪(T₀ - O)` on `E_K` descends to exactly one
line bundle on `E`, the line bundle `𝒪(T₀ - O)` of the same point
(`TauCeti.CurveX3SubX.pullback_projModelBaseChange_eq_pointAddEquivPicZero_iff`). For `ℂ / ℝ`, the
complexification of the real line bundle `𝒪(T₀ - O)` is fixed by complex conjugation and still has
order two (`TauCeti.CurveX3SubX.pullback_conj_pullback_pointAddEquivPicZero_pointZero`,
`TauCeti.CurveX3SubX.addOrderOf_pullback_pointAddEquivPicZero_pointZero`).

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.3.4.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry WeierstrassCurve

universe u

namespace TauCeti.CurveX3SubX

variable {F : Type u} [Field F] [NeZero (2 : F)] [DecidableEq F]

/-- **The line bundle `𝒪(T₀ - O)` on `y² = x³ - x` has order two.** -/
theorem addOrderOf_pointAddEquivPicZero_pointZero :
    addOrderOf ((curve F).pointAddEquivPicZero (pointZero F)) = 2 := by
  rw [AddEquiv.addOrderOf_eq, addOrderOf_pointZero]

section Extension

variable {K : Type u} [Field K] [Algebra F K]

/-- The line bundle `𝒪(T₀ - O)` still has order two after an extension of the base field. -/
theorem addOrderOf_pullback_pointAddEquivPicZero_pointZero :
    addOrderOf (Additive.ofMul (LineBundleClass.pullback
      ((curve F).projModelBaseChange (algebraMap F K))
      ((curve F).pointAddEquivPicZero (pointZero F) :
        Additive (LineBundleClass (curve F).projModel)).toMul)) = 2 := by
  classical
  rw [pullback_pointAddEquivPicZero_projModelBaseChange, AddSubgroup.addOrderOf_coe,
    AddEquiv.addOrderOf_eq, ← Affine.Point.mapAlongHom_apply,
    addOrderOf_injective _ (Affine.Point.mapAlongHom_injective _ _), addOrderOf_pointZero]

/-- **The line bundle `𝒪(T₀ - O)` over `K` descends to the same point over `F`.** A line-bundle
class on `y² = x³ - x` over `F` becomes the class of `𝒪(T₀ - O)` over `K` exactly when it is the
class of `𝒪(T₀ - O)` over `F`. -/
theorem pullback_projModelBaseChange_eq_pointAddEquivPicZero_iff [DecidableEq K]
    (h : ((curve F).map (algebraMap F K)).toAffine.Nonsingular 0 0)
    {a : LineBundleClass (curve F).projModel} :
    Additive.ofMul (LineBundleClass.pullback ((curve F).projModelBaseChange (algebraMap F K)) a) =
        (((curve F).map (algebraMap F K)).pointAddEquivPicZero (.some 0 0 h) :
          Additive (LineBundleClass ((curve F).map (algebraMap F K)).projModel)) ↔
      Additive.ofMul a = ((curve F).pointAddEquivPicZero (pointZero F) :
        Additive (LineBundleClass (curve F).projModel)) := by
  have hT : (pointZero F).mapAlong (algebraMap F K) (algebraMap F K).injective = .some 0 0 h := by
    rw [pointZero_eq_some (Affine.nonsingular_zero.mpr ⟨curve_a₆ F, .inr (by simp)⟩),
      Affine.Point.mapAlong_some]
    simp only [map_zero]
  rw [← hT, ← pullback_pointAddEquivPicZero_projModelBaseChange,
    Additive.ofMul.injective.eq_iff,
    ((curve F).pullback_projModelBaseChange_injective (algebraMap F K)).eq_iff,
    ← Additive.ofMul.injective.eq_iff, ofMul_toMul]

end Extension

/-- **The complexification of the real line bundle `𝒪(T₀ - O)` is fixed by complex conjugation.** -/
theorem pullback_conj_pullback_pointAddEquivPicZero_pointZero :
    LineBundleClass.pullback ((curve ℝ).projModelHomOfAlgHom Complex.conjAe.toAlgHom)
      (LineBundleClass.pullback ((curve ℝ).projModelBaseChange (algebraMap ℝ ℂ))
        ((curve ℝ).pointAddEquivPicZero (pointZero ℝ) :
          Additive (LineBundleClass (curve ℝ).projModel)).toMul) =
      LineBundleClass.pullback ((curve ℝ).projModelBaseChange (algebraMap ℝ ℂ))
        ((curve ℝ).pointAddEquivPicZero (pointZero ℝ) :
          Additive (LineBundleClass (curve ℝ).projModel)).toMul :=
  pullback_projModelHomOfAlgHom_pullback_projModelBaseChange _ _ _

end TauCeti.CurveX3SubX
