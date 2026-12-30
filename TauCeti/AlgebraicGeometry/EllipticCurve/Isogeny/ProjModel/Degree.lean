/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.ProjModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.MulBy
import TauCeti.AlgebraicGeometry.Curves.Morphism
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Flat.Degree
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

/-!
# The degree and separability of the morphism of an isogeny

Let `φ : W₁ → W₂` be an isogeny of elliptic Weierstrass curves over a field `K`, and let
`f = toProjModelHom φ : projModel W₁ ⟶ projModel W₂` be the dominant `K`-morphism of projective
models it induces. Its pullback of rational functions `f^* : K(E₂) → K(E₁)` is the function-field
pullback `φ^* : K(W₂) → K(W₁)` of the isogeny, read through the identifications
`projModelFunctionFieldEquiv` of the function fields of the projective models with those of the
affine equations (`TauCeti.Isogeny.projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom`).
These identifications carry the extension `K(E₁) / f^* K(E₂)` onto the extension
`K(W₁) / φ^* K(W₂)` by which Tau Ceti's isogeny theory defines the degree and separability of
`φ`. So:

* the degree of `f` as a morphism of curves, the degree `[K(E₁) : f^* K(E₂)]` of its extension of
  function fields, is the degree of `φ` (`TauCeti.Isogeny.degree`);
* the extension `K(E₁) / f^* K(E₂)` is separable exactly when `φ` is separable, which by
  `TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero` means that `φ` pulls the
  invariant differential back to a nonzero differential.

The morphism of the isogeny `[n]`, for `n ≠ 0`, is the scheme-theoretic multiplication by `n`
(`WeierstrassCurve.projModelMulBy`), which is finite and flat of rank `n²` at every point
(`WeierstrassCurve.finrank_projModelMulBy`), the degree of `[n]`.

## Main results

* `TauCeti.Isogeny.finrank_fieldRange_functionFieldMap_toProjModelHom`: the degree of
  `toProjModelHom φ` is the degree of `φ`.
* `TauCeti.Isogeny.isFinite_toProjModelHom_hom`, `TauCeti.Isogeny.flat_toProjModelHom_hom` and
  `TauCeti.Isogeny.finrank_toProjModelHom_hom`: `toProjModelHom φ` is finite and flat, and its rank
  at every point is the degree of `φ`.
* `TauCeti.Isogeny.isSeparable_fieldRange_functionFieldMap_toProjModelHom_iff`: the morphism
  `toProjModelHom φ` is separable exactly when `φ` is.
* `TauCeti.Isogeny.toProjModelHom_mulByIntIsogenyOfNeZero`: the morphism of the isogeny `[n]` is
  multiplication by `n` on the projective model.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.4.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

universe u

-- As in `Isogeny/ProjModel.lean`, the function field of a projective model is a `K`-algebra
-- through its structure morphism, `Scheme.functionFieldBaseAlgebra`, which the curve category
-- uses.
attribute [local instance high] Scheme.functionFieldBaseAlgebra

namespace TauCeti.Isogeny

variable {K : Type u} [Field K] {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]

/-- The identification of `K(E₂)` with `K(W₂)`, carried to the images `f^* K(E₂)` and `φ^* K(W₂)`
of the two pullbacks of rational functions, for `f = toProjModelHom φ`. -/
private noncomputable def fieldRangeEquiv (φ : Isogeny W₁.toAffine W₂.toAffine) :
    φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange ≃+* φ.fieldPullback.fieldRange :=
  (φ.toProjModelHom.hom.functionFieldMap.hom.rangeRestrictFieldEquiv.symm.trans
    W₂.projModelFunctionFieldEquiv).trans φ.fieldPullback.equivFieldRange.toRingEquiv

/-- `projModelFunctionFieldEquiv` carries the extension `K(E₁) / f^* K(E₂)` onto the extension
`K(W₁) / φ^* K(W₂)`, for `f = toProjModelHom φ`. -/
private theorem algebraMap_comp_fieldRangeEquiv (φ : Isogeny W₁.toAffine W₂.toAffine) :
    (algebraMap φ.fieldPullback.fieldRange W₁.toAffine.FunctionField).comp
        (fieldRangeEquiv φ).toRingHom =
      W₁.projModelFunctionFieldEquiv.toRingHom.comp
        (algebraMap φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
          W₁.projModel.functionField) := by
  -- both sides send `f^* z` to `φ^*` of the image of `z` in `K(W₂)`
  ext x
  simp [fieldRangeEquiv, ← projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom,
    Subfield.algebraMap_ofSubfield]

/-- **The degree of the morphism of an isogeny is the degree of the isogeny**: for the morphism
`f = toProjModelHom φ` of projective models, `[K(E₁) : f^* K(E₂)] = deg φ`. This is the rank of
`f` at the generic point of `projModel W₂`. -/
theorem finrank_fieldRange_functionFieldMap_toProjModelHom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Module.finrank φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
      W₁.projModel.functionField = φ.degree := by
  rw [degree_def]
  exact Algebra.finrank_eq_of_equiv_equiv _ _ (algebraMap_comp_fieldRangeEquiv φ)

/-- The morphism of an isogeny is finite, being a dominant morphism of proper curves. -/
instance isFinite_toProjModelHom_hom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    IsFinite φ.toProjModelHom.hom :=
  φ.toProjModelHom.hom.isFinite_of_isDominant_of_isCurveOver (k := K)

/-- The morphism of an isogeny is flat, being a dominant morphism to a smooth curve. -/
instance flat_toProjModelHom_hom (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Flat φ.toProjModelHom.hom :=
  φ.toProjModelHom.hom.flat_of_isDominant_of_smooth W₂.projModelOver

/-- **The rank of the morphism of an isogeny is the degree of the isogeny**, at every point. -/
@[simp]
theorem finrank_toProjModelHom_hom (φ : Isogeny W₁.toAffine W₂.toAffine) (y : W₂.projModel) :
    φ.toProjModelHom.hom.finrank y = φ.degree := by
  rw [Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap,
    finrank_fieldRange_functionFieldMap_toProjModelHom]

/-- **The morphism of an isogeny is separable exactly when the isogeny is**: for the morphism
`f = toProjModelHom φ` of projective models, `K(E₁) / f^* K(E₂)` is separable exactly when
`K(W₁) / φ^* K(W₂)` is. By `TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero`, this
means that `φ` pulls the invariant differential of `W₂` back to a nonzero differential. -/
theorem isSeparable_fieldRange_functionFieldMap_toProjModelHom_iff
    (φ : Isogeny W₁.toAffine W₂.toAffine) :
    Algebra.IsSeparable φ.toProjModelHom.hom.functionFieldMap.hom.fieldRange
        W₁.projModel.functionField ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.toAffine.FunctionField :=
  Algebra.IsSeparable.iff_of_equiv_equiv (fieldRangeEquiv φ) W₁.projModelFunctionFieldEquiv
    (by simpa only [RingEquiv.toRingHom_eq_coe] using algebraMap_comp_fieldRangeEquiv φ)

/-- **The morphism of the isogeny `[n]` is multiplication by `n`** on the projective model, for
`n ≠ 0`. In particular it is finite and flat of rank `n²` at every point
(`WeierstrassCurve.finrank_projModelMulBy`). -/
@[simp]
theorem toProjModelHom_mulByIntIsogenyOfNeZero {W : WeierstrassCurve K} [W.IsElliptic] {n : ℤ}
    (hn : n ≠ 0) :
    (mulByIntIsogenyOfNeZero W.toAffine hn).toProjModelHom.hom = W.projModelMulBy n := by
  have : NeZero n := ⟨hn⟩
  have : (W.projModelMulBy n).IsOver (Spec (.of K)) :=
    ⟨by rw [over_projModel, projModelMulBy_projModelOver]⟩
  -- both are dominant `K`-morphisms of curves, with the same pullback of rational functions
  suffices h : (mulByIntIsogenyOfNeZero W.toAffine hn).toProjModelHom =
      (⟨W.projModelMulBy n⟩ : W.projModelCurve ⟶ W.projModelCurve) from congrArg (·.hom) h
  refine RegularProperCurveCat.functionFieldAlgHom_injective
    (AlgHom.ext fun z ↦ W.projModelFunctionFieldEquiv.injective ?_)
  simpa [← mulByFunctionFieldPullback_def, projModelFunctionFieldEquiv_mulByFunctionFieldPullback]
    using projModelFunctionFieldEquiv_functionFieldMap_toProjModelHom _
      (W.projModelFunctionFieldEquiv z)

end TauCeti.Isogeny
