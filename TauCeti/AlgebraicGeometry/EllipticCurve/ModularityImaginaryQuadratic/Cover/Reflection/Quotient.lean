/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.FixedFieldQuotient
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.ModularityImaginaryQuadratic.Cover.Dihedral
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The quotient of an elliptic cyclic cover by its reflection

Let `W` be an elliptic curve over a field `F`, let `R` be a rational point and `n` an integer, and
put `S = n • R`, assumed distinct from `-S`, `R` and `-R`. Let `C_m : Y ^ m = f` be the cyclic cover
of `W` defined by the normalized cover function `f`, with divisor `(S) - (-S) - n(R) + n(-R)`
(`WeierstrassCurve.Affine.coverCurve`), and let `w(P, Y) = (-P, Y⁻¹)` be its reflection.

This file constructs the quotient curve `D = C_m / ⟨w⟩`, the regular proper curve over `F` whose
function field is the field of invariants of `w`, and the quotient morphism `C_m ⟶ D`. Every
dominant `F`-morphism from `C_m` to a regular proper curve that is invariant under `w` factors
uniquely through `D`. If `m` is odd and divides `n`, and `2` and `m` are invertible in `F`, then
`D` has genus `(m - 1) / 2`; for `m = 3` it is a curve of genus one. No root of unity is needed in
`F`. If `m` is invertible in `F`, the image of the rational point `(O, 1)` of `C_m` is a rational
point of `D`, and `D` is geometrically integral.

## Main definitions

* `WeierstrassCurve.Affine.coverReflectionQuotient`: the curve `D`.
* `WeierstrassCurve.Affine.coverReflectionQuotientFunctionFieldEquiv`: its function field is the
  field of invariants of the reflection.
* `WeierstrassCurve.Affine.coverReflectionQuotientMap`: the quotient morphism `C_m ⟶ D`.
* `WeierstrassCurve.Affine.coverReflectionQuotientDesc`: the morphism `D ⟶ Z` through which a
  `w`-invariant morphism `C_m ⟶ Z` factors.
* `WeierstrassCurve.Affine.coverReflectionQuotientOrigin`: the rational point of `D` below
  `(O, 1)`.

## Main results

* `WeierstrassCurve.Affine.coverReflectionQuotientMap_coverReflectionQuotientDesc` and
  `WeierstrassCurve.Affine.eq_coverReflectionQuotientDesc`: the universal property of `D`.
* `WeierstrassCurve.Affine.two_mul_genus_coverReflectionQuotient` and
  `WeierstrassCurve.Affine.genus_coverReflectionQuotient_eq_one`: the genus of `D`.

## References

* OpenAI, [*Modularity of elliptic curves over imaginary quadratic fields*](
  https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Modularity-of-elliptic-curves-over-imaginary-quadratic-fields-October-4-2026/paper.pdf),
  Proposition 5.2.
-/

public section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry RegularProperCurveCat
open _root_.AlgebraicGeometry IntermediateField
open scoped IntermediateField

universe u

namespace WeierstrassCurve.Affine

variable {F : Type u} [Field F] {W : Affine F} [W.IsElliptic] [DecidableEq F]
  {L : Type u} [Field L] [Algebra W.FunctionField L] [Algebra F L]
  [IsScalarTower F W.FunctionField L] {n : ℤ} {R : W.Point} {m : ℕ} {y : L}
  (hgen : W.FunctionField⟮y⟯ = ⊤)
  (hy : y ^ m = algebraMap W.FunctionField L (W.coverFunction n R))
  (hS : n • R ≠ -(n • R)) (hR : n • R ≠ R) (hnegR : n • R ≠ -R)

/-- **The quotient `C_m / ⟨w⟩` of the cyclic cover by its reflection**: the regular proper curve
over `F` whose function field is the field of invariants of the reflection of `L`. -/
noncomputable def coverReflectionQuotient : RegularProperCurveCat F :=
  fixedFieldQuotient (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR)
    (Subgroup.zpowers (coverReflection hgen hy hS hR hnegR))

/-- The function field of `C_m / ⟨w⟩` is the field of invariants of the reflection of `L`. -/
noncomputable def coverReflectionQuotientFunctionFieldEquiv :
    (coverReflectionQuotient hgen hy hS hR hnegR).toScheme.functionField ≃ₐ[F]
      fixedField (Subgroup.zpowers (coverReflection hgen hy hS hR hnegR)) :=
  fixedFieldQuotientFunctionFieldEquiv ..

/-- **The quotient morphism `C_m ⟶ C_m / ⟨w⟩`**, inducing the inclusion of the field of invariants
in `L`. -/
noncomputable def coverReflectionQuotientMap :
    coverCurve hgen hy hS hR hnegR ⟶ coverReflectionQuotient hgen hy hS hR hnegR :=
  fixedFieldQuotientMap ..

/-- The quotient morphism pulls functions back by the inclusion of the field of invariants. -/
@[simp]
theorem coverCurveFunctionFieldEquiv_functionFieldMap_coverReflectionQuotientMap
    (a : (coverReflectionQuotient hgen hy hS hR hnegR).toScheme.functionField) :
    coverCurveFunctionFieldEquiv hgen hy hS hR hnegR
        ((coverReflectionQuotientMap hgen hy hS hR hnegR).hom.functionFieldMap a) =
      coverReflectionQuotientFunctionFieldEquiv hgen hy hS hR hnegR a :=
  -- `coverReflectionQuotient`, its function field and its map are the `fixedFieldQuotient`
  -- construction for `⟨w⟩`, by definition.
  apply_functionFieldMap_fixedFieldQuotientMap ..

/-- **The quotient morphism is invariant under the reflection.** -/
@[reassoc (attr := simp)]
theorem coverCurveReflection_coverReflectionQuotientMap :
    coverCurveReflection hgen hy hS hR hnegR ≫ coverReflectionQuotientMap hgen hy hS hR hnegR =
      coverReflectionQuotientMap hgen hy hS hR hnegR :=
  -- `coverReflectionQuotientMap` is `fixedFieldQuotientMap` for `⟨w⟩`, by definition.
  comp_fixedFieldQuotientMap _ _ (Subgroup.mem_zpowers _)
    (coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveReflection hgen hy hS hR hnegR)

section Desc

variable {Z : RegularProperCurveCat F} (g : coverCurve hgen hy hS hR hnegR ⟶ Z)
  (hg : coverCurveReflection hgen hy hS hR hnegR ≫ g = g)

include hg in
/-- A morphism invariant under the reflection pulls functions back to invariant functions. -/
private theorem coverCurveFunctionFieldEquiv_functionFieldMap_of_invariant
    (σ : L ≃ₐ[F] L) (hσ : σ ∈ Subgroup.zpowers (coverReflection hgen hy hS hR hnegR))
    (a : Z.toScheme.functionField) :
    σ (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR (g.hom.functionFieldMap a)) =
      coverCurveFunctionFieldEquiv hgen hy hS hR hnegR (g.hom.functionFieldMap a) := by
  have hw : coverReflection hgen hy hS hR hnegR
      (coverCurveFunctionFieldEquiv hgen hy hS hR hnegR (g.hom.functionFieldMap a)) =
        coverCurveFunctionFieldEquiv hgen hy hS hR hnegR (g.hom.functionFieldMap a) := by
    rw [← coverCurveFunctionFieldEquiv_functionFieldMap_coverCurveReflection]
    simpa [Scheme.Hom.functionFieldMap_comp] using
      congr(coverCurveFunctionFieldEquiv hgen hy hS hR hnegR ($(hg).hom.functionFieldMap a))
  exact (mem_fixedField_iff _ _).1 ((mem_fixedField_zpowers_iff _ _).2 hw) σ hσ

/-- **The factorization through `C_m / ⟨w⟩`** of a dominant `F`-morphism `g` from `C_m` to a regular
proper curve that is invariant under the reflection. -/
noncomputable def coverReflectionQuotientDesc : coverReflectionQuotient hgen hy hS hR hnegR ⟶ Z :=
  fixedFieldQuotientDesc _ _ g
    (coverCurveFunctionFieldEquiv_functionFieldMap_of_invariant hgen hy hS hR hnegR g hg)

/-- **The universal property of `C_m / ⟨w⟩`**, existence: a morphism invariant under the reflection
is the composite of the quotient morphism and `coverReflectionQuotientDesc`. -/
@[reassoc (attr := simp)]
theorem coverReflectionQuotientMap_coverReflectionQuotientDesc :
    coverReflectionQuotientMap hgen hy hS hR hnegR ≫
      coverReflectionQuotientDesc hgen hy hS hR hnegR g hg = g :=
  -- The quotient, its map and the factorization are the `fixedFieldQuotient` construction for
  -- `⟨w⟩`, by definition.
  fixedFieldQuotientMap_fixedFieldQuotientDesc ..

/-- **The universal property of `C_m / ⟨w⟩`**, uniqueness: `coverReflectionQuotientDesc` is the only
dominant `F`-morphism through which a morphism invariant under the reflection factors. -/
theorem eq_coverReflectionQuotientDesc {h : coverReflectionQuotient hgen hy hS hR hnegR ⟶ Z}
    (hh : coverReflectionQuotientMap hgen hy hS hR hnegR ≫ h = g) :
    h = coverReflectionQuotientDesc hgen hy hS hR hnegR g hg :=
  (cancel_epi (coverReflectionQuotientMap hgen hy hS hR hnegR)).1 <|
    hh.trans (coverReflectionQuotientMap_coverReflectionQuotientDesc hgen hy hS hR hnegR g hg).symm

end Desc

section Genus

variable [NeZero (m : F)]

/-- **The quotient `C_m / ⟨w⟩` has genus `(m - 1) / 2`** if `m` is odd and divides `n`, and `2` and
`m` are invertible in `F`. -/
theorem two_mul_genus_coverReflectionQuotient (hm : Odd m) (h2 : (2 : F) ≠ 0)
    (hmn : (m : ℤ) ∣ n) :
    2 * (coverReflectionQuotient hgen hy hS hR hnegR).toScheme.genus F = m - 1 := by
  rw [coverReflectionQuotient, genus_fixedFieldQuotient _ _
      ((fixedField _).val.isIntegrallyClosedIn Subtype.val_injective
        (isIntegrallyClosedIn_of_pow_eq_coverFunction hgen hy (NeZero.ne _) hS hR hnegR)),
    two_mul_genus_fixedField_zpowers_coverReflection hgen hy hS hR hnegR hm (NeZero.ne _) h2 hmn]

/-- **The quotient of the cubic cover by its reflection is a curve of genus one**, if `3` divides
`n` and `2` and `3` are invertible in `F`. -/
theorem genus_coverReflectionQuotient_eq_one (hm : m = 3) (h2 : (2 : F) ≠ 0)
    (hmn : (m : ℤ) ∣ n) : (coverReflectionQuotient hgen hy hS hR hnegR).toScheme.genus F = 1 := by
  have h := two_mul_genus_coverReflectionQuotient hgen hy hS hR hnegR (hm ▸ ⟨1, rfl⟩) h2 hmn
  omega

/-- **The rational point of `C_m / ⟨w⟩` below `(O, 1)`**, for `m` invertible in `F`. -/
noncomputable def coverReflectionQuotientOrigin :
    Spec (.of F) ⟶ (coverReflectionQuotient hgen hy hS hR hnegR).toScheme :=
  coverCurveOrigin hgen hy hS hR hnegR ≫ (coverReflectionQuotientMap hgen hy hS hR hnegR).hom

/-- The quotient morphism sends the point `(O, 1)` to the origin of the quotient. -/
@[reassoc (attr := simp)]
theorem coverCurveOrigin_coverReflectionQuotientMap : coverCurveOrigin hgen hy hS hR hnegR ≫
    (coverReflectionQuotientMap hgen hy hS hR hnegR).hom =
      coverReflectionQuotientOrigin hgen hy hS hR hnegR :=
  (rfl)

/-- The origin of the quotient is a section of its structure morphism. -/
@[reassoc (attr := simp)]
theorem coverReflectionQuotientOrigin_over : coverReflectionQuotientOrigin hgen hy hS hR hnegR ≫
    ((coverReflectionQuotient hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) = 𝟙 _ := by
  rw [← coverCurveOrigin_coverReflectionQuotientMap, Category.assoc, comp_over,
    coverCurveOrigin_over]

/-- **The quotient `C_m / ⟨w⟩` is geometrically integral** if `m` is invertible in `F`: it is
regular and has a rational point. The field `F` need not be perfect. -/
instance : GeometricallyIntegral
    ((coverReflectionQuotient hgen hy hS hR hnegR).toScheme ↘ Spec (.of F)) :=
  have hs := coverReflectionQuotientOrigin_over hgen hy hS hR hnegR
  have := (coverReflectionQuotient hgen hy hS hR hnegR).isDiscreteValuationRing_stalk
    ⟨_, Scheme.IsCurveOver.coheight_section_eq_one F hs⟩
  Scheme.Hom.geometricallyIntegral_of_section_of_isRegularLocalRing _ hs (IsLocalRing.closedPoint F)

end Genus

end WeierstrassCurve.Affine
