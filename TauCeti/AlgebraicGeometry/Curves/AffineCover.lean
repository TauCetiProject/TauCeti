/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Classification
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Smooth.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Two affine opens covering a regular proper curve

A regular proper integral curve over a field is covered by two affine opens. Indeed, a
transcendental rational function identifies the curve with the two-chart model of its function
field, and the two normalization charts pull back to the required opens.

The result is also stated directly for smooth proper connected curves of relative
dimension one. It requires neither a rational point nor a perfect base field. The cover is the
geometric input for computing quasi-coherent cohomology by the two-open Mayer–Vietoris sequence;
the intersection is affine because a proper curve is separated.
For an affine base change `C ×ₖ Spec R`, the projection to the curve is affine, so its
inverse images of the two opens give an affine cover of the family
(`CategoryTheory.IsPullback.exists_two_affine_opens_of_curve_baseChange`). The intersection of the
two opens of the family is affine as well
(`CategoryTheory.IsPullback.exists_two_affine_opens_inf_of_isCurveOver`).

The construction uses `Scheme.isoTwoChartModel` and the two affine charts of `twoChartModel`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter I, Theorem 6.9 and Corollary 6.12
  (proper nonsingular curves and their function fields).
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {k : Type u} [Field k]

/-- A proper integral curve whose codimension-one local rings are discrete valuation rings is
covered by two affine open subsets. -/
theorem exists_two_affine_opens (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))] :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  obtain ⟨x, hx⟩ := (IsCurveOver.isFunctionField (k := k) (X := X)).exists_transcendental
  let hF := IsCurveOver.isFunctionField (k := k) (X := X)
  let e := X.isoTwoChartModel hx.ne_zero hx
  let U := (twoChartModel.ιFinite hF hx.ne_zero).opensRange
  let V := (twoChartModel.ιInfinity hF hx.ne_zero).opensRange
  have hUV : U ⊔ V = ⊤ := by
    apply TopologicalSpace.Opens.ext
    exact twoChartModel.range_ιFinite_union_range_ιInfinity hF hx.ne_zero
  refine ⟨e.hom ⁻¹ᵁ U, e.hom ⁻¹ᵁ V,
    (isAffineOpen_opensRange _).preimage_of_isIso e.hom,
    (isAffineOpen_opensRange _).preimage_of_isIso e.hom, ?_⟩
  rw [← Hom.preimage_sup, hUV, Hom.preimage_top]

/-- A smooth proper connected curve over any field admits a cover by two affine
open subsets, without a rational-point hypothesis. -/
theorem exists_two_affine_opens_of_smooth (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [ConnectedSpace X] :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have := IsCurveOver.of_smooth_of_connected k X
  have := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
  have := isDiscreteValuationRing_stalk_of_smooth k (X := X)
  exact X.exists_two_affine_opens (k := k)

/-- Let `C` be a proper integral curve over `k` whose codimension-one local rings are discrete
valuation rings, and let `X = C ×ₖ T` with `T` affine. Then `X` is covered by two affine opens with
affine intersection. -/
theorem _root_.CategoryTheory.IsPullback.exists_two_affine_opens_inf_of_isCurveOver
    {C X T : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
    [∀ y : CodimensionOnePoint C, IsDiscreteValuationRing (C.presheaf.stalk (y : C))]
    [IsAffine T] {p : X ⟶ C} {q : X ⟶ T} {g : T ⟶ Spec (.of k)}
    (hX : IsPullback p q (C ↘ Spec (.of k)) g) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen (U ⊓ V) ∧ U ⊔ V = ⊤ := by
  have : IsAffineHom p := MorphismProperty.of_isPullback hX.flip (isAffineHom_of_isAffine g)
  have : C.IsSeparated := Scheme.IsSeparated.of_isSeparated (C ↘ Spec (.of k))
  obtain ⟨U, V, hU, hV, hUV⟩ := C.exists_two_affine_opens (k := k)
  exact ⟨p ⁻¹ᵁ U, p ⁻¹ᵁ V, hU.preimage p, hV.preimage p, (hU.inf hV).preimage p,
    p.preimage_sup_eq_top hUV⟩

/-- An affine base change of a smooth proper connected curve is covered by two affine opens. -/
theorem _root_.CategoryTheory.IsPullback.exists_two_affine_opens_of_curve_baseChange
    {R : Type u} [CommRing R] [Algebra k R] {C X : Scheme.{u}}
    [C.Over (Spec (.of k))] [X.Over (Spec (.of R))]
    [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    [ConnectedSpace C] {g : X ⟶ C}
    (hX : IsPullback g (X ↘ Spec (.of R)) (C ↘ Spec (.of k)) (Spec.algebraMap k R)) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ := by
  have : IsAffineHom g := MorphismProperty.of_isPullback hX.flip
    (isAffineHom_of_isAffine (Spec.algebraMap k R))
  exact g.exists_two_affine_opens_of_isAffineHom (C.exists_two_affine_opens_of_smooth (k := k))

end AlgebraicGeometry.Scheme
