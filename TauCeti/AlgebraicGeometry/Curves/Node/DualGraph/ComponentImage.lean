/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Basic
public import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Components
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FunctionField

/-!
# Images of the components of the normalization of a prestable curve

Let `X` be a prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, the blowup of
its singular subscheme. The morphism `ν` is an isomorphism over the smooth locus of `X`, which is
dense, and `X^ν` is the disjoint union of its components, which are regular integral curves.

The image `ν(v)` of a component `v` of `X^ν` is an irreducible component of `X`
(`TauCeti.AlgebraicGeometry.IsModification.bijOn_image_irreducibleComponents`), and the
scheme-theoretic image of `v` is `ν(v)` with its reduced structure
(`AlgebraicGeometry.Scheme.ker_blowupComponent_ι_comp_blowupToBase`). The function fields of `v`
and of its image agree, so the degree on `v` of the pullback of a line bundle on `X` is its degree
on `ν(v)`: for a nonconstant morphism from a curve, the degree of a pullback is the degree of the
line bundle on the image multiplied by the degree of the extension of function fields
(`LineBundleClass.intersectionNumber_eq_finrank_mul_of_not_subsingleton_image`), and here this
degree is one.

## Main results

The declarations are in the namespace `AlgebraicGeometry.Scheme`.

* `isCurveOver_image_blowupComponent_ι_comp_blowupToBase`: the image of a component of the
  normalization is a curve over the base field.
* `finrank_fieldRange_functionFieldMap_toImage_blowupComponent`: a component of the normalization
  has degree one over its image.
* `intersectionNumber_blowupComponent_eq_intersectionNumber_imageι`: the degree of a line-bundle
  class on a component of the normalization is its degree on the image of the component.
* `intersectionNumber_blowupComponent_eq_intersectionNumber_subschemeι`: the same, with the image
  given as a closed subset of the curve with its reduced structure.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Section 7.3: for a finite
  morphism `π : X ⟶ Y` of integral projective curves over a field and a divisor `D` on `Y`,
  `deg π^* D = [K(X) : K(Y)] · deg D`.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 6.9: the same formula for a finite
  morphism of nonsingular curves over an algebraically closed field.
* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), proof of Theorem 1.2, pp. 77–78: an application of componentwise
  degree calculations, for the dualizing sheaf of a stable curve.
* The Stacks Project, Tag 0C46: nodal curves.
-/

public section

open CategoryTheory TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- Let `X` be a prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, and `v` a
component of `X^ν`. The morphism `v ⟶ X` induces an isomorphism of local rings at the generic
point of `v`. -/
theorem isIso_stalkMap_genericPoint_blowupComponent_ι_comp_blowupToBase
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    IsIso (((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase).stalkMap
      (genericPoint (X.blowupComponent v))) := by
  have : IsModification (X.singularLocus K).blowupToBase :=
    X.isModification_blowupToBase_singularLocus PrestableFamily.atWorstNodalOfRelativeDimensionOne
  -- The generic point of the open subscheme `v` is a generic point of `X^ν`.
  have hη := ((X.blowupComponent v).ι.isOpenEmbedding.mem_genericPoints_iff _).mpr
    (genericPoints_eq_singleton.ge (Set.mem_singleton (genericPoint (X.blowupComponent v))))
  rw [Scheme.Hom.stalkMap_comp]
  exact IsIso.comp_isIso' (Hom.isIso_stalkMap_of_mem_genericPoints _ hη) inferInstance

/-- The scheme-theoretic image in a prestable curve `X` over a field `K` of a component of its
normalization has more than one point. -/
theorem not_subsingleton_image_blowupComponent_ι_comp_blowupToBase
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    ¬ Subsingleton ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase).image := by
  have := X.isFinite_blowupToBase_singularLocus
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X ↘ Spec (.of K)))
  refine Hom.not_subsingleton_image_of_topologicalKrullDim_pos _ ?_
  rw [(X.isCurveOver_blowupComponent v).topologicalKrullDim_eq_one]
  exact zero_lt_one

/-- The scheme-theoretic image in a prestable curve `X` over a field `K` of a component of its
normalization is a curve over `K`: an integral proper scheme of dimension one. -/
instance isCurveOver_image_blowupComponent_ι_comp_blowupToBase
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase).image.IsCurveOver K :=
  Hom.isCurveOver_image_of_not_subsingleton _
    (X.not_subsingleton_image_blowupComponent_ι_comp_blowupToBase v)

/-- **A component of the normalization is birational to its image.** Let `X` be a prestable curve
over a field `K`, with normalization `ν : X^ν ⟶ X`, and `v` a component of `X^ν`. The function
field of `v` has degree one over the function field of the scheme-theoretic image of `v`
in `X`. -/
@[simp]
theorem finrank_fieldRange_functionFieldMap_toImage_blowupComponent
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    Module.finrank ((X.blowupComponent v).ι ≫
        (X.singularLocus K).blowupToBase).toImage.functionFieldMap.hom.fieldRange
      (X.blowupComponent v).toScheme.functionField = 1 := by
  have := X.isIso_stalkMap_genericPoint_blowupComponent_ι_comp_blowupToBase v
  exact Hom.finrank_fieldRange_functionFieldMap_toImage _
    (ConcreteCategory.bijective_of_isIso _).surjective

/-- **The degree on a component of the normalization is the degree on its image.** Let `X` be a
prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, and `v` a component of `X^ν`.
For every line-bundle class `a` on `X`, the degree of `ν^* a` on `v` is the degree of `a` on the
scheme-theoretic image of `v` in `X`. -/
theorem intersectionNumber_blowupComponent_eq_intersectionNumber_imageι
    (v : irreducibleComponents (X.singularLocus K).blowup) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) a =
      LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase).imageι a := by
  rw [LineBundleClass.intersectionNumber_eq_finrank_mul_of_not_subsingleton_image K _
      (X.not_subsingleton_image_blowupComponent_ι_comp_blowupToBase v) a,
    X.finrank_fieldRange_functionFieldMap_toImage_blowupComponent v, Nat.cast_one, one_mul]

/-- Let `X` be a prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, `v` a component
of `X^ν`, and `Z` a closed subset of `X` with `ν(v) = Z`. For every line-bundle class `a` on `X`,
the degree of `ν^* a` on `v` is the degree of `a` on `Z` with its reduced structure. -/
theorem intersectionNumber_blowupComponent_eq_intersectionNumber_subschemeι
    (v : irreducibleComponents (X.singularLocus K).blowup) {Z : Closeds X}
    (hZ : (X.singularLocus K).blowupToBase '' v = Z) (a : LineBundleClass X) :
    LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) a =
      LineBundleClass.intersectionNumber K (IdealSheafData.vanishingIdeal Z).subschemeι a := by
  rw [X.intersectionNumber_blowupComponent_eq_intersectionNumber_imageι v a,
    ← X.ker_blowupComponent_ι_comp_blowupToBase v hZ]

end AlgebraicGeometry.Scheme
