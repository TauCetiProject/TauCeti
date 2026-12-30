/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Node.DualGraph.Components
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Curves.Degree.Components
import TauCeti.AlgebraicGeometry.IntersectionNumber.CurveImage
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Components

/-!
# Ampleness of a line bundle on a prestable curve

Let `X` be a prestable curve over a field `K`, with normalization `ν : X^ν ⟶ X`, the blowup of its
singular subscheme. For a line bundle `M` on `X` and a component `v` of `X^ν` write `deg_v M` for
the degree of `ν^* M` on `v`. This file proves that `M` is ample if and only if `deg_v M > 0` for
every `v`. The components of `X^ν` map onto the irreducible components of `X`, and the degree of
`M` on a component of `X^ν` is a multiple of its degree on the component of `X` below it.

## Main results

* `AlgebraicGeometry.Scheme.isAmple_iff_forall_blowupComponent_intersectionNumber_pos`: the
  criterion for ampleness.

## References

* [The Stacks Project, Tag 0B5Y](https://stacks.math.columbia.edu/tag/0B5Y): a
  line bundle on a proper scheme of dimension at most one over a field is ample if and only if it
  has positive degree on every irreducible component of dimension one.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry.Scheme.IdealSheafData.BlowupOver

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- **Ampleness on a prestable curve.** Let `X` be a prestable curve over a field `K`, with
normalization `ν : X^ν ⟶ X`. A line-bundle class on `X` is ample if and only if its pullback to
`X^ν` has positive degree on every component of `X^ν`. -/
theorem isAmple_iff_forall_blowupComponent_intersectionNumber_pos (a : LineBundleClass X) :
    a.IsAmple ↔ ∀ v : irreducibleComponents (X.singularLocus K).blowup,
      0 < LineBundleClass.intersectionNumber K
        ((X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase) a := by
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have := X.isFinite_blowupToBase_singularLocus hnodal
  have := X.isModification_blowupToBase_singularLocus hnodal
  have := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
  refine ⟨fun ha v ↦ ha.intersectionNumber_pos _
    (X.isCurveOver_blowupComponent v).topologicalKrullDim_eq_one, fun h ↦ ?_⟩
  refine (LineBundleClass.isAmple_iff_forall_irreducibleComponents_intersectionNumber_pos (k := K)
    a (X.topologicalKrullDim_le_one_of_atWorstNodal hnodal)).mpr fun Z hZ _ ↦ ?_
  -- The component `Z` of `X` is the image of a component `v` of `X^ν`.
  obtain ⟨v, hv, hvZ⟩ := (IsModification.bijOn_image_irreducibleComponents
    (X.singularLocus K).blowupToBase).surjOn hZ
  rw [← X.ker_blowupComponent_ι_comp_blowupToBase ⟨v, hv⟩ hvZ]
  -- By definition, the structure morphism of `X^ν` is `ν` followed by that of `X`.
  have : (X.blowupComponent ⟨v, hv⟩).ι.IsOver (Spec (.of K)) := ⟨(X.blowupComponent_over _).symm⟩
  exact LineBundleClass.intersectionNumber_imageι_pos K _ (h ⟨v, hv⟩)

end AlgebraicGeometry.Scheme
