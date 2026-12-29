/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.CommonRefinement
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Normalization

/-!
# Normal common refinements of models

Let `R` be a discrete valuation ring with fraction field `K`, and let `C` be a smooth curve over
`K`. Two proper models of `C` are dominated by a common proper model with normal total space
(`TauCeti.Model.exists_isProper_isNormalScheme_nonempty_hom`): the normalization of their common
refinement (`TauCeti.Model.exists_isProper_nonempty_hom`) in its generic fibre, which is finite
since `C` is smooth.

## Main results

* `TauCeti.Model.exists_isProper_isNormalScheme_nonempty_hom`: two proper models of a smooth curve
  are dominated by a common normal proper model.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Chapter 10
  (models of curves).
* The Stacks Project, Section 55.8, Models.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Model

universe u

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}

/-- **A normal common refinement.** Any two proper models `M` and `N` of a smooth curve `C`
receive morphisms of models from a common proper model with normal total space: the
normalization of their common refinement. -/
theorem exists_isProper_isNormalScheme_nonempty_hom [SmoothOfRelativeDimension 1 toK]
    (M N : Model R K C toK) [M.IsProper] [N.IsProper] :
    ∃ W : Model R K C toK, W.IsProper ∧ IsNormalScheme W.total ∧ Nonempty (W ⟶ M) ∧
      Nonempty (W ⟶ N) := by
  have : Smooth toK := SmoothOfRelativeDimension.smooth 1 toK
  obtain ⟨Q, hQ, ⟨a⟩, ⟨b⟩⟩ := exists_isProper_nonempty_hom M N
  exact ⟨Q.normalization, Q.isProper_normalization, Q.isNormalScheme_normalization_of_smooth,
    ⟨Q.normalizationHom ≫ a⟩, ⟨Q.normalizationHom ≫ b⟩⟩

end TauCeti.Model
