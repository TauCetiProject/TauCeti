/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.CommonRefinement
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Normalization
import TauCeti.AlgebraicGeometry.Blowup.Tower.Domination
import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Modification
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Common resolutions of models

Let `R` be a discrete valuation ring with fraction field `K`, and let `C` be a smooth curve over
`K`. Given a proper model `M` of `C` whose total space is regular and integral, and any other
proper model `N`, there is a proper model `P` with regular total space mapping to both
(`TauCeti.Model.exists_isProper_isRegular_nonempty_hom`). In particular two regular proper models
with integral total spaces admit a common resolution. In the construction, the total space of `P`
is obtained from that of `M` by a finite sequence of blowups in closed points.

The proof normalizes a common proper refinement of `M` and `N` in its generic fibre, which is
finite since `C` is smooth, to a normal proper model `W` mapping to `M` and `N`
(`TauCeti.Model.exists_isProper_isNormalScheme_nonempty_hom`). This morphism is a
modification of total spaces of dimension two, and a tower of point blowups of the regular
surface `M.total` dominates it
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`). The tower changes
nothing over the generic fibre: a modification of the normal scheme `M.total` is an isomorphism
near every point of codimension at most one, and the points of the generic fibre have
codimension at most one (`TauCeti.Model.range_genericι_subset_isoLocus`). So its top is the total
space of a model (`TauCeti.Model.ofModification`).

## Main results

* `TauCeti.Model.exists_isProper_isNormalScheme_nonempty_hom`: two proper models of a smooth curve
  are dominated by a common normal proper model.
* `TauCeti.Model.exists_isProper_isRegular_nonempty_hom`: a regular proper model with integral
  total space and any proper model are dominated by a common regular proper model.

## References

* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Chapter 10
  (models of curves) and Section 9.2 (birational morphisms of regular fibred surfaces).
* The Stacks Project, Section 55.8, Models.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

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

/-- **Common resolution of models.** Let `C` be a smooth curve over the fraction field of a
discrete valuation ring, `M` a proper model of `C` whose total space is regular and integral, and
`N` any proper model of `C`. Then there is a proper model `P` of `C` with regular total space
admitting morphisms of models to both `M` and `N`. -/
theorem exists_isProper_isRegular_nonempty_hom [SmoothOfRelativeDimension 1 toK]
    (M N : Model R K C toK) [M.IsProper] [N.IsProper] [IsIntegral M.total] [IsRegular M.total] :
    ∃ P : Model R K C toK, P.IsProper ∧ IsRegular P.total ∧ Nonempty (P ⟶ M) ∧
      Nonempty (P ⟶ N) := by
  have := M.isNoetherian_total
  -- A normal proper model `W` maps to `M` and `N`.
  obtain ⟨W, hW, hWn, ⟨e⟩, ⟨b⟩⟩ := exists_isProper_isNormalScheme_nonempty_hom M N
  have : AlgebraicGeometry.IsProper M.toBase := ‹M.IsProper›
  have := isModification_hom e
  -- A tower of point blowups of `M.total` dominates `W`.
  obtain ⟨n, Z, T, h, hT, hh⟩ := e.hom.exists_isRegularPointTower_comp_eq_toBase
    (M.topologicalKrullDim_total_le (d := 1)) (W.topologicalKrullDim_total_le (d := 1))
  have := hT.isIntegral
  have := hT.isRegular
  have := hT.isModification_toBase
  have hg := M.range_genericι_subset_isoLocus T.toBase
  -- The lift `h` of the tower to `W` is a morphism of models.
  obtain ⟨k, -⟩ := exists_hom_eq_of_comp_hom_eq e (M.ofModificationHom T.toBase hg) h
    (hh.trans (M.ofModificationHom_hom T.toBase hg).symm)
  exact ⟨M.ofModification T.toBase hg, inferInstance, hT.isRegular,
    ⟨M.ofModificationHom T.toBase hg⟩, ⟨k ≫ b⟩⟩

end TauCeti.Model
