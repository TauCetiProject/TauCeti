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
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Lift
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
finite since `C` is smooth, to a normal proper model `W` mapping to `M`. This morphism is a
modification of total spaces of dimension two, and a tower of point blowups of the regular
surface `M.total` dominates it
(`AlgebraicGeometry.Scheme.Hom.exists_isRegularPointTower_comp_eq_toBase`). The tower changes
nothing over the generic fibre: a modification of the normal scheme `M.total` is an isomorphism
near every point of codimension at most one, and the points of the generic fibre have
codimension at most one (`TauCeti.Model.range_genericι_subset_isoLocus`). So its top is the total
space of a model (`TauCeti.Model.ofModification`).

## Main results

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

/-- **Common resolution of models.** Let `C` be a smooth curve over the fraction field of a
discrete valuation ring, `M` a proper model of `C` whose total space is regular and integral, and
`N` any proper model of `C`. Then there is a proper model `P` of `C` with regular total space
admitting morphisms of models to both `M` and `N`. -/
theorem exists_isProper_isRegular_nonempty_hom [SmoothOfRelativeDimension 1 toK]
    (M N : Model R K C toK) [M.IsProper] [N.IsProper] [IsIntegral M.total] [IsRegular M.total] :
    ∃ P : Model R K C toK, P.IsProper ∧ IsRegular P.total ∧ Nonempty (P ⟶ M) ∧
      Nonempty (P ⟶ N) := by
  have := M.isNoetherian_total
  have : Smooth toK := SmoothOfRelativeDimension.smooth 1 toK
  obtain ⟨Q, hQ, ⟨a⟩, ⟨b⟩⟩ := exists_isProper_nonempty_hom M N
  -- The normalization `W` of the common refinement is a normal proper model mapping to `M`.
  have : IsNormalScheme Q.normalization.total := Q.isNormalScheme_normalization_of_smooth
  have := Q.isProper_normalization
  let e := Q.normalizationHom ≫ a
  have : AlgebraicGeometry.IsProper M.toBase := ‹M.IsProper›
  have := isModification_hom e
  -- A tower of point blowups of `M.total` dominates `W`.
  obtain ⟨n, Z, T, h, hT, hh⟩ := e.hom.exists_isRegularPointTower_comp_eq_toBase
    (M.topologicalKrullDim_total_le (d := 1))
    (Q.normalization.topologicalKrullDim_total_le (d := 1))
  have := hT.isIntegral
  have := hT.isRegular
  have := hT.isModification_toBase
  have hg := M.range_genericι_subset_isoLocus T.toBase
  -- The lift `h` of the tower to `W` is a morphism of models.
  have hgen : T.toBase.liftOfRangeSubsetIsoLocus M.genericι hg ≫ h = Q.normalization.genericι := by
    have := M.isOpenImmersion_genericι
    have := M.nonempty_generic
    have : IsIntegral C := isIntegral_of_isOpenImmersion M.genericι
    have : IsDominant ((T.toBase.liftOfRangeSubsetIsoLocus M.genericι hg ≫ h) ≫ e.hom) := by
      rw [Category.assoc, hh, Scheme.Hom.liftOfRangeSubsetIsoLocus_comp]; infer_instance
    refine IsModification.hom_ext e.hom ?_
    rw [Category.assoc, hh, Scheme.Hom.liftOfRangeSubsetIsoLocus_comp, genericι_hom]
  let k : M.ofModification T.toBase hg ⟶ Q.normalization :=
    { hom := h
      overBase := by
        rw [ofModification_toBase, ← e.overBase]
        exact (reassoc_of% hh) M.toBase
      genericFiber := genericFiberMapOfHom_genericFiberIso_hom_left _ _
        (by rw [genericι_ofModification]; exact hgen) }
  exact ⟨M.ofModification T.toBase hg, inferInstance, hT.isRegular,
    ⟨M.ofModificationHom T.toBase hg⟩, ⟨k ≫ Q.normalizationHom ≫ b⟩⟩

end TauCeti.Model
