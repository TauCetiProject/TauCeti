/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Chart
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Restrict

/-!
# Closed immersions of adic spaces are finite

A morphism of adic spaces which is a closed immersion of the underlying pre-adic spaces is finite
(Huber 1996, 1.4.5).

The charts of a closed immersion are quotient morphisms `Spa(A ⧸ J) ⟶ Spa(A)` of Huber pairs which
need not be complete, whereas the charts of a finite morphism are complete and Hausdorff. Over the
rational subset `R({1}/1)`, which is the whole space, the quotient morphism is induced by a quotient
mapping between the Huber pairs of two complete affinoid opens
(`TauCeti.ValuationSpectrum.exists_quotientComap_rationalSubset_square`), and a quotient mapping is
finite.

## Main results

* `TauCeti.AdicSpace.IsFinite.of_isClosedImmersion`: closed immersions are finite.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.4, 1.4.5.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open Huber Huber.PairOfDefinition ValuationSpectrum PreAdicSpace

universe u

/-- **Closed immersions are finite** (Huber 1996, 1.4.5): a morphism of adic spaces which is a
closed immersion of the underlying pre-adic spaces is finite. -/
theorem IsFinite.of_isClosedImmersion {X Y : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : PreAdicSpace.IsClosedImmersion f.hom) : IsFinite f := by
  classical
  refine (isFinite_iff f).mpr <| (targetLocally_iff f).mpr fun y ↦ ?_
  obtain ⟨V, hyV, A, _, _, _, _, S, P, hP, J, -, hsheaf, eV, eU, hfac⟩ :=
    (isClosedImmersion_iff f.hom).mp hf y
  have hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus) :=
    ObjectProperty.prop_of_iso isSheafy eV (isSheafy_restrict _ Y.property.isSheafy)
  -- Over `R({1}/1)`, which is all of `Spa(A)`, `f` is induced by a quotient mapping `π` between the
  -- Huber pairs of two complete affinoid opens `CY` and `CX`.
  obtain ⟨CY, CX, π, hπ, hYr, hXr, hsq⟩ :=
    exists_quotientComap_rationalSubset_square S P hP J hsheaf (f := f.hom) (T := {1}) (s := 1)
      (eV.inv ≫ Y.obj.ofRestrict V.isOpenEmbedding)
      (eU.inv ≫ X.obj.ofRestrict ((Opens.map f.hom.base).obj V).isOpenEmbedding)
      (Eq.symm ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq eU).mpr hfac))) (by simp) hsA
  -- An isomorphism onto an open subspace, followed by the inclusion, has this open as its image.
  have himage {Z W : PreAdicSpace.{u}} (U : Opens Z) (e : W ⟶ Z.restrict U.isOpenEmbedding)
      [IsIso e] {R : Set W} (hR : R = Set.univ) :
      (e ≫ Z.ofRestrict U.isOpenEmbedding).base '' R = (U : Set Z) := by
    subst hR
    have hrange : Set.range (e ≫ Z.ofRestrict U.isOpenEmbedding).base =
        Set.range (Z.ofRestrict U.isOpenEmbedding).base :=
      (PreAdicSpace.isHomeomorph_base_of_isIso e).surjective.range_comp
        (⇑(Z.ofRestrict U.isOpenEmbedding).base)
    exact Set.image_univ.trans (hrange.trans (Opens.set_range_inclusion' U))
  -- Over `R({1}/1)` nothing is cut out, both in `Spa(A)` and in `Spa(A ⧸ J)`.
  have hYtop : (spaBasicOpen S.plus {1} 1 : Set (spa S.plus)) = Set.univ :=
    (congrArg SetLike.coe (spaBasicOpen_singleton_one _)).trans TopologicalSpace.Opens.coe_top
  have hXopen : spaBasicOpen (S.quotient J).plus (({1} : Finset A).image (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J 1) = ⊤ := by
    rw [Finset.image_singleton, map_one, spaBasicOpen_singleton_one]
  have hXtop : (spaBasicOpen (S.quotient J).plus (({1} : Finset A).image (Ideal.Quotient.mk J))
      (Ideal.Quotient.mk J 1) : Set (spa (S.quotient J).plus)) = Set.univ :=
    (congrArg SetLike.coe hXopen).trans TopologicalSpace.Opens.coe_top
  -- So the images of `CY` and `CX` are `V` and `f⁻¹(V)`.
  have hV : (V : Set Y.obj) = Set.range CY.hom.base :=
    (hYr.trans (himage V eV.inv hYtop)).symm
  have hU : ((Opens.map f.hom.base).obj V : Set X.obj) = Set.range CX.hom.base :=
    (hXr.trans (himage ((Opens.map f.hom.base).obj V) eU.inv hXtop)).symm
  obtain ⟨eU', eV', hfac'⟩ :=
    CompleteAffinoidOpen.exists_ofRestrict_comp_eq_of_pairComap_comp_hom CY CX π hsq hU hV
  exact ⟨V, hyV, CY.Ring, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, CY.pair, CY.pairOfDefinition, CY.le_plus, CX.Ring, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CX.pair, CX.pairOfDefinition, CX.le_plus, π, hπ.isFinite, CX.isSheaf, eV', eU', hfac'⟩

end TauCeti.AdicSpace
