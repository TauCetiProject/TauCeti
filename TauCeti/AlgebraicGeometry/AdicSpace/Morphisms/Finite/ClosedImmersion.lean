/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.ClosedImmersion.Restrict

/-!
# Closed immersions of adic spaces are finite

A morphism of adic spaces which is a closed immersion of the underlying pre-adic spaces is finite
(Huber 1996, 1.4.5).

The charts of a closed immersion are quotient morphisms `Spa(A ⧸ J) ⟶ Spa(A)` of Huber pairs which
need not be complete, whereas the charts of a finite morphism are complete and Hausdorff. Over the
rational subset `R({1}/1)`, which is the whole space, the quotient morphism is the morphism induced
by a quotient mapping of the completed pairs, and a quotient mapping is finite.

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

/-- **Finite complete model of a quotient morphism.** For a sheafy Huber pair `(A, A⁺)` and an
ideal `J` with sheafy quotient pair, the quotient morphism `Spa(A ⧸ J) ⟶ Spa(A)` is isomorphic to
the morphism induced by a finite morphism of complete Hausdorff Huber pairs. -/
private theorem exists_isFinite_model_quotientComap {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] (S : Pair A) (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ S.plus) (J : Ideal A)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (S.quotient J).plus))
      (presentationLimitPresheaf (P.quotient J) (S.quotient J).plus))
    (hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T2Space B) (_ : IsHuberRing B)
      (U : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ U.plus)
      (C : Type u) (_ : CommRing C) (_ : UniformSpace C) (_ : IsUniformAddGroup C)
      (_ : IsTopologicalRing C) (_ : CompleteSpace C) (_ : T2Space C) (_ : IsHuberRing C)
      (W : Pair C) (R : PairOfDefinition C) (hR : R.ringOfDefinition ≤ W.plus)
      (φ : Pair.Hom U W) (_ : φ.IsFinite)
      (hsW : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa W.plus))
        (presentationLimitPresheaf R W.plus))
      (e : presentationLimitPreAdicSpace Q U.plus
          U.isRingOfIntegralElements.isPowerBounded_of_mem hQ ≅
        presentationLimitPreAdicSpace P S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hP)
      (e' : presentationLimitPreAdicSpace R W.plus
          W.isRingOfIntegralElements.isPowerBounded_of_mem hR ≅
        presentationLimitPreAdicSpace (P.quotient J) (S.quotient J).plus
          (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
          (P.quotient_ringOfDefinition_le_quotient_plus hP J)),
      presentationLimitPreAdicSpaceComap φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus
          U.isRingOfIntegralElements.isPowerBounded_of_mem
          W.isRingOfIntegralElements.isPowerBounded_of_mem hQ hR hsW ≫ e.hom =
        e'.hom ≫ presentationLimitPreAdicSpaceQuotientComap S P hP J hsheaf := by
  classical
  -- Complete both pairs by the rational localisation `R({1}/1)`, which is the whole space.
  obtain ⟨B, _, _, _, _, _, _, _, U, Q, hQ, C, _, _, _, _, _, _, _, W, R, hR, π, hπ, hsW,
      v, u, _, _, hvr, hur, hsq⟩ :=
    exists_quotientComap_rationalSubset_square S P hP J hsheaf (T := {1}) (s := 1) (by simp) hsA
  have hv : Set.range v.base = Set.range (𝟙 (presentationLimitPreAdicSpace P S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hP) : _ ⟶ _).base := by
    rw [hvr]
    ext z
    simp only [spaBasicOpen_singleton_one, Opens.coe_top,
      Set.mem_univ, id_toHom, AlgebraicGeometry.PresheafedSpace.id_base, TopCat.hom_id,
      ContinuousMap.coe_id, Set.range_id, true_iff]
    trivial
  have hu : Set.range u.base = Set.range (𝟙 (presentationLimitPreAdicSpace (P.quotient J)
      (S.quotient J).plus (S.quotient J).isRingOfIntegralElements.isPowerBounded_of_mem
      (P.quotient_ringOfDefinition_le_quotient_plus hP J)) : _ ⟶ _).base := by
    rw [hur]
    ext z
    simp only [Finset.image_singleton, map_one,
      spaBasicOpen_singleton_one, Opens.coe_top,
      Set.mem_univ, id_toHom, AlgebraicGeometry.PresheafedSpace.id_base, TopCat.hom_id,
      ContinuousMap.coe_id, Set.range_id, true_iff]
    trivial
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, U, Q, hQ, C, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, W, R, hR, π, hπ.isFinite, hsW,
    IsOpenImmersion.isoOfRangeEq v (𝟙 _) hv, IsOpenImmersion.isoOfRangeEq u (𝟙 _) hu, ?_⟩
  have he := IsOpenImmersion.isoOfRangeEq_hom_comp v (𝟙 _) hv
  have he' := IsOpenImmersion.isoOfRangeEq_hom_comp u (𝟙 _) hu
  rw [Category.comp_id] at he he'
  rw [he, he']
  exact hsq

/-- **Closed immersions are finite** (Huber 1996, 1.4.5): a morphism of adic spaces which is a
closed immersion of the underlying pre-adic spaces is finite. -/
theorem IsFinite.of_isClosedImmersion {X Y : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : PreAdicSpace.IsClosedImmersion f.hom) : IsFinite f := by
  refine (isFinite_iff f).mpr <| (targetLocally_iff f).mpr fun y ↦ ?_
  obtain ⟨V, hyV, A, _, _, _, _, S, P, hP, J, -, hsheaf, eV, eU, hfac⟩ :=
    (isClosedImmersion_iff f.hom).mp hf y
  have hsA : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf P S.plus) :=
    ObjectProperty.prop_of_iso isSheafy eV (isSheafy_restrict _ Y.property.isSheafy)
  obtain ⟨B, _, _, _, _, _, _, _, U, Q, hQ, C, _, _, _, _, _, _, _, W, R, hR, φ, hφ, hsW,
      e, e', hsq⟩ :=
    exists_isFinite_model_quotientComap S P hP J hsheaf hsA
  refine ⟨V, hyV, B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, U, Q, hQ, C, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, W, R, hR, φ, hφ, hsW,
    eV ≪≫ e.symm, eU ≪≫ e'.symm, ?_⟩
  rw [hfac]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    reassoc_of% hsq, Iso.inv_hom_id_assoc]

end TauCeti.AdicSpace
