/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyTate
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Generalizing

/-!
# Lifting generalizations along morphisms to analytic adic spaces

`TauCeti.AdicSpace.IsAnalytic.generalizingMap` shows that any morphism of adic spaces with
analytic target lifts generalizations. Over an open Tate affinoid of the target the assertion
reduces to `TauCeti.Huber.Pair.Hom.generalizingMap_spaComap_of_isTateRing` on a complete
affinoid chart in the source.

## References

* P. Scholze, *Étale cohomology of diamonds*, §2, before Lemma 2.5, p. 11.
-/

public section

open CategoryTheory TopologicalSpace Topology

namespace TauCeti.AdicSpace

open PreAdicSpace Huber ValuationSpectrum

universe u

/-- Every morphism to an analytic adic space lifts generalizations of points. -/
theorem IsAnalytic.generalizingMap {X Y : AdicSpace.{u}} (hY : Y.IsAnalytic) (f : X ⟶ Y) :
    GeneralizingMap f.hom.base := by
  intro x y hy
  -- Choose a Tate chart about the image, then a complete affinoid in its preimage.
  obtain ⟨V, hV, hxV⟩ := isAnalytic_iff.mp hY (f.hom.base x)
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨eV⟩⟩ := (isTateAffinoid_iff _).mp
    ((mem_propOpens_iff _).mp hV)
  let D := CompleteAffinoidOpen.ofRestrictIso S P hP (isSheaf_of_restrict_iso P hP eV) eV
  obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.mp
    (isBasis_affinoidOpens X.property.isLocallyAffinoid) (U := (Opens.map f.hom.base).obj V)
    (x := x) hxV
  obtain ⟨B, _, _, _, _, _, _, _, T, Q, hQ, hsheaf, ⟨eU⟩⟩ :=
    X.property.isSheafy.exists_complete_isSheaf_of_mem_affinoidOpens hU
  let C := CompleteAffinoidOpen.ofRestrictIso T Q hQ hsheaf eU
  obtain ⟨φ, hφ, -⟩ := D.existsUnique_pairHom_of_range_subset C f.hom <| by
    rintro _ ⟨b, rfl⟩
    rw [PreAdicSpace.comp_base_apply]
    have hb : C.hom.base b ∈ U := by
      rw [CompleteAffinoidOpen.ofRestrictIso_hom_base_apply]
      exact (eU.inv.base b).property
    exact ⟨_, CompleteAffinoidOpen.ofRestrictIso_hom_base S P hP
      (isSheaf_of_restrict_iso P hP eV) eV (hUV hb)⟩
  -- Both the map of charts and the open immersion of the target lift generalizations.
  have hc : GeneralizingMap (D.pairComap C φ).base := by
    let : IsTateRing D.Ring := inferInstanceAs (IsTateRing A)
    rw [CompleteAffinoidOpen.pairComap, presentationLimitPreAdicSpacePairComap_base]
    have h := φ.generalizingMap_spaComap_of_isTateRing
    rw [Pair.Hom.spaComap_def] at h
    exact h
  have hcomp := hc.comp D.hom.isOpenEmbedding.generalizingMap
  have hx : x ∈ Set.range C.hom.base :=
    ⟨_, CompleteAffinoidOpen.ofRestrictIso_hom_base T Q hQ hsheaf eU hxU⟩
  obtain ⟨b, hb⟩ := hx
  have he := D.pairComap_comp_hom_base C φ hφ
  have hby : y ⤳ (D.hom.base ∘ (D.pairComap C φ).base) b := by
    simpa only [Function.comp_apply, he, hb] using hy
  obtain ⟨a, hab, ha⟩ := hcomp hby
  exact ⟨C.hom.base a, hb ▸ hab.map C.hom.base.hom.continuous_toFun, (he a).symm.trans ha⟩

end TauCeti.AdicSpace
