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
  -- Choose a Tate chart about the image, then refine a source chart over it.
  obtain ⟨V, hV, hxV⟩ := isAnalytic_iff.mp hY (f.hom.base x)
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, ⟨eV⟩⟩ := (isTateAffinoid_iff _).mp
    ((mem_propOpens_iff _).mp hV)
  let D := CompleteAffinoidOpen.ofRestrictIso S P hP (isSheaf_of_restrict_iso P hP eV) eV
  obtain ⟨C₀, c, hc⟩ := CompleteAffinoidOpen.exists_mem_range_hom_base
    X.property.isLocallyAffinoid X.property.isSheafy x
  obtain ⟨T, s, hT, -, b, φ, hb, hφ⟩ := CompleteAffinoidOpen.exists_ofRationalLocalization_lift
    C₀.pairOfDefinition C₀.le_plus C₀.isSheaf C₀.hom D f.hom (a₀ := c)
    (d₀ := eV.hom.base ⟨_, hxV⟩) (by
      rw [PreAdicSpace.comp_base_apply, hc]
      exact (CompleteAffinoidOpen.ofRestrictIso_hom_base S P hP _ eV hxV).symm)
  let C := C₀.rationalLocalization T s hT
  have hb : C.hom.base b = x := hb.trans hc
  -- Both the map of charts and the open immersion of the target lift generalizations.
  have hc : GeneralizingMap (D.pairComap C φ).base := by
    let : IsTateRing D.Ring := inferInstanceAs (IsTateRing A)
    rw [CompleteAffinoidOpen.pairComap, presentationLimitPreAdicSpacePairComap_base]
    have h := φ.generalizingMap_spaComap_of_isTateRing
    rw [Pair.Hom.spaComap_def] at h
    exact h
  have hcomp := hc.comp D.hom.isOpenEmbedding.generalizingMap
  have he := D.pairComap_comp_hom_base C φ hφ
  have hby : y ⤳ (D.hom.base ∘ (D.pairComap C φ).base) b := by
    simpa only [Function.comp_apply, he, hb] using hy
  obtain ⟨a, hab, ha⟩ := hcomp hby
  exact ⟨C.hom.base a, hb ▸ hab.map C.hom.base.hom.continuous_toFun, (he a).symm.trans ha⟩

end TauCeti.AdicSpace
