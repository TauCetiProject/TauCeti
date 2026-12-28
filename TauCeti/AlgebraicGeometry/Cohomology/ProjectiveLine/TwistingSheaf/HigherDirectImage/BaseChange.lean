/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.BaseChange.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Base change of higher direct images of twists on the projective line

The higher direct image comparison is an isomorphism under scalar extension, including
for the scheme-theoretic fibre square over a point of the base spectrum.
Compare [Stacks Project, Lemma 30.8.4](https://stacks.math.columbia.edu/tag/01XX): its
higher direct image formulas for the twists on a projective bundle are compatible with base
change. Here the bundle comes from the trivial rank-two module, and the canonical comparison
map itself is proved to be an isomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)

/-- The canonical higher direct image comparison for a twist on the projective line is an
isomorphism along any extension of the coefficient ring. -/
theorem isIso_higherDirectImageBaseChange_app_twistingSheaf (S : Type u) [CommRing S] [Algebra R S]
    (m : ℤ) (q : ℕ) :
    IsIso ((higherDirectImageBaseChange (isPullback_baseChangeProjection R S).w q).app
      (Proj.twistingSheaf 𝒜 m)) :=
  let H := isPullback_baseChangeProjection R S
  (H.toCommSq.isIso_higherDirectImageBaseChange_app_iff_bijective_cohomologyBaseChange _ q).mpr
    (bijective_cohomologyBaseChange_twistingSheaf R S m q)

/-- The canonical higher direct image comparison for a twist on the projective line is an
isomorphism for the standard pullback along any morphism from an affine spectrum. -/
theorem isIso_higherDirectImageBaseChange_app_twistingSheaf_pullback
    {K : Type u} [CommRing K] (g : Spec (.of K) ⟶ Spec (.of R)) (m : ℤ) (q : ℕ) :
    IsIso ((higherDirectImageBaseChange (IsPullback.of_hasPullback
      (projectiveLine R ↘ Spec (.of R)) g).w q).app
        (Proj.twistingSheaf 𝒜 m)) := by
  let π := projectiveLine R ↘ Spec (.of R)
  obtain ⟨f, rfl⟩ : ∃ f : CommRingCat.of R ⟶ CommRingCat.of K, Spec.map f = g :=
    ⟨Spec.preimage g, Spec.map_preimage g⟩
  let : Algebra R K := f.hom.toAlgebra
  let H := IsPullback.of_hasPullback π (Spec.algebraMap R K)
  let : (pullback π (Spec.algebraMap R K)).Over (Spec (.of K)) := ⟨pullback.snd _ _⟩
  let : QuasiSeparated (pullback π (Spec.algebraMap R K) ↘ Spec (.of K)) :=
    quasiSeparated_isStableUnderBaseChange.of_isPullback H
      (show QuasiSeparated π from inferInstance)
  let J := isPullback_baseChangeProjection R K
  let e := H.isoIsPullback _ _ J
  let : e.hom.IsOver (Spec (.of K)) := ⟨H.isoIsPullback_hom_snd _ _ J⟩
  have hb := bijective_cohomologyBaseChange_of_isIso_of_bijective R K e.hom
    (H.isoIsPullback_hom_fst _ _ J)
    J.toCommSq H.toCommSq (Proj.twistingSheaf 𝒜 m) q
      (bijective_cohomologyBaseChange_twistingSheaf R K m q)
  exact
    (H.toCommSq.isIso_higherDirectImageBaseChange_app_iff_bijective_cohomologyBaseChange _ q).mpr hb

end TauCeti.AlgebraicGeometry.projectiveLine
