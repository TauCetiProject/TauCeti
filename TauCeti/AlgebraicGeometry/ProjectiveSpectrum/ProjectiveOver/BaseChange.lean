/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.BaseChange

/-!
# Base change of projective schemes

Projectivity over an affine base persists under extension of scalars along any ring map.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct AlgebraicGeometry

namespace AlgebraicGeometry

open TauCeti.SymmetricAlgebra

universe u

/-- Projectivity over an affine base is preserved by scalar extension. -/
theorem Scheme.IsProjectiveOver.of_isPullback
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    [X.IsProjectiveOver R] {π : Y ⟶ X}
    (h : IsPullback π (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))) :
    Y.IsProjectiveOver S := by
  obtain ⟨M, _, _, _, f, hf, hfR⟩ := Scheme.IsProjectiveOver.exists_isClosedImmersion
    (R := R) (X := X)
  let hproj := Proj.isPullback_symmetricAlgebra_baseChange R S M
  let e := hproj.isoPullback
  let p := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let q := projToSpec R M
  have hf' : f ≫ q = X ↘ Spec (.of R) := by
    simpa only [over_eq_projToSpec] using hfR.comp_over
  let f' : Over.mk (X ↘ Spec (.of R)) ⟶ Over.mk q := Over.homMk f hf'
  let g := (Over.pullback p).map f'
  have hg : IsClosedImmersion g.left :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) p f' hf
  have hg' : g.left ≫ pullback.snd q p = pullback.snd (X ↘ Spec (.of R)) p := Over.w g
  have he : e.inv ≫ projToSpec S (S ⊗[R] M) = pullback.snd q p := hproj.isoPullback_inv_snd
  have hY : (h.isoPullback.hom ≫ g.left ≫ e.inv).IsOver (Spec (.of S)) := ⟨by
    simp only [over_eq_projToSpec, Category.assoc, he, hg']
    exact h.isoPullback_hom_snd⟩
  exact ⟨⟨S ⊗[R] M, inferInstance, inferInstance, inferInstance,
    h.isoPullback.hom ≫ g.left ≫ e.inv, inferInstance, hY⟩⟩

end AlgebraicGeometry
