/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Line bundles with an affine projective map are ample

Let `L` be a line bundle on a scheme `X` with finitely many global sections `s i` without common
zero. If their morphism `p` to projective space is affine, then `L` is ample: `p` pulls the ample
twisting sheaf `𝒪(1)` back to `L`, and ampleness pulls back along affine morphisms. This applies
when `X` is proper over `Spec R` and `p` is a monomorphism: a proper monomorphism is a closed
immersion (Mathlib's `AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono`). So sections
that separate the points of a proper scheme over `Spec R`, together with their values in all
rings, give an ample line bundle.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isAmple_and_pullback_projectiveMap_eq`: the
  projective map pulls the ample twisting sheaf `𝒪(1)` back to `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_isAffineHom_projectiveMap`: a line
  bundle whose projective map is affine is ample.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_mono_projectiveMap`: on a scheme proper
  over `Spec R`, a line bundle whose projective map is a monomorphism is ample.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.6: a very ample line bundle on a
  scheme of finite type over a noetherian ring is ample.
* The pull-back of `𝒪(1)` along the projective map was the last step of
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsGloballyGenerated.isAmple_mk`
  (`TauCeti.AlgebraicGeometry.IntersectionNumber.Ample`), which now uses this file; that proof is
  adapted from
  [QPainleve's ampleness of globally generated line bundles positive on curves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/Ample.lean)
  (Apache 2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I R : Type u} [Finite I] [CommRing R]
  (s : I → Γ(L.obj, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- **The projective map pulls an ample `𝒪(1)` back to `L`.** If finitely many global sections
`s i` of `L` without common zero define the morphism to projective space over `R`, for any
coefficient map `c : R →+* Γ(X, ⊤)`, then some ample line bundle on projective space (the twisting
sheaf `𝒪(1)`) pulls back to `L`. -/
theorem exists_isAmple_and_pullback_projectiveMap_eq (c : R →+* Γ(X, ⊤)) :
    ∃ M : InvertibleSheaf (Proj (MvPolynomial.homogeneousSubmodule I R)),
      (LineBundleClass.mk M).IsAmple ∧
        LineBundleClass.pullback (L.projectiveMap s c hcover) (LineBundleClass.mk M) =
          LineBundleClass.mk L := by
  let A := MvPolynomial.homogeneousSubmodule I R
  have : CompactSpace (Proj A) := QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff A)
  refine ⟨⟨Proj.twistingSheaf A ((1 : ℕ) : ℤ), Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule (Proj.iSup_basicOpen_X_eq_top R I) 1⟩,
    Proj.isAmple_twistingSheaf MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
      (Proj.iSup_basicOpen_X_eq_top R I) one_pos, ?_⟩
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    L.projectiveMapPullbackTwistingSheafIso s c hcover⟩

/-- **A line bundle with an affine projective map is ample.** If finitely many global sections
`s i` of `L` without common zero define an affine morphism to projective space over `R`, for any
coefficient map `c : R →+* Γ(X, ⊤)`, then `L` is ample. -/
theorem isAmple_mk_of_isAffineHom_projectiveMap (c : R →+* Γ(X, ⊤))
    [IsAffineHom (L.projectiveMap s c hcover)] : (LineBundleClass.mk L).IsAmple := by
  obtain ⟨M, hM, hpM⟩ := L.exists_isAmple_and_pullback_projectiveMap_eq s hcover c
  exact hpM ▸ hM.pullback _

/-- **A line bundle with a monomorphic projective map on a proper scheme is ample.** Let `X` be
proper over `Spec R` via `f`, and let finitely many global sections `s i` of `L` without common
zero define a monomorphism to projective space over `R`. Then `L` is ample: the projective map is
a proper monomorphism, hence a closed immersion. -/
theorem isAmple_mk_of_mono_projectiveMap (f : X ⟶ Spec (.of R)) [IsProper f]
    [Mono (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)] :
    (LineBundleClass.mk L).IsAmple := by
  have := L.isProper_projectiveMap_appTop s hcover f
  have : IsClosedImmersion (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
      hcover) := (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, inferInstance⟩
  exact L.isAmple_mk_of_isAffineHom_projectiveMap s hcover
    ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

end TauCeti.AlgebraicGeometry.InvertibleSheaf
