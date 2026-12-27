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
zero. Their morphism `p` to projective space pulls the twisting sheaf `𝒪(1)` back to `L`. If `p` is
affine, then `L` is ample, since `𝒪(1)` is ample and ampleness pulls back along affine morphisms.
This applies when `X` is proper over `Spec R` and `p` is locally quasi-finite: a proper locally
quasi-finite morphism is finite (Mathlib's
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`). In particular it applies when `p`
is a monomorphism, that is, injective on `T`-valued points for every scheme `T`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_projectiveMap_mk_twistingSheaf`: the
  projective map pulls the class of `𝒪(1)` back to the class of `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_isAffineHom_projectiveMap`: a line
  bundle whose projective map is affine is ample.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_locallyQuasiFinite_projectiveMap`:
  on a scheme proper over `Spec R`, a line bundle whose projective map is locally quasi-finite is
  ample.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isAmple_mk_of_mono_projectiveMap`: on a scheme proper
  over `Spec R`, a line bundle whose projective map is a monomorphism is ample.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.6: a very ample line bundle on a
  scheme of finite type over a noetherian ring is ample.
* The proof that the projective map pulls the ample `𝒪(1)` back to `L` is adapted from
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

omit [Finite I] in
/-- **The projective map pulls `𝒪(1)` back to `L`.** If global sections `s i` of `L` without common
zero define the morphism to projective space over `R`, for any coefficient map
`c : R →+* Γ(X, ⊤)`, then it pulls the class of the twisting sheaf `𝒪(1)` back to the class of
`L`. The underlying isomorphism of sheaves is `projectiveMapPullbackTwistingSheafIso`. -/
theorem pullback_projectiveMap_mk_twistingSheaf (c : R →+* Γ(X, ⊤)) :
    LineBundleClass.pullback (L.projectiveMap s c hcover)
        (LineBundleClass.mk ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1,
          inferInstance⟩) =
      LineBundleClass.mk L := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
    L.projectiveMapPullbackTwistingSheafIso s c hcover⟩

/-- **A line bundle with an affine projective map is ample.** If finitely many global sections
`s i` of `L` without common zero define an affine morphism to projective space over `R`, for any
coefficient map `c : R →+* Γ(X, ⊤)`, then `L` is ample. -/
theorem isAmple_mk_of_isAffineHom_projectiveMap (c : R →+* Γ(X, ⊤))
    [IsAffineHom (L.projectiveMap s c hcover)] : (LineBundleClass.mk L).IsAmple := by
  have : CompactSpace (Proj (MvPolynomial.homogeneousSubmodule I R)) :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff _)
  rw [← L.pullback_projectiveMap_mk_twistingSheaf s hcover c]
  -- `Proj.isAmple_twistingSheaf` is stated for the degree `((1 : ℕ) : ℤ)`, which is `1`
  exact (Proj.isAmple_twistingSheaf MvPolynomial.X MvPolynomial.X_mem_homogeneousSubmodule
    (Proj.iSup_basicOpen_X_eq_top R I) one_pos).pullback _

/-- **A line bundle with a locally quasi-finite projective map on a proper scheme is ample.** Let
`X` be proper over `Spec R` via `f`, and let finitely many global sections `s i` of `L` without
common zero define, with the coefficient map `R →+* Γ(X, ⊤)` induced by `f`, a locally quasi-finite
morphism to projective space over `R`. Then `L` is ample: the projective map is proper and locally
quasi-finite, hence finite. -/
theorem isAmple_mk_of_locallyQuasiFinite_projectiveMap (f : X ⟶ Spec (.of R)) [IsProper f]
    [LocallyQuasiFinite
      (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)] :
    (LineBundleClass.mk L).IsAmple := by
  have := L.isProper_projectiveMap_appTop s hcover f
  have := IsFinite.of_isProper_of_locallyQuasiFinite
    (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)
  exact L.isAmple_mk_of_isAffineHom_projectiveMap s hcover
    ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom

/-- **A line bundle with a monomorphic projective map on a proper scheme is ample.** Let `X` be
proper over `Spec R` via `f`, and let finitely many global sections `s i` of `L` without common
zero define, with the coefficient map `R →+* Γ(X, ⊤)` induced by `f`, a monomorphism to
projective space over `R`. Then `L` is ample, since a proper monomorphism is locally
quasi-finite. -/
theorem isAmple_mk_of_mono_projectiveMap (f : X ⟶ Spec (.of R)) [IsProper f]
    [Mono (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)] :
    (LineBundleClass.mk L).IsAmple := by
  have := L.isProper_projectiveMap_appTop s hcover f
  exact L.isAmple_mk_of_locallyQuasiFinite_projectiveMap s hcover f

end TauCeti.AlgebraicGeometry.InvertibleSheaf
