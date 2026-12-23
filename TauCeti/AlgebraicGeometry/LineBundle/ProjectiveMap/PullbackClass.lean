/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.TwistingSheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-!
# Line bundle classes through projective maps

The projective map of sections `s i` of a line bundle `L` without common zero pulls the twisting
sheaf `𝒪(1)` back to `L`. So if a morphism `ψ` composed with the projective map of a line bundle
`M` is the projective map of `L`, then `ψ^* [M] = [L]`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.mk_eq_pullback_projectiveMap`: `[L]` is the pullback of
  `[𝒪(1)]` along the projective map of `L`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_mk_eq_of_comp_projectiveMap_eq`: if
  `ψ ≫ (projective map of M) = (projective map of L)`, then `ψ^* [M] = [L]`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X Y : Scheme.{u}} {I R : Type u} [CommRing R]

/-- The class of a line bundle is the pullback of the class of `𝒪(1)` along the projective map
of sections without common zero. -/
theorem mk_eq_pullback_projectiveMap (L : InvertibleSheaf X) (s : I → Γ(L.obj, ⊤))
    (c : R →+* Γ(X, ⊤)) (hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    LineBundleClass.mk L = LineBundleClass.pullback (L.projectiveMap s c hs)
      (.mk ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1, inferInstance⟩) := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(L.projectiveMapPullbackTwistingSheafIso s c hs).symm⟩

/-- **Pullback of classes through projective maps.** If `ψ` followed by the projective map of
sections `s'` of `M` is the projective map of sections `s` of `L`, then `ψ^* [M] = [L]`. -/
theorem pullback_mk_eq_of_comp_projectiveMap_eq {L : InvertibleSheaf X} {s : I → Γ(L.obj, ⊤)}
    {c : R →+* Γ(X, ⊤)} {hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤} {M : InvertibleSheaf Y}
    {s' : I → Γ(M.obj, ⊤)} {c' : R →+* Γ(Y, ⊤)}
    {hs' : ⨆ i, M.obj.nonvanishingLocus (s' i) = ⊤} (ψ : X ⟶ Y)
    (h : ψ ≫ M.projectiveMap s' c' hs' = L.projectiveMap s c hs) :
    LineBundleClass.pullback ψ (.mk M) = .mk L := by
  rw [mk_eq_pullback_projectiveMap M s' c' hs', LineBundleClass.pullback_comp, h,
    ← mk_eq_pullback_projectiveMap]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
