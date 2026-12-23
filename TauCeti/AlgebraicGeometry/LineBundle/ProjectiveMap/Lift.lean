/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Reduced

/-!
# Morphisms into a projectively embedded scheme from matching homogeneous coordinates

Let `L` be a line bundle on a scheme `X` with sections `s i` without common zero, and `L'` a line
bundle on a scheme `Y` with sections `s' i`, indexed by the same set, whose projective map is a
closed immersion. Suppose that there are points `x j` of `X` and `y j` of `Y` such that `x j` and
`y j` have a common vector of homogeneous coordinates, for the `s i` and for the `s' i`, and the
same composite with the coefficient maps of the two projective maps. If `X` is
reduced and the `x j` are dense in `X`, there is a morphism `ψ : X ⟶ Y` with `ψ (x j) = y j` whose
composite with the projective map of the `s' i` is the projective map of the `s i`; and for such a
morphism `ψ^* L' ≅ L`, by an isomorphism that carries the pull-back of each `s' i` to `s i`.

This is how a map between the points of two projectively embedded schemes that is given by a
change of sections, such as a map of complex tori written in theta functions, is shown to be a
morphism of schemes that respects the two line bundles.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_comp_projectiveMap_eq_of_dense`:
  the morphism `ψ`, from a dense family of pairs of points with common homogeneous coordinates.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isSectionLift_projectiveMap`: the projective
  map of the `s i` has a lift to sections from `𝒪(1)` to `L` that sends the coordinates to the
  `s i`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isSectionLift_of_comp_projectiveMap_eq`: a
  morphism `ψ` whose composite with the projective map of the `s' i` is the projective map of the
  `s i` has a lift to sections that sends each `s' i` to `s i`; in particular `ψ^* L' ≅ L`.

## References

* R. Hartshorne, *Algebraic Geometry*, II.7.1 and II.7.12, for morphisms to projective space and
  sections of line bundles.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X Y T : Scheme.{u}} (L : InvertibleSheaf X) (L' : InvertibleSheaf Y) {R I : Type u}
  [CommRing R] {s : I → Γ(L.obj, ⊤)} {s' : I → Γ(L'.obj, ⊤)} (c : R →+* Γ(X, ⊤))
  (c' : R →+* Γ(Y, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
  (hcover' : ⨆ i, L'.obj.nonvanishingLocus (s' i) = ⊤)

/-- The projective map of the sections `s i` of `L` has a lift to sections, from `𝒪(1)` to `L`,
that sends the `i`-th coordinate to `s i`. -/
theorem exists_isSectionLift_projectiveMap :
    ∃ Φ, (L.projectiveMap s c hcover).IsSectionLift
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1) L.obj Φ ∧
      ∀ i, Φ (Proj.polynomialCoordinateSection (R := R) (I := I) ⊤ i) = s i :=
  ⟨_, Scheme.Hom.isSectionLift_of_iso _ (L.projectiveMapPullbackTwistingSheafIso s c hcover),
    fun i ↦ by
      rw [Scheme.Hom.pullbackSectionsLE_top]
      exact L.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hcover i⟩

/-- A morphism `ψ : X ⟶ Y` whose composite with the projective map of the sections `s' i` of `L'`
is the projective map of the sections `s i` of `L` has a lift to sections, from `L'` to `L`, that
sends each `s' i` to `s i`. In particular `ψ^* L' ≅ L`. -/
theorem exists_isSectionLift_of_comp_projectiveMap_eq (ψ : X ⟶ Y)
    (h : ψ ≫ L'.projectiveMap s' c' hcover' = L.projectiveMap s c hcover) :
    ∃ Φ : Γ(L'.obj, ⊤) → Γ(L.obj, ⊤), ψ.IsSectionLift L'.obj L.obj Φ ∧ ∀ i, Φ (s' i) = s i := by
  obtain ⟨Φ, hΦ, hΦs⟩ := L.exists_isSectionLift_projectiveMap c hcover
  obtain ⟨Φ', hΦ', hΦs'⟩ := L'.exists_isSectionLift_projectiveMap c' hcover'
  obtain ⟨Ψ, hΨ, hΨΦ⟩ := hΦ'.exists_isSectionLift_comp_eq (g := ψ) (h ▸ hΦ)
  exact ⟨Ψ, hΨ, fun i ↦ by rw [← hΦs' i, hΨΦ, hΦs i]⟩

/-- **A morphism from matching homogeneous coordinates.** Let `X` be a reduced scheme, `L` a line
bundle on `X` with sections `s i` without common zero, and `L'` a line bundle on `Y` whose
sections `s' i` define a closed immersion into projective space. Let `x j` be points of `X` whose
images are dense, and `y j` points of `Y`, such that `x j` and `y j` have a common vector of
homogeneous coordinates, for the `s i` and for the `s' i`, and the same composite with the
coefficient maps. Then there is a morphism `ψ : X ⟶ Y` with `x j ≫ ψ = y j` for all `j`, whose
composite with the projective map of the `s' i` is the projective map of the `s i`. -/
theorem exists_comp_projectiveMap_eq_of_dense [IsReduced X]
    [IsClosedImmersion (L'.projectiveMap s' c' hcover')]
    {J : Type*} {x : J → (T ⟶ X)} {y : J → (T ⟶ Y)} {v : J → I → Γ(T, ⊤)}
    (hd : Dense (⋃ j, Set.range (x j)))
    (hxy : ∀ j, (x j).appTop.hom.comp c = (y j).appTop.hom.comp c')
    (hx : ∀ j, (x j).IsHomogeneousCoordinates L.obj s (v j))
    (hy : ∀ j, (y j).IsHomogeneousCoordinates L'.obj s' (v j)) :
    ∃ ψ : X ⟶ Y, ψ ≫ L'.projectiveMap s' c' hcover' = L.projectiveMap s c hcover ∧
      ∀ j, x j ≫ ψ = y j := by
  have key (j : J) : x j ≫ L.projectiveMap s c hcover = y j ≫ L'.projectiveMap s' c' hcover' :=
    L.comp_projectiveMap_eq_of_isHomogeneousCoordinates c hcover L' c' hcover'
      (hxy j) (hx j) (hy j)
  obtain ⟨ψ, hψ⟩ := IsClosedImmersion.exists_comp_eq_of_dense (L'.projectiveMap s' c' hcover')
    (L.projectiveMap s c hcover) hd (by
      rintro _ ⟨_, hz, rfl⟩
      obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨y j t, by rw [← Scheme.Hom.comp_apply, ← key j, Scheme.Hom.comp_apply]⟩)
  refine ⟨ψ, hψ, fun j ↦ (cancel_mono (L'.projectiveMap s' c' hcover')).1 ?_⟩
  rw [Category.assoc, hψ, key j]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
