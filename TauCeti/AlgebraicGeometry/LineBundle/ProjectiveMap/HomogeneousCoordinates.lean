/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

/-!
# Homogeneous coordinates and the morphism to projective space

A family of global sections `s i` of a line bundle `L` on a scheme `X` without common zero
defines a morphism from `X` to projective space (`InvertibleSheaf.projectiveMap`). The image of
a point `x : T ⟶ X` under it is determined by a vector of homogeneous coordinates of `x`
(`Scheme.Hom.IsHomogeneousCoordinates`): two points with a common vector of homogeneous
coordinates, over the same point of the base, have the same image. If the morphism to projective
space is a monomorphism, as it is for a projective embedding, the two points are equal: the
homogeneous coordinates separate the points.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_isSectionLift_projectiveMap`: the projective
  map of the `s i` has a lift to sections from `𝒪(1)` to `L` that sends the coordinates to the
  `s i`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isHomogeneousCoordinates_comp_projectiveMap`:
  homogeneous coordinates of a point are homogeneous coordinates of its image in projective space.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.comp_projectiveMap_eq_of_isHomogeneousCoordinates`:
  two points with a common vector of homogeneous coordinates, possibly of two schemes with a line
  bundle and sections each, have the same image under the projective maps.
* `AlgebraicGeometry.Proj.eq_of_isHomogeneousCoordinates_polynomialCoordinateSection`: two points of
  projective space over the same point of the base with a common vector of homogeneous coordinates
  for the coordinate sections of `𝒪(1)` are equal.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_of_isHomogeneousCoordinates`: if the projective
  map is a monomorphism, two points with a common vector of homogeneous coordinates are equal.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_of_isHomogeneousCoordinates_of_comp_eq`: the same
  for two points over the same point of a base `Spec R`.
* `AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.apply_eq_appLE_sectionRatio_mul`: at a
  point of the chart where `s i` does not vanish, `v j` is `v i` times the value of `s j / s i`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isHomogeneousCoordinates_appLE_sectionRatio`: at such
  a point the values of the ratios `s j / s i` are homogeneous coordinates.

The proofs compare the two points through
`TauCeti.AlgebraicGeometry.InvertibleSheaf.projectiveMap_eq_of_iso`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1 and Proposition 7.3.
* [Stacks, Lemma 27.13.1](https://stacks.math.columbia.edu/tag/01NE).
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X T : Scheme.{u}} (L : InvertibleSheaf X) {R I : Type u} [CommRing R]
  {s : I → Γ(L.obj, ⊤)} (c : R →+* Γ(X, ⊤)) (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)
  {x y : T ⟶ X} {v : I → Γ(T, ⊤)}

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

/-- **Homogeneous coordinates in projective space.** Homogeneous coordinates of a point `x` of `X`
for the sections `s i` of `L` are homogeneous coordinates of its image under the projective map of
the `s i`, for the coordinate sections of `𝒪(1)`. -/
theorem isHomogeneousCoordinates_comp_projectiveMap (hx : x.IsHomogeneousCoordinates L.obj s v) :
    (x ≫ L.projectiveMap s c hcover).IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1)
      (Proj.polynomialCoordinateSection ⊤) v := by
  obtain ⟨Φ, hΦ, hΦs⟩ := L.exists_isSectionLift_projectiveMap c hcover
  obtain rfl : Φ ∘ Proj.polynomialCoordinateSection ⊤ = s := funext hΦs
  exact .of_isSectionLift hΦ hx

/-- **Homogeneous coordinates determine the points of projective space.** Two points of
`Proj R[X_i]` over the same point of `Spec R` with a common vector of homogeneous coordinates for
the coordinate sections of `𝒪(1)` are equal. -/
theorem _root_.AlgebraicGeometry.Proj.eq_of_isHomogeneousCoordinates_polynomialCoordinateSection
    {x y : T ⟶ Proj (MvPolynomial.homogeneousSubmodule I R)}
    (hxy : x ≫ Proj.toSpecCoeff _ = y ≫ Proj.toSpecCoeff _)
    (hx : x.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1)
      (Proj.polynomialCoordinateSection ⊤) v)
    (hy : y.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule I R) 1)
      (Proj.polynomialCoordinateSection ⊤) v) : x = y := by
  obtain ⟨Φ, hΦ, hΦv⟩ := Scheme.Hom.isHomogeneousCoordinates_iff.1 hx
  obtain ⟨Ψ, hΨ, hΨv⟩ := Scheme.Hom.isHomogeneousCoordinates_iff.1 hy
  obtain ⟨ex, hex⟩ := Scheme.Hom.isSectionLift_iff.1 hΦ
  obtain ⟨ey, hey⟩ := Scheme.Hom.isSectionLift_iff.1 hΨ
  -- Both points are the projective map of the functions `v i`, as sections of the unit line bundle,
  -- whose underlying sheaf is the structure sheaf by definition.
  let c' := ((Scheme.ΓSpecIso (.of R)).inv ≫ (x ≫ Proj.toSpecCoeff _).appTop).hom
  have hc : x ≫ Proj.toSpecCoeff _ = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c') :=
    (Scheme.toSpecΓ_SpecMap_eq_iff.mpr (CommRingCat.ofHom_hom _)).symm
  exact ((𝟙_ (InvertibleSheaf T)).eq_projectiveMap_of_pullback v c' x hc ex
      fun i ↦ (hex _).symm.trans (hΦv i)).trans
    ((𝟙_ (InvertibleSheaf T)).eq_projectiveMap_of_pullback v c' y (hxy.symm.trans hc) ey
      fun i ↦ (hey _).symm.trans (hΨv i)).symm

/-- A point `x` of `X` and a point `y'` of `Y` with a common vector of homogeneous coordinates, for
the sections `s i` of `L` on `X` and for the sections `s' i` of `L'` on `Y`, and with the same
composite with the coefficient maps, have the same image under the projective maps of the `s i`
and of the `s' i`. -/
theorem comp_projectiveMap_eq_of_isHomogeneousCoordinates
    {Y : Scheme.{u}} (L' : InvertibleSheaf Y) {s' : I → Γ(L'.obj, ⊤)} (c' : R →+* Γ(Y, ⊤))
    (hcover' : ⨆ i, L'.obj.nonvanishingLocus (s' i) = ⊤) {y' : T ⟶ Y}
    (hxy : x.appTop.hom.comp c = y'.appTop.hom.comp c')
    (hx : x.IsHomogeneousCoordinates L.obj s v) (hy : y'.IsHomogeneousCoordinates L'.obj s' v) :
    x ≫ L.projectiveMap s c hcover = y' ≫ L'.projectiveMap s' c' hcover' := by
  obtain ⟨Φ, hΦ, hΦv⟩ := Scheme.Hom.isHomogeneousCoordinates_iff.1 hx
  obtain ⟨Ψ, hΨ, hΨv⟩ := Scheme.Hom.isHomogeneousCoordinates_iff.1 hy
  obtain ⟨ex, hex⟩ := Scheme.Hom.isSectionLift_iff.1 hΦ
  obtain ⟨ey, hey⟩ := Scheme.Hom.isSectionLift_iff.1 hΨ
  -- The underlying sheaf of the unit line bundle `𝟙_ (InvertibleSheaf T)` is by definition the
  -- structure sheaf `𝟙_ T.Modules`, whose global sections are `Γ(T, ⊤)`. So the `v i` are
  -- sections of it, and `ex` and `ey` are isomorphisms with it.
  have hv : ⨆ i, (𝟙_ (InvertibleSheaf T)).obj.nonvanishingLocus (v i) = ⊤ :=
    iSup_nonvanishingLocus_tensorUnit_eq_top (hx.iSup_basicOpen_eq_top hcover)
  rw [L.comp_projectiveMap s c hcover x, L'.comp_projectiveMap s' c' hcover' y', ← hxy]
  exact (projectiveMap_eq_of_iso (N := 𝟙_ (InvertibleSheaf T)) _ _ _ _ hv ex
      fun i ↦ (hex _).symm.trans (hΦv i)).trans
    (projectiveMap_eq_of_iso (N := 𝟙_ (InvertibleSheaf T)) _ _ _ _ hv ey
      fun i ↦ (hey _).symm.trans (hΨv i)).symm

/-- **Homogeneous coordinates separate the points of a projective embedding.** If the projective
map of the sections `s i` of `L` is a monomorphism, two points of `X` with a common vector of
homogeneous coordinates, and with the same composite with the coefficient map, are equal. -/
theorem eq_of_isHomogeneousCoordinates [Mono (L.projectiveMap s c hcover)]
    (hxy : x.appTop.hom.comp c = y.appTop.hom.comp c)
    (hx : x.IsHomogeneousCoordinates L.obj s v) (hy : y.IsHomogeneousCoordinates L.obj s v) :
    x = y :=
  (cancel_mono (L.projectiveMap s c hcover)).1
    (L.comp_projectiveMap_eq_of_isHomogeneousCoordinates c hcover L c hcover hxy hx hy)

/-- If the projective map over `f : X ⟶ Spec R` of the sections `s i` of `L` is a monomorphism,
two points of `X` over the same point of `Spec R` with a common vector of homogeneous coordinates
are equal. -/
theorem eq_of_isHomogeneousCoordinates_of_comp_eq (f : X ⟶ Spec (.of R))
    [Mono (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)]
    (hxy : x ≫ f = y ≫ f)
    (hx : x.IsHomogeneousCoordinates L.obj s v) (hy : y.IsHomogeneousCoordinates L.obj s v) :
    x = y := by
  refine L.eq_of_isHomogeneousCoordinates ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover
    ?_ hx hy
  have h := congrArg (fun g ↦ ((Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop).hom) hxy
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_assoc] using h

end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- **Ratios of sections and homogeneous coordinates.** Let `v` be a vector of homogeneous
coordinates of a point `x` that maps into the locus where `s i` does not vanish. Then `v j` is `v i`
multiplied by the pull-back along `x` of the ratio `s j / s i`. -/
theorem AlgebraicGeometry.Scheme.Hom.IsHomogeneousCoordinates.apply_eq_appLE_sectionRatio_mul
    {X T : Scheme.{u}} {L : TauCeti.AlgebraicGeometry.InvertibleSheaf X} {I : Type u}
    {s : I → Γ(L.obj, ⊤)} {x : T ⟶ X} {v : I → Γ(T, ⊤)}
    (hv : x.IsHomogeneousCoordinates L.obj s v) {i : I}
    (hx : ⊤ ≤ x ⁻¹ᵁ L.obj.nonvanishingLocus (s i)) (j : I) :
    v j = x.appLE (L.obj.nonvanishingLocus (s i)) ⊤ hx (L.sectionRatio s i j) * v i :=
  hv.apply_eq_appLE_mul hx (by
    -- `homOfLE le_top` and `leTop` are equal morphisms of a preorder
    have := (L.sectionRatio_smul s i j).symm
    rw [L.sectionOnNonvanishing_def, L.sectionOnNonvanishing_def] at this
    exact this)

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

/-- At a point of the locus where `s i` does not vanish the ratios are homogeneous coordinates. -/
theorem isHomogeneousCoordinates_appLE_sectionRatio {X T : Scheme.{u}} {L : InvertibleSheaf X}
    {I : Type u} {s : I → Γ(L.obj, ⊤)} {x : T ⟶ X} {i : I}
    (hx : ⊤ ≤ x ⁻¹ᵁ L.obj.nonvanishingLocus (s i)) :
    x.IsHomogeneousCoordinates L.obj s
      fun j ↦ x.appLE (L.obj.nonvanishingLocus (s i)) ⊤ hx (L.sectionRatio s i j) := by
  -- `s i` pulls back to a nowhere vanishing section, so `x^* L` is trivial
  obtain ⟨v, hv⟩ := x.exists_isHomogeneousCoordinates L (by
    rw [LineBundleClass.pullback_mk]
    have hΦ := x.isSectionLift_of_iso (M := L.obj) (M' := ((InvertibleSheaf.pullback x).obj L).obj)
      (eqToIso (InvertibleSheaf.pullback_obj_obj x L).symm)
    exact LineBundleClass.mk_eq_one_of_top_le_nonvanishingLocus _
      (hx.trans_eq (hΦ.nonvanishingLocus_apply (s i)).symm)) s
  have hvi : IsUnit (v i) := by
    refine T.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun t _ ↦ (T.mem_basicOpen_top (v i) t).1 ?_
    rw [← hv.preimage_nonvanishingLocus i]
    exact hx (TopologicalSpace.Opens.mem_top t)
  convert hv.units_mul hvi.unit⁻¹ using 2 with j
  rw [hv.apply_eq_appLE_sectionRatio_mul hx j, mul_left_comm, IsUnit.val_inv_mul, mul_one]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
