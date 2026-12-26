/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.HomogeneousCoordinates
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Coordinate.Section
public import TauCeti.AlgebraicGeometry.Scheme.OverPoints
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic

/-!
# Points of projective space with values in a field

Let `K` be a commutative ring and `Ω` a field that is a `K`-algebra. The points of the projective
space `Proj K[X_i | i ∈ ι]` over `K` with values in `Ω` are the points `[v]` with homogeneous
coordinates a nonzero vector `v` over `Ω`, up to scaling.

## Main definitions

* `TauCeti.AlgebraicGeometry.projectiveSpacePoint`: the point `[v]`.

## Main results

* `TauCeti.AlgebraicGeometry.isHomogeneousCoordinates_projectiveSpacePoint`: the coordinates of `v`
  are homogeneous coordinates of `[v]` for the sections `X_i` of `𝒪(1)`.
* `TauCeti.AlgebraicGeometry.exists_eq_projectiveSpacePoint`: every point is some `[v]`.
* `TauCeti.AlgebraicGeometry.projectiveSpacePoint_eq_iff`: `[v] = [w]` exactly when `w` is a
  multiple of `v` by a unit of `Ω`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Theorem 7.1.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.SchemePointTopology

universe u

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (K : Type u) [CommRing K] (Ω : Type u) [Field Ω] [Algebra K Ω] {ι : Type u}

local notation "ℙ" => Proj (MvPolynomial.homogeneousSubmodule ι K)

/-- The functions on `Spec Ω` given by the coordinates of a nonzero vector have no common zero. -/
private theorem iSup_nonvanishingLocus_ΓSpecIso_inv_eq_top {v : ι → Ω} (hv : v ≠ 0) :
    ⨆ i, (𝟙_ (InvertibleSheaf (Spec (.of Ω)))).obj.nonvanishingLocus
      ((Scheme.ΓSpecIso (.of Ω)).inv (v i)) = ⊤ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  refine InvertibleSheaf.iSup_nonvanishingLocus_tensorUnit_eq_top (top_unique (le_iSup_of_le i ?_))
  exact ((Spec (.of Ω)).basicOpen_of_isUnit
    ((IsUnit.mk0 _ hi).map (Scheme.ΓSpecIso (.of Ω)).inv.hom)).ge

/-- **The point `[v]` of projective space.** For a nonzero vector `v` over `Ω`, the point of
`Proj K[X_i | i ∈ ι]` over `K` with values in `Ω` and homogeneous coordinates `v`
(`TauCeti.AlgebraicGeometry.isHomogeneousCoordinates_projectiveSpacePoint`). -/
noncomputable def projectiveSpacePoint (v : ι → Ω) (hv : v ≠ 0) :
    Points (R := Ω) (ℙ ↘ Spec (.of K)) :=
  ⟨(𝟙_ (InvertibleSheaf (Spec (.of Ω)))).projectiveMap
      (fun i ↦ (Scheme.ΓSpecIso (.of Ω)).inv (v i))
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.algebraMap K Ω).appTop).hom
      (iSup_nonvanishingLocus_ΓSpecIso_inv_eq_top Ω hv),
    InvertibleSheaf.projectiveMap_appTop_toSpecCoeff _ _ _ _⟩

/-- The coordinates of `v` are homogeneous coordinates of the point `[v]`. -/
theorem isHomogeneousCoordinates_projectiveSpacePoint (v : ι → Ω) (hv : v ≠ 0) :
    (projectiveSpacePoint K Ω v hv).val.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1)
      (Proj.polynomialCoordinateSection ⊤) fun i ↦ (Scheme.ΓSpecIso (.of Ω)).inv (v i) := by
  have h := (𝟙_ (InvertibleSheaf (Spec (.of Ω)))).isHomogeneousCoordinates_comp_projectiveMap
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.algebraMap K Ω).appTop).hom
    (iSup_nonvanishingLocus_ΓSpecIso_inv_eq_top Ω hv)
    (Scheme.Hom.isHomogeneousCoordinates_appTop (𝟙 (Spec (.of Ω)))
      fun i ↦ (Scheme.ΓSpecIso (.of Ω)).inv (v i))
  rw [Category.id_comp] at h
  convert h using 1
  -- The point `[v]` is defined as this projective map.
  · rfl
  · funext i
    exact (congrArg (fun g : Γ(Spec (.of Ω), ⊤) ⟶ Γ(Spec (.of Ω), ⊤) ↦ g _)
      Scheme.Hom.id_appTop).symm

variable {K Ω}

/-- Two points of projective space with a common vector of homogeneous coordinates are equal. -/
private theorem eq_of_isHomogeneousCoordinates_twistingSheaf_one
    {x y : Points (R := Ω) (ℙ ↘ Spec (.of K))} {v : ι → Γ(Spec (.of Ω), ⊤)}
    (hx : x.val.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1)
      (Proj.polynomialCoordinateSection ⊤) v)
    (hy : y.val.IsHomogeneousCoordinates
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1)
      (Proj.polynomialCoordinateSection ⊤) v) : x = y :=
  Subtype.ext <| Proj.eq_of_isHomogeneousCoordinates_polynomialCoordinateSection
    (x.property.trans y.property.symm) hx hy

/-- **Every point of projective space has a coordinate vector.** Every point of
`Proj K[X_i | i ∈ ι]` over `K` with values in the field `Ω` is the point `[v]` of a nonzero vector
`v` over `Ω`. -/
theorem exists_eq_projectiveSpacePoint (x : Points (R := Ω) (ℙ ↘ Spec (.of K))) :
    ∃ (v : ι → Ω) (hv : v ≠ 0), x = projectiveSpacePoint K Ω v hv := by
  obtain ⟨w, hw⟩ := x.val.exists_isHomogeneousCoordinates_of_isLocalRing
    ⟨Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι K) 1, inferInstance⟩
    (Proj.polynomialCoordinateSection ⊤)
  have hw0 := hw.ΓSpecIso_hom_comp_ne_zero
    Proj.iSup_nonvanishingLocus_polynomialCoordinateSection_eq_top
  refine ⟨_, hw0, eq_of_isHomogeneousCoordinates_twistingSheaf_one hw ?_⟩
  simpa using isHomogeneousCoordinates_projectiveSpacePoint K Ω _ hw0

/-- The points `[v]` and `[w]` of projective space are equal exactly when `w` is a multiple of `v`
by a unit of `Ω`. -/
theorem projectiveSpacePoint_eq_iff {v w : ι → Ω} {hv : v ≠ 0} {hw : w ≠ 0} :
    projectiveSpacePoint K Ω v hv = projectiveSpacePoint K Ω w hw ↔ ∃ c : Ωˣ, w = c • v := by
  have h₁ := isHomogeneousCoordinates_projectiveSpacePoint K Ω v hv
  have h₂ := isHomogeneousCoordinates_projectiveSpacePoint K Ω w hw
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨c, hc⟩ := h₁.exists_units_eq_mul (h ▸ h₂)
    refine ⟨c.map (Scheme.ΓSpecIso (.of Ω)).hom.hom, funext fun i ↦ ?_⟩
    simpa [Units.smul_def] using congrArg (Scheme.ΓSpecIso (.of Ω)).hom (hc i)
  · rintro ⟨c, rfl⟩
    refine eq_of_isHomogeneousCoordinates_twistingSheaf_one
      (h₁.units_mul (c.map (Scheme.ΓSpecIso (.of Ω)).inv.hom)) ?_
    simpa [Units.smul_def] using h₂

end TauCeti.AlgebraicGeometry
