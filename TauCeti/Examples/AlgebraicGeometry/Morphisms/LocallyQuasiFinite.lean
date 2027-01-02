/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Line
public import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import Mathlib.RingTheory.Polynomial.Nilpotent
import Mathlib.RingTheory.QuasiFinite.Polynomial

/-!
# Example: a smooth projection maps a proper closed subset onto its target

`AlgebraicGeometry.Scheme.Hom.exists_ne_zero_image_subset_zeroLocus` says that a locally
quasi-finite morphism `π : V ⟶ Spec R` from an integral affine scheme maps every closed subset
`Z ≠ V` into the zero locus `V(h)` of some nonzero `h : R`. This file shows that local
quasi-finiteness cannot be weakened to smoothness there.

Let `π : Spec R[X] ⟶ Spec R` be the affine line over a commutative ring `R`, the spectrum of the
algebra map `R → R[X]`. It is smooth of relative dimension one
(`AlgebraicGeometry.smoothOfRelativeDimension_SpecMap_algebraMap_polynomial`), and `Spec R[X]` is
integral and affine when `R` is a domain. The zero locus `Z = V(X)` of the coordinate is a proper
closed subset when `R` is nontrivial, yet `π` maps it onto `Spec R`, because `Z` contains the image
of the zero section `Spec R ⟶ Spec R[X]` (the spectrum of `Polynomial.constantCoeff`). Hence
`π '' Z ⊆ V(h)` only for nilpotent `h`, and over a reduced ring no nonzero `h` works. For
`R = k[x₀]` over a field `k` this is the projection `(x₀, x₁) ↦ x₀` of the plane onto the line,
with `Z` the line `x₁ = 0`; the coordinate ring `k[x₀, x₁]` is not algebraic over `k[x₀]`
(`Polynomial.transcendental_X`).
Accordingly `π` is neither locally quasi-finite nor étale, which Mathlib's
`Polynomial.not_quasiFiniteAt` also shows directly.

## Main results

All names are in the namespace `TauCeti.AlgebraicGeometry.BoundaryPolynomialExample`.

* `image_zeroLocus_X_eq_univ`: the projection maps `V(X)` onto `Spec R`.
* `zeroLocus_X_ne_univ`: for nontrivial `R`, `V(X)` is a proper closed subset of `Spec R[X]`.
* `image_zeroLocus_X_subset_zeroLocus_iff`: the image of `V(X)` lies in `V(h)` exactly when `h` is
  nilpotent.
* `not_exists_ne_zero_image_zeroLocus_X_subset_zeroLocus`: over a reduced ring, no nonzero `h`
  has `V(h)` containing the image of `V(X)`.
* `not_locallyQuasiFinite_SpecMap_algebraMap_polynomial` and
  `not_etale_SpecMap_algebraMap_polynomial`: for nontrivial `R`, the projection is neither locally
  quasi-finite nor étale.
-/

public section

open CategoryTheory Polynomial PrimeSpectrum _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.BoundaryPolynomialExample

variable (R : Type u) [CommRing R]

/-- The projection `Spec R[X] ⟶ Spec R` maps the zero locus `V(X)` of the coordinate onto
`Spec R`: every prime `p` of `R` is the image of the prime `p + (X)` of `R[X]`, the image of `p`
under the zero section. -/
theorem image_zeroLocus_X_eq_univ :
    Spec.map (CommRingCat.ofHom (algebraMap R R[X])) '' zeroLocus {X} = Set.univ := by
  refine (Set.image_congr fun q _ ↦ Spec.map_apply _ q).trans <|
    Set.eq_univ_of_forall fun p : PrimeSpectrum R ↦
      ⟨comap (constantCoeff (R := R)) p, (mem_zeroLocus _ _).mpr (by simp), ?_⟩
  refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
  simp

/-- Over a nontrivial ring, the zero locus `V(X)` of the coordinate is not all of `Spec R[X]`,
since `X` is not nilpotent. -/
theorem zeroLocus_X_ne_univ [Nontrivial R] :
    (zeroLocus {X} : Set (PrimeSpectrum R[X])) ≠ Set.univ := by
  rw [Ne, zeroLocus_eq_univ_iff, Set.singleton_subset_iff, SetLike.mem_coe, mem_nilradical,
    Polynomial.isNilpotent_iff]
  exact fun h ↦ not_isNilpotent_one (by simpa using h 1)

/-- The image of `V(X)` under the projection `Spec R[X] ⟶ Spec R` lies in the zero locus `V(h)`
exactly when `h` is nilpotent: that image is all of `Spec R`. -/
theorem image_zeroLocus_X_subset_zeroLocus_iff {h : R} :
    Spec.map (CommRingCat.ofHom (algebraMap R R[X])) '' zeroLocus {X} ⊆ zeroLocus {h} ↔
      IsNilpotent h := by
  rw [image_zeroLocus_X_eq_univ]
  exact Set.univ_subset_iff.trans <| (zeroLocus_eq_univ_iff _).trans <|
    Set.singleton_subset_iff.trans mem_nilradical

/-- Over a reduced ring, no nonzero `h : R` has zero locus containing the image of `V(X)` under
the projection `Spec R[X] ⟶ Spec R`. For a domain `R` this is the failure of the conclusion of
`AlgebraicGeometry.Scheme.Hom.exists_ne_zero_image_subset_zeroLocus` for the smooth projection
and the proper closed subset `V(X)`. -/
theorem not_exists_ne_zero_image_zeroLocus_X_subset_zeroLocus [IsReduced R] :
    ¬ ∃ h : R, h ≠ 0 ∧
      Spec.map (CommRingCat.ofHom (algebraMap R R[X])) '' zeroLocus {X} ⊆ zeroLocus {h} :=
  fun ⟨_, hh, hsub⟩ ↦ hh ((image_zeroLocus_X_subset_zeroLocus_iff R).mp hsub).eq_zero

/-- Over a nontrivial ring, the affine line `Spec R[X] ⟶ Spec R` is not locally quasi-finite:
`R[X]` is quasi-finite over `R` at no prime (`Polynomial.not_quasiFiniteAt`). -/
theorem not_locallyQuasiFinite_SpecMap_algebraMap_polynomial [Nontrivial R] :
    ¬ LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite), CommRingCat.hom_ofHom,
    RingHom.quasiFinite_algebraMap]
  intro _
  obtain ⟨P, hP⟩ := Ideal.exists_maximal R[X]
  exact Polynomial.not_quasiFiniteAt P inferInstance

/-- Over a nontrivial ring, the affine line `Spec R[X] ⟶ Spec R` is not étale, although it is
smooth of relative dimension one. -/
theorem not_etale_SpecMap_algebraMap_polynomial [Nontrivial R] :
    ¬ Etale (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) :=
  fun _ ↦ not_locallyQuasiFinite_SpecMap_algebraMap_polynomial R inferInstance

-- Over a domain, every hypothesis of `exists_ne_zero_image_subset_zeroLocus` other than local
-- quasi-finiteness holds for the projection and `V(X)`, and its conclusion fails; so the theorem
-- itself shows that the projection is not locally quasi-finite.
example [IsDomain R] :
    ¬ LocallyQuasiFinite (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) := fun _ ↦
  not_exists_ne_zero_image_zeroLocus_X_subset_zeroLocus R
    (Scheme.Hom.exists_ne_zero_image_subset_zeroLocus _ (isClosed_zeroLocus _)
      (zeroLocus_X_ne_univ R))

-- The projection is smooth of relative dimension one.
example : SmoothOfRelativeDimension 1 (Spec.map (CommRingCat.ofHom (algebraMap R R[X]))) :=
  inferInstance

end TauCeti.AlgebraicGeometry.BoundaryPolynomialExample
