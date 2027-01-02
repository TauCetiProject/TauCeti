/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.OverScheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
public import TauCeti.NumberTheory.Dwork.Pencil.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.RingTheory.Localization.Away.Polynomial

/-!
# The Dwork pencil as a smooth projective family

Let `N ≥ 1`. The **Dwork pencil** `Y` is the family of hypersurfaces
`X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` in `ℙ^{N-1}` over the parameter scheme
`T₀ = Spec A[t, (N (1 - tᴺ))⁻¹]`, the affine line over a base ring `A` without the locus where the
degree `N` or the discriminant factor `1 - tᴺ` fails to be invertible. For `A = ℤ` this is the
projective line over `ℤ[1/N]` minus `∞` and the `N`-th roots of unity.

The projection `Y ⟶ T₀` is projective and smooth of relative dimension `N - 2`, by the Jacobian
criterion and the computation of the zeros of the gradient in
`TauCeti.NumberTheory.Dwork.Pencil.Basic`. For `N ≥ 3` it has integral, and hence connected,
geometric fibres. For a scheme `T` over `A`, the morphisms `T ⟶ T₀` over `A` correspond to the
functions `t` on `T` such that `N` and `1 - tᴺ` are invertible, and the pullback of `Y` along such a
morphism is the family over `T` with the same equation in the parameter `t`. In particular the fibre
of `Y` over a point `t` of `T₀` with values in a field is the hypersurface `∑ Xᵢᴺ = N t ∏ Xᵢ` over
that field, and for `t = 0` it is the Fermat hypersurface `∑ Xᵢᴺ = 0`.

## Main definitions

* `TauCeti.Dwork.hypersurface N t`: the hypersurface `∑ Xᵢᴺ = N t ∏ Xᵢ` in `ℙ^{N-1}` over a ring
  `R`, for `t : R`.
* `TauCeti.Dwork.relativeHypersurface N t`: the same over a scheme `T`, for a global function `t`.
* `TauCeti.Dwork.ParameterRing N A`: the coordinate ring `A[t, (N (1 - tᴺ))⁻¹]` of `T₀`, with its
  coordinate `TauCeti.Dwork.ParameterRing.parameter N A`.
* `TauCeti.Dwork.pencilBase N A` and `TauCeti.Dwork.pencil N A`: the parameter scheme `T₀` and the
  Dwork pencil over it.
* `TauCeti.Dwork.pencilBaseParameter f`: the parameter on `T` of a morphism `f : T ⟶ T₀`, and
  `TauCeti.Dwork.pencilBaseLift t hN ht`: the morphism with a given parameter `t`.

## Main results

* `TauCeti.Dwork.ParameterRing.algHomEquiv`: the universal property of the coordinate ring of `T₀`,
  and `TauCeti.Dwork.pencilBaseParameter_pencilBaseLift`, `TauCeti.Dwork.pencilBase_hom_ext`: that
  of `T₀` for arbitrary schemes over `A`.
* `TauCeti.Dwork.smoothOfRelativeDimension_hypersurface` and
  `TauCeti.Dwork.smoothOfRelativeDimension_pencil`: smoothness of relative dimension `N - 2`.
* `TauCeti.Dwork.geometricallyIntegral_hypersurface`, `TauCeti.Dwork.geometricallyIntegral_pencil`
  and `TauCeti.Dwork.geometricallyConnected_pencil`: the geometric fibres for `N ≥ 3`.
* `TauCeti.Dwork.isPullback_relativeHypersurfaceToPencil`: the pullback of the pencil along any
  morphism `T ⟶ T₀`.
* `TauCeti.Dwork.isPullback_hypersurfaceToPencil`: the fibre at a ring-valued parameter.
* `TauCeti.Dwork.isPullback_hypersurfaceToRelativeHypersurface`: the fibre of a family over a scheme
  `T` at a ring-valued point of `T`, compatibly with the projections to the pencil
  (`TauCeti.Dwork.hypersurfaceToRelativeHypersurface_comp_eq_hypersurfaceToPencil`).
* `TauCeti.Dwork.hypersurfaceZeroIso` and `TauCeti.Dwork.isPullback_fermatToPencil`: the fibre at
  `t = 0` is the Fermat hypersurface.

## References

* L. Qian, *Potential automorphy for GL_n*, arXiv:2104.09761, §3.
* T. Barnet-Lamb, D. Geraghty, M. Harris and R. Taylor, *A family of Calabi–Yau varieties and
  potential automorphy II*, Publ. RIMS 47 (2011), §4.
* G. Boxer, F. Calegari, T. Gee, J. Newton and J. Thorne, *The Ramanujan and Sato–Tate
  conjectures for Bianchi modular forms*, §4.1.
* The parameter ring and the smoothness of the pencil are adapted from
  [Tau Ceti PR #56821](https://github.com/TauCetiProject/TauCeti/pull/56821) by Vilin97.
-/

public section

open CategoryTheory AlgebraicGeometry MvPolynomial TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace TauCeti.Dwork

/-! ### The Dwork hypersurface over a ring -/

section Hypersurface

variable (N : ℕ)

/-- Changing coefficients along `φ` in the ideal of the Dwork equation changes the parameter. -/
theorem toIdeal_ideal_pencilPolynomial_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {t : R} {s : S} (h : φ t = s) :
    (projectiveHypersurface.ideal (isHomogeneous_pencilPolynomial N s)).toIdeal =
      (projectiveHypersurface.ideal (isHomogeneous_pencilPolynomial N t)).toIdeal.map (map φ) :=
  projectiveHypersurface.toIdeal_ideal_map φ _ _ (by rw [map_pencilPolynomial, h])

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The **Dwork hypersurface** `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` in `ℙ^{N-1}` over the ring `R`, at the
parameter `t : R`. -/
noncomputable abbrev hypersurface (t : R) : Scheme.{u} :=
  projectiveHypersurface.{u, 0} (isHomogeneous_pencilPolynomial N t)

variable (R) in
/-- The Dwork hypersurface at `t = 0` is the **Fermat hypersurface** `X₁ᴺ + ⋯ + X_Nᴺ = 0`. -/
noncomputable def hypersurfaceZeroIso :
    hypersurface N (0 : R) ≅
      projectiveHypersurface.{u, 0} (isHomogeneous_psum (σ := Fin N) R N) :=
  projectiveHypersurface.isoOfEq _ _ (pencilPolynomial_zero N)

/-- The identification of the Dwork hypersurface at `t = 0` with the Fermat hypersurface lies over
the base. -/
@[simp, reassoc]
theorem hypersurfaceZeroIso_hom_over :
    (hypersurfaceZeroIso N R).hom ≫
        (projectiveHypersurface.{u, 0} (isHomogeneous_psum (σ := Fin N) R N) ↘ Spec (.of R)) =
      hypersurface N (0 : R) ↘ Spec (.of R) :=
  projectiveHypersurface.isoOfEq_hom_over _ _ _

/-- The identification of the Dwork hypersurface at `t = 0` with the Fermat hypersurface is the
identity on homogeneous coordinates: it commutes with the closed immersions into `ℙ^{N-1}`. -/
@[reassoc (attr := simp)]
theorem hypersurfaceZeroIso_hom_projι :
    (hypersurfaceZeroIso N R).hom ≫
        (projectiveHypersurface.ideal (isHomogeneous_psum (σ := Fin N) R N)).projι =
      (projectiveHypersurface.ideal (isHomogeneous_pencilPolynomial N (0 : R))).projι :=
  projectiveHypersurface.isoOfEq_hom_projι _ _ _

/-- The projection between Dwork hypersurfaces covering a homomorphism `φ` of coefficient rings that
sends the parameter `t` to `s`. -/
noncomputable def hypersurfaceMap (φ : R →+* S) {t : R} {s : S} (h : φ t = s) :
    hypersurface N s ⟶ hypersurface N t :=
  letI := φ.toAlgebra
  (projectiveHypersurface.ideal _).projCoeffMap _ (toIdeal_ideal_pencilPolynomial_map N φ h)

theorem hypersurfaceMap_def (φ : R →+* S) {t : R} {s : S} (h : φ t = s) :
    hypersurfaceMap N φ h =
      letI := φ.toAlgebra
      (projectiveHypersurface.ideal _).projCoeffMap _
        (toIdeal_ideal_pencilPolynomial_map N φ h) :=
  (rfl)

/-- **The Dwork hypersurface commutes with base change** along any ring homomorphism. -/
theorem isPullback_hypersurfaceMap (φ : R →+* S) {t : R} {s : S} (h : φ t = s) :
    IsPullback (hypersurfaceMap N φ h) (hypersurface N s ↘ Spec (.of S))
      (hypersurface N t ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ)) :=
  let := φ.toAlgebra
  (projectiveHypersurface.ideal _).isPullback_projCoeffMap _
    (toIdeal_ideal_pencilPolynomial_map N φ h)

/-- The projection covering the identity of the coefficient ring is the identity. -/
@[simp]
theorem hypersurfaceMap_id {t : R} (h : RingHom.id R t = t) :
    hypersurfaceMap N (RingHom.id R) h = 𝟙 _ := by
  let := (RingHom.id R).toAlgebra
  rw [hypersurfaceMap_def,
    HomogeneousIdeal.projCoeffMap_eq_id _ (RingHom.algebraMap_toAlgebra _)]

/-- The projections covering `ψ : S →+* R'` and `φ : R →+* S` compose to the projection covering
`ψ.comp φ`. -/
@[reassoc]
theorem hypersurfaceMap_comp {R' : Type u} [CommRing R'] (φ : R →+* S) (ψ : S →+* R') {t : R}
    {s : S} {t' : R'} (h : φ t = s) (h' : ψ s = t') :
    hypersurfaceMap N ψ h' ≫ hypersurfaceMap N φ h =
      hypersurfaceMap N (ψ.comp φ) (by rw [RingHom.comp_apply, h, h']) :=
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S R' := .of_algebraMap_eq' rfl
  (projectiveHypersurface.ideal _).projCoeffMap_comp _ _ _ _

variable {N} {t : R}

/-- Over every field over `R`, the gradient of the Dwork equation vanishes at no nonzero point. -/
private theorem exists_aeval_pderiv_ne_zero (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N))
    (K : Type u) [Field K] [Algebra R K] {b : Fin N → K} (hb : b ≠ 0) :
    ∃ j, aeval b (pderiv j (pencilPolynomial N t)) ≠ 0 := by
  refine exists_aeval_pderiv_pencilPolynomial_ne_zero ?_ (fun h ↦ ?_) hb
  · simpa using (hN.map (algebraMap R K)).ne_zero
  · exact (ht.map (algebraMap R K)).ne_zero (by simp [h])

/-- **The Dwork hypersurface is smooth** of relative dimension `N - 2` over any ring in which `N`
and `1 - tᴺ` are invertible. -/
theorem smoothOfRelativeDimension_hypersurface [NeZero N] (hN : IsUnit (N : R))
    (ht : IsUnit (1 - t ^ N)) :
    SmoothOfRelativeDimension (N - 2) (hypersurface N t ↘ Spec (.of R)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact projectiveHypersurface.smoothOfRelativeDimension _ fun K _ _ _ _ hb _ ↦
    exists_aeval_pderiv_ne_zero hN ht K hb

/-- **The Dwork hypersurface has integral geometric fibres** when `N ≥ 3`, over any ring in which
`N` and `1 - tᴺ` are invertible. For `N = 3` and `t = 1`, the geometric fibre over a field in which
`3` is invertible is a triangle of lines, so the condition on `t` is needed. -/
theorem geometricallyIntegral_hypersurface (hN3 : 3 ≤ N) (hN : IsUnit (N : R))
    (ht : IsUnit (1 - t ^ N)) :
    GeometricallyIntegral (hypersurface N t ↘ Spec (.of R)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
  exact projectiveHypersurface.geometricallyIntegral _ (by omega) (by omega) fun K _ _ _ _ hb _ ↦
    exists_aeval_pderiv_ne_zero hN ht K hb

end Hypersurface

/-! ### The parameter scheme -/

section ParameterRing

variable (N : ℕ) (A : Type u) [CommRing A]

/-- The coordinate ring `A[t, (N (1 - tᴺ))⁻¹]` of the parameter scheme of the Dwork pencil over the
base ring `A`: the parameters `t` for which `N` and `1 - tᴺ` are invertible. -/
abbrev ParameterRing : Type u :=
  Localization.Away ((N : Polynomial A) * (1 - Polynomial.X ^ N))

namespace ParameterRing

/-- The coordinate `t` on the parameter scheme of the Dwork pencil. -/
noncomputable def parameter : ParameterRing N A :=
  algebraMap (Polynomial A) (ParameterRing N A) Polynomial.X

theorem parameter_def :
    parameter N A = algebraMap (Polynomial A) (ParameterRing N A) Polynomial.X :=
  (rfl)

/-- The degree `N` of the pencil is invertible on the parameter scheme. -/
theorem isUnit_natCast : IsUnit (N : ParameterRing N A) := by
  simpa using IsLocalization.Away.isUnit_of_dvd (S := ParameterRing N A)
    ((N : Polynomial A) * (1 - Polynomial.X ^ N)) (dvd_mul_right _ _)

/-- On the parameter scheme, `t` avoids the `N`-th roots of unity. -/
theorem isUnit_one_sub_parameter_pow : IsUnit (1 - parameter N A ^ N) := by
  have h := IsLocalization.Away.isUnit_of_dvd (S := ParameterRing N A)
    ((N : Polynomial A) * (1 - Polynomial.X ^ N)) (dvd_mul_left (1 - Polynomial.X ^ N) _)
  rwa [RingHom.map_sub, map_one, map_pow, ← parameter_def] at h

variable {N A} {R : Type*} [CommRing R] [Algebra A R]

/-- **The universal property of the parameter ring**: the points of the parameter scheme over `A`
with values in an `A`-algebra `R` are the `t : R` such that `N` and `1 - tᴺ` are invertible. -/
noncomputable def algHomEquiv :
    (ParameterRing N A →ₐ[A] R) ≃ {t : R // IsUnit (N : R) ∧ IsUnit (1 - t ^ N)} :=
  (IsLocalization.Away.polynomialAlgHomEquiv ((N : Polynomial A) * (1 - Polynomial.X ^ N))
    (ParameterRing N A) R).trans (Equiv.subtypeEquivRight fun t ↦ by simp [IsUnit.mul_iff])

@[simp]
theorem coe_algHomEquiv_apply (f : ParameterRing N A →ₐ[A] R) :
    (algHomEquiv f : R) = f (parameter N A) :=
  IsLocalization.Away.coe_polynomialAlgHomEquiv_apply f

/-- The homomorphism of `A`-algebras out of the parameter ring with value `t` at the coordinate, for
`t` in an `A`-algebra in which `N` and `1 - tᴺ` are invertible. -/
noncomputable def lift (t : R) (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    ParameterRing N A →ₐ[A] R :=
  algHomEquiv.symm ⟨t, hN, ht⟩

@[simp]
theorem algHomEquiv_symm_apply (t : {t : R // IsUnit (N : R) ∧ IsUnit (1 - t ^ N)}) :
    algHomEquiv.symm t = lift (A := A) t.val t.property.left t.property.right :=
  (rfl)

@[simp]
theorem lift_parameter (t : R) (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    lift (A := A) t hN ht (parameter N A) = t := by
  rw [← coe_algHomEquiv_apply, lift, Equiv.apply_symm_apply]

/-- A homomorphism of `A`-algebras out of the parameter ring is determined by its value at the
coordinate. -/
@[ext]
theorem algHom_ext {f g : ParameterRing N A →ₐ[A] R}
    (h : f (parameter N A) = g (parameter N A)) : f = g :=
  algHomEquiv.injective (Subtype.ext (by simpa using h))

end ParameterRing

end ParameterRing

/-! ### The Dwork pencil -/

section Pencil

variable (N : ℕ) (A : Type u) [CommRing A]

/-- The **parameter scheme** `T₀ = Spec A[t, (N (1 - tᴺ))⁻¹]` of the Dwork pencil over the base ring
`A`. -/
noncomputable abbrev pencilBase : Scheme.{u} :=
  Spec (.of (ParameterRing N A))

/-- **The Dwork pencil** `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` in `ℙ^{N-1}` over the parameter scheme
`TauCeti.Dwork.pencilBase N A`. -/
noncomputable abbrev pencil : Scheme.{u} :=
  hypersurface N (ParameterRing.parameter N A)

/-- **The Dwork pencil is smooth** of relative dimension `N - 2` over its parameter scheme. -/
instance smoothOfRelativeDimension_pencil [NeZero N] :
    SmoothOfRelativeDimension (N - 2) (pencil N A ↘ pencilBase N A) :=
  smoothOfRelativeDimension_hypersurface (ParameterRing.isUnit_natCast N A)
    (ParameterRing.isUnit_one_sub_parameter_pow N A)

/-- The Dwork pencil is projective over its parameter scheme. -/
instance isHProjective_pencil : IsHProjective (pencil N A ↘ pencilBase N A) :=
  (isHProjective_iff_isProjectiveOver _ _).mpr inferInstance

variable {N} in
/-- **The geometric fibres of the Dwork pencil are integral** for `N ≥ 3`. -/
theorem geometricallyIntegral_pencil (hN : 3 ≤ N) :
    GeometricallyIntegral (pencil N A ↘ pencilBase N A) :=
  geometricallyIntegral_hypersurface hN (ParameterRing.isUnit_natCast N A)
    (ParameterRing.isUnit_one_sub_parameter_pow N A)

variable {N} in
/-- The geometric fibres of the Dwork pencil are connected for `N ≥ 3`. -/
theorem geometricallyConnected_pencil (hN : 3 ≤ N) :
    GeometricallyConnected (pencil N A ↘ pencilBase N A) :=
  have := geometricallyIntegral_pencil A hN
  inferInstance

variable {N A} {R : Type u} [CommRing R] [Algebra A R]

/-- The projection to the Dwork pencil from the Dwork hypersurface at a parameter `t : R` for which
`N` and `1 - tᴺ` are invertible. -/
noncomputable def hypersurfaceToPencil (t : R) (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    hypersurface N t ⟶ pencil N A :=
  hypersurfaceMap N (ParameterRing.lift (A := A) t hN ht).toRingHom
    (ParameterRing.lift_parameter t hN ht)

theorem hypersurfaceToPencil_def (t : R) (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    hypersurfaceToPencil t hN ht =
      hypersurfaceMap N (ParameterRing.lift (A := A) t hN ht).toRingHom
        (ParameterRing.lift_parameter t hN ht) :=
  (rfl)

/-- **The fibre of the Dwork pencil at a ring-valued parameter** `t : R`, for example with `R` a
field in which `N ≠ 0` and `tᴺ ≠ 1`, is the hypersurface `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` over `R`. -/
theorem isPullback_hypersurfaceToPencil (t : R) (hN : IsUnit (N : R)) (ht : IsUnit (1 - t ^ N)) :
    IsPullback (hypersurfaceToPencil t hN ht) (hypersurface N t ↘ Spec (.of R))
      (pencil N A ↘ pencilBase N A)
      (Spec.map (CommRingCat.ofHom (ParameterRing.lift (A := A) t hN ht).toRingHom)) :=
  isPullback_hypersurfaceMap N _ _

/-- The projections from the Dwork hypersurfaces at `t : R` and at its image `s` under a
homomorphism `φ` of `A`-algebras to the Dwork pencil are compatible. -/
@[reassoc (attr := simp)]
theorem hypersurfaceMap_hypersurfaceToPencil {S : Type u} [CommRing S] [Algebra A S]
    (φ : R →ₐ[A] S) {t : R} {s : S} (h : (φ : R →+* S) t = s) (hN : IsUnit (N : R))
    (ht : IsUnit (1 - t ^ N)) :
    hypersurfaceMap N (φ : R →+* S) h ≫ hypersurfaceToPencil (A := A) t hN ht =
      hypersurfaceToPencil s (by simpa using hN.map φ) (by simpa [← h] using ht.map φ) := by
  have hφ : φ.comp (ParameterRing.lift (A := A) t hN ht) =
      ParameterRing.lift s (by simpa using hN.map φ) (by simpa [← h] using ht.map φ) :=
    ParameterRing.algHom_ext (by simpa using h)
  subst h
  simp only [hypersurfaceToPencil_def, ← hφ]
  exact hypersurfaceMap_comp N _ _ _ _

/-- **The fibre of the Dwork pencil at `t = 0` is the Fermat hypersurface** `X₁ᴺ + ⋯ + X_Nᴺ = 0`,
over any ring in which `N` is invertible. -/
theorem isPullback_fermatToPencil [NeZero N] (hN : IsUnit (N : R)) :
    IsPullback
      ((hypersurfaceZeroIso N R).inv ≫ hypersurfaceToPencil (A := A) 0 hN (by simp [NeZero.ne N]))
      (projectiveHypersurface.{u, 0} (isHomogeneous_psum (σ := Fin N) R N) ↘ Spec (.of R))
      (pencil N A ↘ pencilBase N A)
      (Spec.map (CommRingCat.ofHom
        (ParameterRing.lift (A := A) (0 : R) hN (by simp [NeZero.ne N])).toRingHom)) :=
  .of_iso (isPullback_hypersurfaceToPencil (A := A) 0 hN (by simp [NeZero.ne N]))
    (hypersurfaceZeroIso N R) (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    (by simp) (by simp)

end Pencil

/-! ### Base change along morphisms from arbitrary schemes -/

section BaseChange

variable (N : ℕ) {T T' : Scheme.{u}}

/-- The **family of Dwork hypersurfaces** `X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` in `ℙ^{N-1}` over a scheme
`T`, for a global function `t` on `T`. -/
noncomputable abbrev relativeHypersurface (t : Γ(T, ⊤)) : Scheme.{u} :=
  (projectiveHypersurface.ideal (isHomogeneous_pencilPolynomial N t)).relativeProj

variable {N} in
/-- The projection between families of Dwork hypersurfaces covering a morphism `g : T' ⟶ T`, where
the parameter `t'` on `T'` is the pullback of the parameter `t` on `T`. -/
noncomputable def relativeHypersurfaceMap (g : T' ⟶ T) {t : Γ(T, ⊤)} {t' : Γ(T', ⊤)}
    (h : g.appTop t = t') : relativeHypersurface N t' ⟶ relativeHypersurface N t :=
  (projectiveHypersurface.ideal _).relativeProjMap g _
    (toIdeal_ideal_pencilPolynomial_map N g.appTop.hom h)

theorem relativeHypersurfaceMap_def (g : T' ⟶ T) {t : Γ(T, ⊤)} {t' : Γ(T', ⊤)}
    (h : g.appTop t = t') :
    relativeHypersurfaceMap (N := N) g h = (projectiveHypersurface.ideal _).relativeProjMap g _
      (toIdeal_ideal_pencilPolynomial_map N g.appTop.hom h) :=
  (rfl)

/-- **Families of Dwork hypersurfaces commute with every base change** `g : T' ⟶ T`. -/
theorem isPullback_relativeHypersurfaceMap (g : T' ⟶ T) {t : Γ(T, ⊤)} {t' : Γ(T', ⊤)}
    (h : g.appTop t = t') :
    IsPullback (relativeHypersurfaceMap g h) (relativeHypersurface N t' ↘ T')
      (relativeHypersurface N t ↘ T) g :=
  (projectiveHypersurface.ideal _).isPullback_relativeProjMap g _ _

/-- The projection covering the identity of `T` is the identity. -/
@[simp]
theorem relativeHypersurfaceMap_id {t : Γ(T, ⊤)} (h : (𝟙 T : T ⟶ T).appTop t = t) :
    relativeHypersurfaceMap (N := N) (𝟙 T) h = 𝟙 _ :=
  (projectiveHypersurface.ideal _).relativeProjMap_id _

/-- The projections covering `g' : T'' ⟶ T'` and `g : T' ⟶ T` compose to the projection covering
`g' ≫ g`. -/
@[reassoc]
theorem relativeHypersurfaceMap_comp {T'' : Scheme.{u}} (g' : T'' ⟶ T') (g : T' ⟶ T)
    {t : Γ(T, ⊤)} {t' : Γ(T', ⊤)} {t'' : Γ(T'', ⊤)} (h : g.appTop t = t')
    (h' : g'.appTop t' = t'') :
    relativeHypersurfaceMap (N := N) g' h' ≫ relativeHypersurfaceMap g h =
      relativeHypersurfaceMap (g' ≫ g)
        (by rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h, h']) :=
  (projectiveHypersurface.ideal _).relativeProjMap_comp _ _ _ _ _ _

variable {N} {A : Type u} [CommRing A]

/-- The parameter on `T` of a morphism `f : T ⟶ T₀` to the parameter scheme of the Dwork pencil: the
pullback of the coordinate `t`. -/
noncomputable def pencilBaseParameter (f : T ⟶ pencilBase N A) : Γ(T, ⊤) :=
  f.specHomRingHom (ParameterRing.parameter N A)

theorem pencilBaseParameter_def (f : T ⟶ pencilBase N A) :
    pencilBaseParameter f = f.specHomRingHom (ParameterRing.parameter N A) :=
  (rfl)

/-- The parameter of a composite morphism is the pullback of the parameter. -/
@[simp]
theorem pencilBaseParameter_comp (g : T' ⟶ T) (f : T ⟶ pencilBase N A) :
    pencilBaseParameter (g ≫ f) = g.appTop (pencilBaseParameter f) := by
  rw [pencilBaseParameter_def, pencilBaseParameter_def, Scheme.Hom.comp_specHomRingHom,
    RingHom.comp_apply]

/-- The degree `N` is invertible on every scheme over the parameter scheme. -/
theorem isUnit_natCast_of_hom_pencilBase (f : T ⟶ pencilBase N A) : IsUnit (N : Γ(T, ⊤)) := by
  simpa using (ParameterRing.isUnit_natCast N A).map f.specHomRingHom

/-- The parameter of a morphism to the parameter scheme avoids the `N`-th roots of unity. -/
theorem isUnit_one_sub_pencilBaseParameter_pow (f : T ⟶ pencilBase N A) :
    IsUnit (1 - pencilBaseParameter f ^ N) := by
  simpa only [map_sub, map_one, map_pow, pencilBaseParameter_def] using
    (ParameterRing.isUnit_one_sub_parameter_pow N A).map f.specHomRingHom

/-- **Morphisms to the parameter scheme** of the Dwork pencil that agree over the base ring `A` and
have the same parameter are equal. -/
theorem pencilBase_hom_ext {f g : T ⟶ pencilBase N A}
    (hA : f ≫ Spec.map (CommRingCat.ofHom (algebraMap A (ParameterRing N A))) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap A (ParameterRing N A))))
    (h : pencilBaseParameter f = pencilBaseParameter g) : f = g := by
  refine Scheme.Hom.ext_of_specHomRingHom_eq <| IsLocalization.ringHom_ext
    (Submonoid.powers ((N : Polynomial A) * (1 - Polynomial.X ^ N)))
    (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)
  · simpa [IsScalarTower.algebraMap_apply A (Polynomial A) (ParameterRing N A)] using
      DFunLike.congr_fun (congrArg Scheme.Hom.specHomRingHom hA) a
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← ParameterRing.parameter_def,
      ← pencilBaseParameter_def, ← pencilBaseParameter_def, h]

/-- The morphism `T ⟶ T₀` to the parameter scheme of the Dwork pencil with parameter `t`, for a
global function `t` on a scheme `T` over `A` such that `N` and `1 - tᴺ` are invertible. -/
noncomputable def pencilBaseLift [Algebra A Γ(T, ⊤)] (t : Γ(T, ⊤)) (hN : IsUnit (N : Γ(T, ⊤)))
    (ht : IsUnit (1 - t ^ N)) : T ⟶ pencilBase N A :=
  T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (ParameterRing.lift (A := A) t hN ht).toRingHom)

/-- The homomorphism of coordinate rings of the morphism to the parameter scheme with parameter `t`
is the lift of `t` to the parameter ring. -/
@[simp]
theorem pencilBaseLift_specHomRingHom [Algebra A Γ(T, ⊤)] (t : Γ(T, ⊤))
    (hN : IsUnit (N : Γ(T, ⊤))) (ht : IsUnit (1 - t ^ N)) :
    (pencilBaseLift (A := A) t hN ht).specHomRingHom =
      (ParameterRing.lift (A := A) t hN ht).toRingHom := by
  rw [pencilBaseLift, Scheme.Hom.comp_SpecMap_specHomRingHom, Scheme.toSpecΓ_specHomRingHom,
    RingHom.id_comp]

@[simp]
theorem pencilBaseParameter_pencilBaseLift [Algebra A Γ(T, ⊤)] (t : Γ(T, ⊤))
    (hN : IsUnit (N : Γ(T, ⊤))) (ht : IsUnit (1 - t ^ N)) :
    pencilBaseParameter (pencilBaseLift (A := A) t hN ht) = t := by
  rw [pencilBaseParameter_def, pencilBaseLift_specHomRingHom]
  exact ParameterRing.lift_parameter t hN ht

/-- The morphism to the parameter scheme with a given parameter lies over `Spec A`. -/
@[reassoc (attr := simp)]
theorem pencilBaseLift_over [Algebra A Γ(T, ⊤)] (t : Γ(T, ⊤)) (hN : IsUnit (N : Γ(T, ⊤)))
    (ht : IsUnit (1 - t ^ N)) :
    pencilBaseLift (A := A) t hN ht ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (ParameterRing N A))) =
      T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap A Γ(T, ⊤))) := by
  rw [pencilBaseLift, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun φ ↦ T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))
    (ParameterRing.lift (A := A) t hN ht).comp_algebraMap

/-- The projection to the Dwork pencil from the family of Dwork hypersurfaces over a scheme `T`, for
a morphism `f : T ⟶ T₀` to the parameter scheme with parameter `t`. -/
noncomputable def relativeHypersurfaceToPencil (f : T ⟶ pencilBase N A) {t : Γ(T, ⊤)}
    (h : pencilBaseParameter f = t) : relativeHypersurface N t ⟶ pencil N A :=
  (projectiveHypersurface.ideal _).relativeProjToProjOfHom _ _
    (toIdeal_ideal_pencilPolynomial_map N _ ((pencilBaseParameter_def f).symm.trans h))

theorem relativeHypersurfaceToPencil_def (f : T ⟶ pencilBase N A) {t : Γ(T, ⊤)}
    (h : pencilBaseParameter f = t) :
    relativeHypersurfaceToPencil f h =
      (projectiveHypersurface.ideal _).relativeProjToProjOfHom f.specHomRingHom _
        (toIdeal_ideal_pencilPolynomial_map N _ ((pencilBaseParameter_def f).symm.trans h)) :=
  (rfl)

/-- **The formation of the Dwork pencil commutes with every base change**: the pullback of the
pencil along a morphism `f : T ⟶ T₀` with parameter `t`, from an arbitrary scheme `T`, is the family
`X₁ᴺ + ⋯ + X_Nᴺ = N t X₁⋯X_N` over `T`. -/
theorem isPullback_relativeHypersurfaceToPencil (f : T ⟶ pencilBase N A) {t : Γ(T, ⊤)}
    (h : pencilBaseParameter f = t) :
    IsPullback (relativeHypersurfaceToPencil f h) (relativeHypersurface N t ↘ T)
      (pencil N A ↘ pencilBase N A) f :=
  (projectiveHypersurface.ideal _).isPullback_relativeProjToProjOfHom _ _ _ <| by
    rw [Scheme.toSpecΓ_SpecMap_eq_iff, Scheme.Hom.specHomRingHom_def, CommRingCat.ofHom_hom]

/-- The projections to the Dwork pencil from the families over `T` and over `T'`, for a morphism
`g : T' ⟶ T`, are compatible. -/
@[reassoc (attr := simp)]
theorem relativeHypersurfaceMap_relativeHypersurfaceToPencil (g : T' ⟶ T) (f : T ⟶ pencilBase N A)
    {t : Γ(T, ⊤)} {t' : Γ(T', ⊤)} (hg : g.appTop t = t') (h : pencilBaseParameter f = t) :
    relativeHypersurfaceMap g hg ≫ relativeHypersurfaceToPencil f h =
      relativeHypersurfaceToPencil (g ≫ f) (by rw [pencilBaseParameter_comp, h, hg]) := by
  simp only [relativeHypersurfaceToPencil_def, Scheme.Hom.comp_specHomRingHom]
  exact HomogeneousIdeal.relativeProjMap_relativeProjToProjOfHom _ _ _ _ _ _ _

/-! ### Fibres of the families over ring-valued points -/

section Points

variable {R : Type u} [CommRing R] {g : Spec (.of R) ⟶ T} (φ : Γ(T, ⊤) →+* R)
  (hg : g ≫ T.toSpecΓ = Spec.map (CommRingCat.ofHom φ)) {t : Γ(T, ⊤)} {s : R} (h : φ t = s)

/-- For a point `g : Spec R ⟶ T` with values in a ring `R`, lying over `φ : Γ(T, ⊤) →+* R`, the
projection to the family of Dwork hypersurfaces over `T` with parameter `t` from the Dwork
hypersurface over `R` at the value `s` of `t` at `g`. -/
noncomputable def hypersurfaceToRelativeHypersurface :
    hypersurface N s ⟶ relativeHypersurface N t :=
  (projectiveHypersurface.ideal _).projToRelativeProj φ _
    (toIdeal_ideal_pencilPolynomial_map N φ h) hg

theorem hypersurfaceToRelativeHypersurface_def :
    hypersurfaceToRelativeHypersurface (N := N) φ hg h =
      (projectiveHypersurface.ideal _).projToRelativeProj φ _
        (toIdeal_ideal_pencilPolynomial_map N φ h) hg :=
  (rfl)

/-- **The fibre of a family of Dwork hypersurfaces at a ring-valued point** `g : Spec R ⟶ T` is the
Dwork hypersurface over `R` at the value of the parameter at `g`. -/
theorem isPullback_hypersurfaceToRelativeHypersurface :
    IsPullback (hypersurfaceToRelativeHypersurface (N := N) φ hg h)
      (hypersurface N s ↘ Spec (.of R)) (relativeHypersurface N t ↘ T) g :=
  (projectiveHypersurface.ideal _).isPullback_projToRelativeProj _ _ _ _

/-- The projection from the fibre over a point of `T`, followed by the projection to the Dwork
pencil along `f : T ⟶ T₀`, is the projection between Dwork hypersurfaces covering the composite
homomorphism of coefficient rings. -/
@[reassoc (attr := simp)]
theorem hypersurfaceToRelativeHypersurface_relativeHypersurfaceToPencil
    (f : T ⟶ pencilBase N A) (ht : pencilBaseParameter f = t) :
    hypersurfaceToRelativeHypersurface φ hg h ≫ relativeHypersurfaceToPencil f ht =
      hypersurfaceMap N (φ.comp f.specHomRingHom)
        (by rw [RingHom.comp_apply, ← pencilBaseParameter_def, ht, h]) := by
  rw [hypersurfaceToRelativeHypersurface_def, relativeHypersurfaceToPencil_def,
    HomogeneousIdeal.projToRelativeProj_relativeProjToProjOfHom, hypersurfaceMap_def]

/-- For an `A`-algebra `R` and a point `Spec R ⟶ T` over `A`, the fibre of the pulled back family is
the fibre of the Dwork pencil compatibly with the projections: the projection from the fibre over
the point, followed by the projection to the pencil, is the projection
`TauCeti.Dwork.hypersurfaceToPencil` at the value `s` of the parameter. -/
theorem hypersurfaceToRelativeHypersurface_comp_eq_hypersurfaceToPencil [Algebra A R]
    (f : T ⟶ pencilBase N A) (ht : pencilBaseParameter f = t)
    (hA : (φ.comp f.specHomRingHom).comp (algebraMap A (ParameterRing N A)) = algebraMap A R) :
    hypersurfaceToRelativeHypersurface φ hg h ≫ relativeHypersurfaceToPencil f ht =
      hypersurfaceToPencil s (by simpa using (isUnit_natCast_of_hom_pencilBase f).map φ)
        (by simpa [ht, h] using (isUnit_one_sub_pencilBaseParameter_pow f).map φ) := by
  let χ : ParameterRing N A →ₐ[A] R :=
    { φ.comp f.specHomRingHom with commutes' := DFunLike.congr_fun hA }
  have hχ : χ.toRingHom = φ.comp f.specHomRingHom := rfl
  have hs : χ (ParameterRing.parameter N A) = s := by
    rw [← AlgHom.coe_toRingHom, ← AlgHom.toRingHom_eq_coe, hχ, RingHom.comp_apply,
      ← pencilBaseParameter_def, ht, h]
  rw [hypersurfaceToRelativeHypersurface_relativeHypersurfaceToPencil, hypersurfaceToPencil_def]
  congr 1
  rw [← hχ]
  exact congrArg AlgHom.toRingHom (ParameterRing.algHom_ext (by simpa using hs))

/-- The projection from the fibre over a point `g` of `T`, followed by the projection covering
`f : T ⟶ T'`, is the projection from the fibre over the point `g ≫ f` of `T'`. -/
@[reassoc (attr := simp)]
theorem hypersurfaceToRelativeHypersurface_relativeHypersurfaceMap (f : T ⟶ T')
    {t' : Γ(T', ⊤)} (ht : f.appTop t' = t) :
    hypersurfaceToRelativeHypersurface (N := N) φ hg h ≫ relativeHypersurfaceMap f ht =
      hypersurfaceToRelativeHypersurface (φ.comp f.appTop.hom) (g := g ≫ f)
        (by rw [Category.assoc, Scheme.toSpecΓ_naturality, reassoc_of% hg, ← Spec.map_comp,
          CommRingCat.ofHom_comp, CommRingCat.ofHom_hom])
        (by rw [RingHom.comp_apply, ht, h]) := by
  rw [hypersurfaceToRelativeHypersurface_def, relativeHypersurfaceMap_def,
    HomogeneousIdeal.projToRelativeProj_relativeProjMap, hypersurfaceToRelativeHypersurface_def]

end Points

end BaseChange

end TauCeti.Dwork
