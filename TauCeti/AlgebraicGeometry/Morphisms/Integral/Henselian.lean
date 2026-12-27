/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.Henselian
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# Connected schemes integral over a henselian local ring

A connected scheme `X` integral over a henselian local ring `R` is the spectrum of a local ring.
Consequently a point of `X` over the closed point of `Spec R` is unique, and every point of `X`
specializes to it (`AlgebraicGeometry.Scheme.Hom.specializes_of_apply_eq_closedPoint`).

If moreover `X ⟶ Spec R` has a section, then `X` stays connected after every base change along a
morphism `T ⟶ Spec R` whose source has a point `t₀` over the closed point to which all points of `T`
specialize. This is the form of geometric connectedness that survives when the residue field of
`R` is arbitrary (`AlgebraicGeometry.connectedSpace_of_isPullback_of_henselianLocalRing`). It is a
case of `AlgebraicGeometry.connectedSpace_of_isPullback_of_section`, which concerns universally
closed morphisms over an arbitrary base.

## References

* [Stacks Project, Lemma 10.153.4](https://stacks.math.columbia.edu/tag/04GH).
-/

public section

open CategoryTheory Limits IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The affine case of `Scheme.Hom.specializes_of_apply_eq_closedPoint`. -/
private theorem specializes_of_specMap_apply_eq_closedPoint {R A : CommRingCat.{u}}
    [HenselianLocalRing R] [ConnectedSpace (Spec A)] (φ : R ⟶ A) [IsIntegralHom (Spec.map φ)]
    {x₀ : Spec A} (hx₀ : Spec.map φ x₀ = closedPoint R) (x : Spec A) : x ⤳ x₀ := by
  let := φ.hom.toAlgebra
  have : Algebra.IsIntegral R A := ⟨IsIntegralHom.SpecMap_iff.mp ‹_›⟩
  have hA : ConnectedSpace (PrimeSpectrum A) := ‹ConnectedSpace (Spec A)›
  have : Nontrivial A := TauCeti.nontrivial_of_connectedSpace_primeSpectrum
  have : IsLocalRing A := TauCeti.isLocalRing_of_isIntegral_of_forall_isIdempotentElem R A
    (TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mp hA)
  have hmax : x₀.asIdeal.IsMaximal := by
    have : x₀.asIdeal.IsPrime := x₀.isPrime
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R A)
      Algebra.IsIntegral.isIntegral x₀.asIdeal ?_
    have h : x₀.asIdeal.comap (algebraMap R A) = maximalIdeal R :=
      congrArg PrimeSpectrum.asIdeal hx₀
    exact h ▸ maximalIdeal.isMaximal R
  rw [show x₀ = closedPoint A from PrimeSpectrum.ext (eq_maximalIdeal hmax)]
  exact specializes_closedPoint x

/-- Let `X` be a connected scheme, integral over a henselian local ring `R`, and let `x₀` be a point
of `X` over the closed point of `Spec R`. Then every point of `X` specializes to `x₀`. -/
theorem Scheme.Hom.specializes_of_apply_eq_closedPoint {R : CommRingCat.{u}} [HenselianLocalRing R]
    {X : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ Spec R) [IsIntegralHom f] {x₀ : X}
    (hx₀ : f x₀ = closedPoint R) (x : X) : x ⤳ x₀ := by
  have : IsAffine X := isAffine_of_isAffineHom f
  have : ConnectedSpace (Spec Γ(X, ⊤)) := X.isoSpec.hom.homeomorph.surjective.connectedSpace
    X.isoSpec.hom.continuous
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.isoSpec.inv ≫ f)
  have : IsIntegralHom (Spec.map φ) := hφ ▸ inferInstance
  refine X.isoSpec.hom.homeomorph.isInducing.specializes_iff.mp
    (specializes_of_specMap_apply_eq_closedPoint φ ?_ _)
  rw [hφ, ← hx₀]
  simp

/-- Let `X` be a connected scheme, integral over a henselian local ring `R`, with a section `e`. If
`g : T ⟶ Spec R` sends `t₀` to the closed point and every point of `T` specializes to `t₀`, then the
base change of `X` to `T` is connected. -/
theorem connectedSpace_of_isPullback_of_henselianLocalRing {R : CommRingCat.{u}}
    [HenselianLocalRing R] {X T P : Scheme.{u}} [ConnectedSpace X] {f : X ⟶ Spec R}
    [IsIntegralHom f] {e : Spec R ⟶ X} (he : e ≫ f = 𝟙 _) {g : T ⟶ Spec R} {t₀ : T}
    (ht₀ : g t₀ = closedPoint R) (ht : ∀ t, t ⤳ t₀) {p : P ⟶ X} {q : P ⟶ T}
    (h : IsPullback p q f g) : ConnectedSpace P := by
  have hes : f (e (closedPoint R)) = closedPoint R :=
    congrArg (fun k : Spec R ⟶ Spec R ↦ k (closedPoint R)) he
  exact connectedSpace_of_isPullback_of_section he (fun x hx ↦
    ((f.specializes_of_apply_eq_closedPoint hes x).antisymm
      (f.specializes_of_apply_eq_closedPoint hx _)).eq) ht₀ ht h

end AlgebraicGeometry
