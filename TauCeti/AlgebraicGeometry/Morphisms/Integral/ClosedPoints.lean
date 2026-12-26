/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Zero

/-!
# Points of schemes under integral morphisms

If every point of a scheme `Y` is closed, the same holds for any scheme integral over `Y`
(`AlgebraicGeometry.Scheme.Hom.t1Space_of_isIntegralHom`). On each affine open of `Y`,
this follows because a prime lying over a maximal ideal in an integral extension is maximal.

A connected scheme which is integral over a field, or over any ring of Krull dimension zero, has
only one point
(`Scheme.Hom.subsingleton_of_krullDimLE_zero_of_preconnectedSpace_of_isIntegralHom`).
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The source of an integral morphism to a T₁ scheme is T₁. -/
theorem t1Space_of_isIntegralHom {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    [T1Space Y] : T1Space X := by
  -- Test closedness on the inverse images of affine opens of Y.
  have hcover := f.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)
  refine ⟨fun x ↦ (TopologicalSpace.IsOpenCover.isClosed_iff_coe_preimage hcover).mpr ?_⟩
  rintro ⟨U, hU⟩
  -- Identify the two affine opens with the spectra of their rings of sections.
  have : T1Space (PrimeSpectrum Γ(Y, U)) :=
    Homeomorph.t1Space (X := ↥U) hU.isoSpec.hom.homeomorph
  suffices T1Space (PrimeSpectrum Γ(X, f ⁻¹ᵁ U)) by
    have := Homeomorph.t1Space (X := PrimeSpectrum Γ(X, f ⁻¹ᵁ U))
      (Y := ↥(f ⁻¹ᵁ U)) (hU.preimage f).isoSpec.inv.homeomorph
    exact (Set.subsingleton_singleton.preimage Subtype.val_injective).isClosed
  refine ⟨fun p ↦ (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr ?_⟩
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (f.app U).hom
    (f.isIntegral_app U hU) p.asIdeal ?_
  rw [← PrimeSpectrum.comap_asIdeal, ← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  exact isClosed_singleton

/-- A connected scheme which is integral over a field, or over any ring of Krull dimension zero, has
only one point. It need not be of finite type over the base. -/
theorem subsingleton_of_krullDimLE_zero_of_preconnectedSpace_of_isIntegralHom {X : Scheme.{u}}
    {R : CommRingCat.{u}} [Ring.KrullDimLE 0 R] [PreconnectedSpace X] (f : X ⟶ Spec R)
    [IsIntegralHom f] : Subsingleton X := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let e := X.isoSpec.hom.homeomorph
  let _ : Algebra R Γ(X, ⊤) := ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom.toAlgebra
  have : Algebra.IsIntegral R Γ(X, ⊤) :=
    algebraMap_isIntegral_iff.mp <| (RingHom.isIntegral_respectsIso.cancel_left_isIso _ _).mpr
      (isIntegral_appTop_of_universallyClosed f)
  have : Ring.KrullDimLE 0 Γ(X, ⊤) := Ring.krullDimLE_iff.mpr <|
    (TauCeti.ringKrullDim_le_of_isIntegral (R := R)).trans (Ring.krullDimLE_iff.mp inferInstance)
  have : PreconnectedSpace (PrimeSpectrum Γ(X, ⊤)) :=
    e.surjective.denseRange.preconnectedSpace e.continuous
  have := PrimeSpectrum.subsingleton_of_krullDimLE_zero_of_preconnectedSpace (R := Γ(X, ⊤))
  -- The points of `Spec Γ(X, ⊤)` are by definition those of the prime spectrum.
  exact Function.Injective.subsingleton (β := PrimeSpectrum Γ(X, ⊤)) e.injective

end AlgebraicGeometry.Scheme.Hom
