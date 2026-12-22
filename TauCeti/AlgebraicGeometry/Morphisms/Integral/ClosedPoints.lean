/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Closed points under integral morphisms

If every point of a scheme `Y` is closed, the same holds for any scheme integral over `Y`
(`AlgebraicGeometry.Scheme.Hom.t1Space_of_isIntegralHom`). On each affine open of `Y`,
this follows because a prime lying over a maximal ideal in an integral extension is maximal.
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

end AlgebraicGeometry.Scheme.Hom
