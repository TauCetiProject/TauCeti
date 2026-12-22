/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic

/-!
# Base change of the blowup of affine space along its zero section

* `isIso_blowupBaseChangeHom_affineSpace_zeroSection`: blowing up the zero section of
  `𝔸^d_R` commutes with arbitrary base change along `Spec T ⟶ Spec R`.
* `isIso_blowupBaseChangeHom_affineSpace_zeroSection_dualNumber`: the zero-section blowup of
  affine two-space commutes with base change along `Spec k ⟶ Spec (DualNumber k)`.
-/

public section

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Hom

/-- The zero-section blowup of `𝔸^d_R` commutes with base change along `Spec T ⟶ Spec R`. -/
theorem isIso_blowupBaseChangeHom_affineSpace_zeroSection {R T : Type u} [CommRing R] [CommRing T]
    (d : ℕ) (ψ : R →+* T) :
    IsIso
      (((MvPolynomial.aeval (R := R) (0 : Fin d → R)).specSplitEpi).section_.ker.blowupBaseChangeHom
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R))))
          (Spec.map (CommRingCat.ofHom ψ)))) := by
  let hA := (MvPolynomial.aeval (R := R) (0 : Fin d → R)).specSplitEpi
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin d) R)))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact (RingHom.smooth_algebraMap).mpr inferInstance
  have : IsClosedImmersion hA.section_ := by
    rw [AlgHom.specSplitEpi_section]
    exact IsClosedImmersion.spec_of_surjective _ fun r ↦ ⟨MvPolynomial.C r, by simp⟩
  exact isIso_blowupBaseChangeHom_ker_of_comp_eq_id hA.section_ hA.id _

/-- For `d = 2`, the result applies to `k[ε] → k`, non-flat when `k` is nontrivial. -/
theorem isIso_blowupBaseChangeHom_affineSpace_zeroSection_dualNumber (k : Type u) [CommRing k] :
    IsIso (((MvPolynomial.aeval (R := DualNumber k)
        (0 : Fin 2 → DualNumber k)).specSplitEpi).section_.ker.blowupBaseChangeHom
      (pullback.fst
        (Spec.map (CommRingCat.ofHom (R := CommRingCat.of (DualNumber k))
          (S := MvPolynomial (Fin 2) (DualNumber k)) (algebraMap _ _)))
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k))))) := by
  exact isIso_blowupBaseChangeHom_affineSpace_zeroSection (R := DualNumber k) (T := k) 2
    (TrivSqZeroExt.fstHom k k k)

end TauCeti.AlgebraicGeometry
