/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import TauCeti.Algebra.Category.CommAlgCat.Localization
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
import TauCeti.RingTheory.Localization.FinitePresentation

/-!
# Spreading out elliptic Weierstrass equations from a localization

Let `M` be a submonoid of a commutative ring `R`. An elliptic Weierstrass equation over the
localization of `R` at `M` is the base change of an elliptic equation over a principal localization
`R[1/∏ s]`, for a finite set `s` of elements of `M`
(`WeierstrassCurve.exists_map_localizationAwayRingCocone_eq`). The discriminant is already
invertible over `R[1/∏ s]`.

The ring `ℤ[A₁, A₂, A₃, A₄, A₆][Δ⁻¹]` of the universal elliptic Weierstrass equation is finitely
presented over `ℤ`, so the homomorphism classifying the equation factors through a principal
localization (`RingHom.exists_factorization_localizationAwayRingCocone`).
-/

public section

universe u

namespace WeierstrassCurve

/-- **Elliptic Weierstrass equations spread out from a localization.** An elliptic Weierstrass
equation over the localization `S` of `R` at `M` is the base change of an elliptic Weierstrass
equation over `R[1/∏ s]` for some finite set `s` of elements of `M`, a member of the filtered
presentation `Submonoid.localizationAwayRingCocone` of `S`. -/
theorem exists_map_localizationAwayRingCocone_eq {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (W : WeierstrassCurve S) [W.IsElliptic] (M : Submonoid R) [IsLocalization M S] :
    ∃ (s : Finset M) (W₀ : WeierstrassCurve (M.localizationAwayDiagram.obj s)),
      W₀.IsElliptic ∧ W₀.map ((M.localizationAwayRingCocone S).ι.app s).hom = W := by
  -- The ring of the universal elliptic Weierstrass equation, moved to the universe of `R`.
  let eA : ULift.{u} ℤ ≃+* ℤ := ULift.ringEquiv
  let eB : ULift.{u} Universal.EllipticRing ≃+* Universal.EllipticRing := ULift.ringEquiv
  let f := (eB.symm.toRingHom.comp (algebraMap ℤ Universal.EllipticRing)).comp eA.toRingHom
  have : Algebra.FinitePresentation (MvPolynomial Coeff ℤ) Universal.EllipticRing :=
    IsLocalization.Away.finitePresentation Universal.curve.Δ
  have hf : f.FinitePresentation :=
    ((RingHom.FinitePresentation.of_bijective eB.symm.bijective).comp
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.trans ℤ (MvPolynomial Coeff ℤ) _))).comp
      (RingHom.FinitePresentation.of_bijective eA.bijective)
  obtain ⟨s, g, -, hg⟩ := f.exists_factorization_localizationAwayRingCocone hf M
    ((Int.castRingHom R).comp eA.toRingHom) (W.specializeElliptic.comp eB.toRingHom)
    (by ext; simp [f])
  refine ⟨s, Universal.ellipticCurve.map (g.comp eB.symm.toRingHom), inferInstance, ?_⟩
  rw [map_map, ← RingHom.comp_assoc, hg, RingHom.comp_assoc,
    RingEquiv.toRingHom_comp_symm_toRingHom, RingHom.comp_id, map_specializeElliptic]

end WeierstrassCurve
