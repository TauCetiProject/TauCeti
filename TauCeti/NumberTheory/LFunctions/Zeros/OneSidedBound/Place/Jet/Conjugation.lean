/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.ThetaProduct.Conjugation
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Rename

/-!
# Conjugation of jets of cyclotomic Taylor products

When the coefficient automorphism of a pulled-back Taylor product is moved onto the
univariate factors, the induced relabeling of places is transferred to the differential
operator in the opposite direction. The result is a scalar jet identity, so it can be used
before taking absolute values at a conjugate embedding.

This is the formal transport in `New.Parameters.map_jet_eq_integral` of [grh-lean][short-proof],
applied to the Taylor products along the cyclotomic frame.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
-/

public section

namespace TauCeti.OneSidedBound.Parameters

/-- Conjugate a jet along a polynomial of a Taylor product pulled back along the cyclotomic
frame. Conjugate the coefficients of both the operator and the univariate factors, and relabel
only the place variables of the operator by the forward place permutation. -/
theorem map_jetPairing_prod_subst_zetaLinearSeries (P : Parameters) (s : ℕ) {ι κ : Type*}
    (σ : ℂ ≃ₐ[P.baseField] ℂ) (a : ℂ) (S : Finset κ) (k m : κ → ℕ) (i : κ → ι)
    (F : κ → PowerSeries ℂ) (Q : MvPolynomial ((ZMod (P.q₁ s))ˣ × ι) ℂ) :
    σ (MvPolynomial.jetPairing Q
      (∏ j ∈ S, ((F j).subst (P.zetaLinearSeries s a (k j) (i j))) ^ m j)) =
      MvPolynomial.jetPairing
        (MvPolynomial.rename ((P.hostPlaceLabelPerm s σ).prodCongr (Equiv.refl ι))
          (Q.map σ.toRingHom))
        (∏ j ∈ S, ((PowerSeries.map σ.toRingHom (F j)).subst
          (P.zetaLinearSeries s (σ a) (k j) (i j))) ^ m j) := by
  refine (MvPolynomial.map_jetPairing σ.toRingHom Q _).trans ?_
  rw [P.map_prod_subst_zetaLinearSeries, MvPolynomial.jetPairing_rename_right]
  simp only [Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.refl_symm]

end TauCeti.OneSidedBound.Parameters
