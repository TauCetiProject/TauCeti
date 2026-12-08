/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.FrobeniusResidue

/-!
# Triviality of `φ ^ n ∘ g` on the Witt residue specialization for `𝓞_ℂ_[p]`

For `g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p` whose inverse `g⁻¹` is a Frobenius for `p ^ n` on the
valuation ring of `PadicAlgCl p`, the composite `φ ^ n ∘ g` acts trivially on the image of
`A_inf = W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`.

## Main results

* `TauCeti.PadicComplexInt.map_residue_iterate_frobenius_galoisEquiv`: `φ ^ n ∘ g` acts trivially
  on the Witt residue specialization of `W(PreTilt 𝓞_ℂ_[p] p)` when `g⁻¹` is a Frobenius for
  `p ^ n`.

## Provenance

Adapted from `New.Period.toWittResidue_smul_of_isFrob` in
`src/Lib/PadicHodge/PeriodRings/Ainf.lean` in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC).

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994), §2.
-/

public section

namespace TauCeti.PadicComplexInt

/-- If `g⁻¹` is a Frobenius for `p ^ n` on the valuation ring of `PadicAlgCl p`, then `φ ^ n ∘ g`
acts trivially on the image of `A_inf = W(PreTilt 𝓞_ℂ_[p] p)` in `W(ResidueField 𝓞_ℂ_[p])`. -/
theorem map_residue_iterate_frobenius_galoisEquiv {p : ℕ} [Fact p.Prime]
    {K : Type*} [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
    {g : PadicAlgCl p ≃ₐ[K] PadicAlgCl p} {n : ℕ}
    (hg : (NormedField.valuation (K := PadicAlgCl p)).valuationSubring.IsFrob
      (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (p ^ n) g⁻¹)
    (w : WittVector p (PreTilt 𝓞_ℂ_[p] p)) :
    WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) ((WittVector.frobenius (p := p))^[n]
        (WittVector.map
          (PreTilt.map p (galoisEquiv g : 𝓞_ℂ_[p] →+* 𝓞_ℂ_[p])) w)) =
      WittVector.map (PreTilt.residue 𝓞_ℂ_[p] p) w :=
  WittVector.map_residue_iterate_frobenius_map (fun a ↦ by
    simpa only [RingEquiv.symm_apply_apply, RingEquiv.coe_toRingHom] using
      galoisEquiv_symm_sub_pow_mem_maximalIdeal hg (galoisEquiv g a)) w

end TauCeti.PadicComplexInt
