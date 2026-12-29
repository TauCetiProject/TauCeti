/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.GaloisAction
public import TauCeti.RingTheory.Perfectoid.Padic

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.UniformAction
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.Valuation.Integral.Basic
import TauCeti.Topology.Algebra.Valued.Integer

/-!
# The Galois action on the tilt of `ℂ_p` and on `A_inf`

Let `G_p` be the absolute Galois group of `ℚ_p`, realised as
`PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p`, act on `ℂ_p` by the continuous extensions of its elements.
These are isometries, so `G_p` acts on the ring of integers `O_C = 𝓞_ℂ_[p]`
(`TauCeti.PadicComplexInt.instMulSemiringAction`), and then by instances on the tilt
`O♭ = PreTilt 𝓞_ℂ_[p] p` (`PreTilt.instMulSemiringAction`), on its fraction field
`C♭ = Frac(O♭)`, on `A_inf = W(O♭)` and on `W(C♭)`, commuting with the Witt-vector Frobenius;
Fontaine's map `θ : A_inf → O_C` is `G_p`-equivariant (`WittVector.fontaineTheta_smul`).

The cyclotomic character of the action on `O_C` is the cyclotomic character
`χ : G_p → ℤ_pˣ` of `PadicAlgCl p`, both being read off from the action on the roots of unity of
`p`-power order, which lie in `PadicAlgCl p` and in `O_C`. For a compatible system `ε ∈ O♭` of
`p`-power roots of unity (`PreTilt.exists_isPrimitiveRootSystem`) and `μ = [ε] - 1`, the
divisibility `μ² ∣ g(μ) - χ(g) μ` then follows from `PreTilt.mu_sq_dvd_smul_mu_sub`. That
statement is proved for the valuation ring of the norm valuation of a perfectoid field, which for
`ℂ_p` is `𝓞_ℂ_[p]` only up to the identity ring isomorphism `PadicComplexInt.integerEquiv` of the
two closed unit balls; the proof transports it along this equivariant isomorphism
(`PadicComplexInt.integerEquiv_smul`).

## Main results

* `PadicComplex.mu_sq_dvd_smul_mu_sub`: `μ²` divides `g(μ) - χ(g) μ` in `A_inf`.
* `fontaineTheta_cyclotomicCharacter_mul_integralCoefficientMap_cyclotomicCharacter_inv_eq_one`
  (in the namespace `TauCeti.PadicComplexInt`): `χ(g)` and `χ(g⁻¹)` are inverse to each other in
  `𝓞_ℂ_[p]`.

## Provenance

`PadicComplex.mu_sq_dvd_smul_mu_sub` is the statement of `New.Lift.mu_sq_dvd_smul_mu_sub` in
`src/Lib/PadicHodge/PeriodRings/DeRhamPeriods.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The proof here was written independently of
grh-lean's.

## References

* J.-M. Fontaine, *Le corps des périodes `p`-adiques*, Astérisque 223 (1994).
-/

public section

open TauCeti.Perfectoid

namespace PadicComplex

variable (p : ℕ) [Fact p.Prime]

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, the
-- ring to which `PreTilt.mu_sq_dvd_smul_mu_sub` applies; without this it would be `𝓞_ℂ_[p]`,
-- the valuation ring of Mathlib's valuation `PadicComplex.valued`.
open scoped NormedField Valued in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- **`μ²` divides `g(μ) - χ(g) μ` in `A_inf`** for every `g ∈ Gal(PadicAlgCl p / ℚ_p)`, where `χ`
is the cyclotomic character and `μ = [ε] - 1` for a compatible system `ε` of `p`-power roots of
unity in the tilt of `𝓞_ℂ_[p]`. -/
theorem mu_sq_dvd_smul_mu_sub (ε : PreTilt 𝓞_ℂ_[p] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm ε)) p)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    mu p ε ^ 2 ∣ g • mu p ε - TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv) * mu p ε := by
  set e := PadicComplexInt.integerEquiv p
  have : Fact ¬IsUnit (p : 𝒪[ℂ_[p]]) := ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
    (by simpa only [map_natCast] using h.map e.symm.toRingHom)⟩
  -- move `ε` to the tilt of `𝒪[ℂ_[p]]`, apply the general statement there, and move back
  set E := PreTilt.mapEquiv p e
  have hε' : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[ℂ_[p]] p) p).symm (E ε))) p := by
    rw [PreTilt.mapEquiv_apply, ← RingHom.map_frobeniusEquiv_symm, PreTilt.untilt_natural]
    exact hε.map_of_injective e.injective
  have hχ : cyclotomicCharacter 𝒪[ℂ_[p]] p
      (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 𝒪[ℂ_[p]] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv := by
    have : IsIntegrallyClosedIn 𝒪[ℂ_[p]] ℂ_[p] :=
      Valuation.integer.isIntegrallyClosedIn (Valued.v (R := ℂ_[p]))
    rw [Subring.cyclotomicCharacter_eq]
    exact UniformSpace.Completion.cyclotomicCharacter_eq (A := PadicAlgCl p) g
  have hmap (h : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PreTilt 𝒪[ℂ_[p]] p) :
      (E.symm : PreTilt 𝒪[ℂ_[p]] p →+* PreTilt 𝓞_ℂ_[p] p) (h • x) = h • E.symm x := by
    rw [RingHom.coe_coe, PreTilt.mapEquiv_symm, PreTilt.mapEquiv_apply,
      PreTilt.mapEquiv_apply]
    exact PreTilt.map_smul_of_map_smul PadicComplexInt.integerEquiv_symm_smul h x
  have key := map_dvd (WittVector.map (E.symm : PreTilt 𝒪[ℂ_[p]] p →+* PreTilt 𝓞_ℂ_[p] p))
    (PreTilt.mu_sq_dvd_smul_mu_sub (C := ℂ_[p]) (E ε) hε' g)
  rw [hχ] at key
  simpa only [map_pow, map_sub, map_mul, mu_eq, map_one, WittVector.map_teichmuller,
    WittVector.map_smul_of_map_smul hmap, TauCeti.WittVector.map_padicIntHom,
    RingHom.coe_coe, RingEquiv.symm_apply_apply] using key

end NormValuation

end PadicComplex

namespace TauCeti.PadicComplexInt

/-- The images of `χ(g)` and `χ(g⁻¹)` in `𝓞_ℂ_[p]`, the first through `θ`, are inverse to each
other, for `χ` the cyclotomic character. -/
theorem fontaineTheta_cyclotomicCharacter_mul_integralCoefficientMap_cyclotomicCharacter_inv_eq_one
    {p : ℕ} [Fact p.Prime] (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    WittVector.fontaineTheta 𝓞_ℂ_[p] p (TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
        (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv)) *
      PadicComplex.integralCoefficientMap p
        (cyclotomicCharacter (PadicAlgCl p) p (g⁻¹).toRingEquiv) = 1 := by
  have h : g.toRingEquiv * (g⁻¹).toRingEquiv = 1 := RingEquiv.ext g.apply_symm_apply
  rw [_root_.PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap, ← map_mul,
    ← Units.val_mul, ← map_mul, h, map_one, Units.val_one, map_one]

end TauCeti.PadicComplexInt
