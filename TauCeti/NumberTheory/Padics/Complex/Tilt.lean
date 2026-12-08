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

import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.RingTheory.Valuation.Integers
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
`ℂ_p` is `𝓞_ℂ_[p]` only up to the identity ring isomorphism of the two closed unit balls; the
proof transports it along this isomorphism.

## Main results

* `PadicComplex.cyclotomicCharacter_integer`: the cyclotomic character of the action of `g ∈ G_p`
  on `𝓞_ℂ_[p]` is the cyclotomic character `χ(g)`.
* `PadicComplex.mu_sq_dvd_smul_mu_sub`: `μ²` divides `g(μ) - χ(g) μ` in `A_inf`.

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

/-- The cyclotomic character of the action of `g ∈ Gal(PadicAlgCl p / ℚ_p)` on `𝓞_ℂ_[p]` is the
cyclotomic character `χ(g)` of `PadicAlgCl p`. -/
theorem cyclotomicCharacter_integer (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    cyclotomicCharacter 𝓞_ℂ_[p] p
        (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 𝓞_ℂ_[p] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv := by
  -- both characters agree with that of the action on `ℂ_p`, by naturality along the injective
  -- equivariant maps `𝓞_ℂ_[p] → ℂ_p` and `PadicAlgCl p → ℂ_p`
  refine (TauCeti.cyclotomicCharacter_eq_of_injective p (f := (𝓞_ℂ_[p]).subtype)
    Subtype.val_injective (h := MulSemiringAction.toRingEquiv _ ℂ_[p] g) (fun _ _ _ ↦ rfl)
    fun h i ↦ ?_).symm.trans (TauCeti.cyclotomicCharacter_eq_of_injective p
      (f := UniformSpace.Completion.coeRingHom) (UniformSpace.Completion.coe_injective _)
      (fun _ t _ ↦ UniformSpace.Completion.algEquiv_smul_coe g t)
      fun _ i ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot _ _)
  -- a primitive root of unity of `ℂ_p` has norm one, so it lies in `𝓞_ℂ_[p]`
  obtain ⟨ζ, hζ⟩ := h i
  exact ⟨⟨ζ, PadicComplexInt.mem_iff_norm_le_one.mpr
      (hζ.isOfFinOrder (pow_ne_zero i (Fact.out : p.Prime).ne_zero)).norm_eq_one.le⟩,
    hζ.of_map_of_injective (f := (𝓞_ℂ_[p]).subtype) Subtype.val_injective⟩

section NormValuation

-- Below, `𝒪[ℂ_[p]]` is the valuation ring of the norm valuation `NormedField.valuation`, the
-- ring to which `PreTilt.mu_sq_dvd_smul_mu_sub` applies; without this it would be `𝓞_ℂ_[p]`,
-- the valuation ring of Mathlib's valuation `PadicComplex.valued`.
open scoped NormedField Valued in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- The identity ring isomorphism from `𝓞_ℂ_[p]` to the valuation ring of the norm valuation. -/
private noncomputable def integerEquiv : 𝓞_ℂ_[p] ≃+* 𝒪[ℂ_[p]] :=
  (PadicComplexInt.integers_normedFieldValuation p).equivInteger

private theorem coe_integerEquiv (a : 𝓞_ℂ_[p]) : ((integerEquiv p a : 𝒪[ℂ_[p]]) : ℂ_[p]) = a :=
  (PadicComplexInt.integers_normedFieldValuation p).coe_equivInteger_apply a

private theorem integerEquiv_smul (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : 𝓞_ℂ_[p]) :
    integerEquiv p (g • a) = g • integerEquiv p a :=
  Subtype.ext (by rw [Valued.integer.coe_smul, coe_integerEquiv, coe_integerEquiv,
    TauCeti.PadicComplexInt.coe_smul])

private theorem integerEquiv_symm_smul (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (a : 𝒪[ℂ_[p]]) : (integerEquiv p).symm (g • a) = g • (integerEquiv p).symm a := by
  rw [RingEquiv.symm_apply_eq, integerEquiv_smul, RingEquiv.apply_symm_apply]

/-- **`μ²` divides `g(μ) - χ(g) μ` in `A_inf`** for every `g ∈ Gal(PadicAlgCl p / ℚ_p)`, where `χ`
is the cyclotomic character and `μ = [ε] - 1` for a compatible system `ε` of `p`-power roots of
unity in the tilt of `𝓞_ℂ_[p]`. -/
theorem mu_sq_dvd_smul_mu_sub (ε : PreTilt 𝓞_ℂ_[p] p)
    (hε : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm ε)) p)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) :
    mu p ε ^ 2 ∣ g • mu p ε - TauCeti.WittVector.padicIntHom p (PreTilt 𝓞_ℂ_[p] p)
      (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv) * mu p ε := by
  set e := integerEquiv p
  have : Fact ¬IsUnit (p : 𝒪[ℂ_[p]]) := ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
    (by simpa only [map_natCast] using h.map e.symm.toRingHom)⟩
  -- move `ε` to the tilt of `𝒪[ℂ_[p]]`, apply the general statement there, and move back
  set ε' := PreTilt.map p e.toRingHom ε
  have hε' : IsPrimitiveRoot
      (PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝒪[ℂ_[p]] p) p).symm ε')) p := by
    rw [← RingHom.map_frobeniusEquiv_symm, PreTilt.untilt_natural]
    exact hε.map_of_injective e.injective
  have hχ : cyclotomicCharacter 𝒪[ℂ_[p]] p
      (MulSemiringAction.toRingEquiv (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) 𝒪[ℂ_[p]] g) =
      cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv :=
    (TauCeti.cyclotomicCharacter_eq_of_injective p (f := e.toRingHom) e.injective
      (fun _ t _ ↦ (integerEquiv_smul p g t).symm)
      fun H i ↦ let ⟨ζ, hζ⟩ := H i; ⟨e.symm ζ, hζ.map_of_injective e.symm.injective⟩).trans
      (cyclotomicCharacter_integer p g)
  have hmap (h : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (x : PreTilt 𝒪[ℂ_[p]] p) :
      PreTilt.map p e.symm.toRingHom (h • x) = h • PreTilt.map p e.symm.toRingHom x :=
    PreTilt.map_smul_of_map_smul (integerEquiv_symm_smul p) h x
  have hε'' : PreTilt.map p e.symm.toRingHom ε' = ε := by
    rw [← RingHom.comp_apply, ← PreTilt.map_comp, RingEquiv.symm_toRingHom_comp_toRingHom,
      PreTilt.map_id, RingHom.id_apply]
  have key := map_dvd (WittVector.map (PreTilt.map p e.symm.toRingHom))
    (PreTilt.mu_sq_dvd_smul_mu_sub (C := ℂ_[p]) ε' hε' g)
  rw [hχ] at key
  simpa only [map_pow, map_sub, map_mul, mu_eq, map_one, WittVector.map_teichmuller,
    WittVector.map_smul_of_map_smul hmap, TauCeti.WittVector.map_padicIntHom, hε''] using key

end NormValuation

end PadicComplex
