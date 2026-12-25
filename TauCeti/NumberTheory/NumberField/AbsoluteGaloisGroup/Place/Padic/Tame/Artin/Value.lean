/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap.Valuation
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Exponent
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Unit
public import TauCeti.NumberTheory.MulChar.ThetaChar.TameReduction
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.Data.Nat.GCD.Prime

/-!
# The tame exponent and the residue of an Artin preimage

Let `K` be a number field with a place `v` of residue cardinality `q`, given by
`e : Ω →+* ℚ_pᵃˡᵍ`. If `s` is the geometric Artin symbol of a unit `u` of `K_v` and `z ∈ Ω` is a
`(q - 1)`-st root of an element of `K` that is a uniformizer at `v`, then `s z / z ≡ u` at the
place of `Ω` above `v`. Combined with a tame exponent `a` of `s`,
this evaluates `T ^ a` at `thetaCharMulEquiv χ` as `χ` of the residue of `u`: the tame exponent of
the Artin symbol of `u` reads the residue of `u`.

## Main results

* `TauCeti.PadicAlgCl.valuation_div_sub_lt_one_of_geometricArtinMapAt_eq`: `s z / z ≡ u`.
* `TauCeti.PadicAlgCl.IsTameExponentAt.pow_apply_thetaCharMulEquiv`: the character value.

Adapted from `New.GaloisRep.IsTameExponent.pow_apply_charName` in
`src/Lib/GaloisRep/LocalGlobal/LabelCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsDedekindDomain IsLocalRing NumberField ValuativeRel
open scoped ValuativeRel WithZero

namespace TauCeti.PadicAlgCl

variable (K : Type) {Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  [Normal K Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (e : Ω →+* PadicAlgCl p)

local notation "ε" => RingHom.comp e (algebraMap K Ω)
local notation "w" => RingHom.padicPrime ε p
local notation "Kᵥ" => HeightOneSpectrum.adicCompletion K w
local notation "A" => ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e
local notation "D" => ValuationSubring.decompositionSubgroup K A
local notation "q" => Nat.card 𝓀[Kᵥ]

/-- Let `s` be the geometric Artin symbol of a unit `u` of `K_v`, and let `z ∈ Ω` be a
`(q - 1)`-st root of a global element `b` inducing a uniformizer of `K_v`. If `x ∈ K` is congruent
to `u`, then `s z / z` is congruent to `x` at the place `A`. -/
theorem valuation_div_sub_lt_one_of_geometricArtinMapAt_eq {u : Kᵥˣ}
    (hu : u ∈ unitFiltration Kᵥ 0) (s : D)
    (hs : geometricArtinMapAt K e u = (s : TopologicalAbelianization _))
    {π : Kᵥˣ} (hπ : IsUniformizer Kᵥ π) {b x : K} (hb : algebraMap K Kᵥ b = π) {z : Ω}
    (hz : z ^ (q - 1) = algebraMap K Ω b)
    (hx : Valued.v ((u : Kᵥ) - algebraMap K Kᵥ x) < 1) :
    (ValuationSubring.valuation A) (s.val z / z - algebraMap K Ω x) < 1 := by
  obtain ⟨ζ, hζ, hζu⟩ :=
    exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMapAt_eq K e hu s hs hπ hb
      hz
  have hu₁ := ((w).mem_unitFiltration_zero_adicCompletion_iff).1 hu
  have h₁ : Valued.v ((((ζ : Kᵥˣ) * u⁻¹ : Kᵥˣ) : Kᵥ) - 1) < 1 :=
    (((w).mem_unitFiltration_adicCompletion_iff).1 hζu).2.trans_lt (by simp)
  have h₂ : Valued.v (((ζ : Kᵥˣ) : Kᵥ) - (u : Kᵥ)) < 1 := by
    have heq : (((ζ : Kᵥˣ) * u⁻¹ : Kᵥˣ) : Kᵥ) - 1 =
        (((ζ : Kᵥˣ) : Kᵥ) - (u : Kᵥ)) * (u : Kᵥ)⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ (Units.ne_zero u)]
    rwa [heq, map_mul, map_inv₀, hu₁, inv_one, mul_one] at h₁
  have h₃ : Valued.v (((ζ : Kᵥˣ) : Kᵥ) - algebraMap K Kᵥ x) < 1 := by
    rw [show ((ζ : Kᵥˣ) : Kᵥ) - algebraMap K Kᵥ x =
      (((ζ : Kᵥˣ) : Kᵥ) - (u : Kᵥ)) + ((u : Kᵥ) - algebraMap K Kᵥ x) by ring]
    exact (Valued.v.map_add _ _).trans_lt (max_lt h₂ hx)
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_comap,
    PadicAlgCl.mem_nonunits_integerValuationSubring, map_sub, ← hζ]
  have h₄ := (lt_iff_lt_of_le_iff_le
    (RingHom.norm_adicCompletionExtension_le_iff ε p 1
      (((ζ : Kᵥˣ) : Kᵥ) - algebraMap K Kᵥ x))).2 (by simpa using h₃)
  rw [map_one, norm_one] at h₄
  simpa only [map_sub, ← RingHom.coe_adicCompletionAlgHom,
    RingHom.adicCompletionAlgHom_algebraMap, RingHom.comp_apply] using h₄

local notation "kᵥ" => IsLocalRing.ResidueField (Valuation.integer (ValuativeRel.valuation
  (HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p))))

/-- Let `s` have tame exponent `a` at level `q ^ f - 1` and be the geometric Artin symbol of
`u ∈ K_vˣ`; as `s` lies in inertia, `u` is a unit of `K_v`. If `u` is congruent to `x : 𝓞 K` and the
image of `x` in `F` is that of `u₀ ∈ k_v`, then `(T ^ a) (thetaCharMulEquiv χ) = χ u₀`. -/
theorem IsTameExponentAt.pow_apply_thetaCharMulEquiv
    {F : Type*} [Field F] [Algebra (𝓞 K) F] [Algebra kᵥ F]
    {T : MulChar F ℂ} (hT : ∀ y : kᵥˣ, T (algebraMap kᵥ F y) = 1 → y = 1)
    {f a : ℕ} {hm : (q ^ f - 1).Coprime p} (s : D)
    (h_exp : IsTameExponentAt K e hm T a s.val)
    {u : Kᵥˣ} (hs : geometricArtinMapAt K e u = (s : TopologicalAbelianization _))
    (χ : MulChar kᵥ ℂ) {x : 𝓞 K} {u₀ : kᵥ}
    (hres : algebraMap (𝓞 K) F x = algebraMap kᵥ F u₀)
    (hx : Valued.v ((u : Kᵥ) - algebraMap K Kᵥ (x : K)) < 1) :
    (T ^ a) (algebraMap kᵥ F (T.thetaCharMulEquiv hT χ)) = χ u₀ := by
  -- `s` lies in inertia, so its Artin preimage `u` has normalized valuation `0`: it is a unit.
  have hu : u ∈ unitFiltration Kᵥ 0 := by
    obtain ⟨i, hi, hsi⟩ := h_exp.mem_inertiaSubgroup
    have hsI : s ∈ ValuationSubring.inertiaSubgroup K A := by
      rwa [show s = i from Subtype.ext hsi.symm]
    rw [← ker_normalizedValuation, MonoidHom.mem_ker,
      normalizedValuation_eq_of_geometricArtinMapAt_eq K e (n := 0) (fun y ↦ ?_) hs]
    · simp
    rw [pow_zero, pow_one]
    exact (ValuationSubring.mem_inertiaSubgroup_iff A _).1 (inv_mem hsI) y
  have hm0 : 0 < q ^ f - 1 :=
    Nat.pos_of_ne_zero (Nat.Coprime.ne_zero_of_prime hm.symm (Fact.out : p.Prime))
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hm0
  let k := ∑ i ∈ Finset.range f, q ^ i
  have hq : 1 < q := Finite.one_lt_card
  have hm' : q ^ f - 1 = (q - 1) * k := by
    rw [mul_comm, geom_sum_mul_of_one_le hq.le]
  obtain ⟨b, hb⟩ := (w).valuation_exists_uniformizer K
  obtain ⟨π, hπb, hπ⟩ := (w).exists_isUniformizer_coe_eq_algebraMap hb
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω b) hm0
  obtain ⟨_, φ, t, hφ, ht, hTa⟩ := (isTameExponentAt_iff hb hz).1 h_exp
  apply T.pow_apply_thetaCharMulEquiv_of_valuation_pow_geom_sum_sub_lt_one hT χ hf hres φ hφ t hTa
  have hzk : (z ^ k) ^ (q - 1) = algebraMap K Ω b := by
    rwa [← pow_mul, mul_comm, ← hm']
  have hcongr := valuation_div_sub_lt_one_of_geometricArtinMapAt_eq K e hu s hs hπ
    hπb.symm hzk hx
  rwa [map_pow, ← div_pow, ← ht, ← IsScalarTower.algebraMap_apply] at hcongr

end TauCeti.PadicAlgCl
