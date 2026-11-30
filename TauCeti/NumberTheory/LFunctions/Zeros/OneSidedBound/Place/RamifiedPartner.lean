/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.RamifiedFrobenius
import TauCeti.NumberTheory.NumberField.AutomorphismAction

/-!
# The ramified Frobenius partner of a cyclotomic place

At the prime `d` of the quadratic base `ℚ(√−d)`, the `d ^ n`-th power of a coefficient
at a cyclotomic place is congruent to its value at the conjugate of the place with label
multiplied by `−d ^ n`, modulo `√−d`. This holds also for frame entries with a denominator
prime to `d`, so the comparison applies to the linear forms in products of CM theta functions.

The signed partner convention is that of `New.Parameters.norm_pow_sub_conj_partner_le` in
[`New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/FormalGroup/ThetaProducts.lean
-/

public section

open NumberField IsCyclotomicExtension
open scoped ComplexConjugate

namespace TauCeti.OneSidedBound.Parameters

-- Conjugation reverses the cyclotomic exponent of the signed label, giving arithmetic Frobenius.
private theorem exists_ramified_partner_automorphisms (P : Parameters) (s n : ℕ)
    (u : (ZMod (P.q₁ s))ˣ) :
    ∃ (g : P.hostField s ≃ₐ[P.baseField] P.hostField s) (σ : Gal(P.hostField s/ℚ)),
      σ (P.hostRoot s) = P.hostRoot s ^ (P.d ^ n) ∧
      ∀ x : P.hostField s, (g x : ℂ) = P.hostEmbedding s u x ∧
        (σ (g x) : ℂ) =
          conj (P.hostEmbedding s (P.placeOfInt s (-(P.d ^ n : ℕ) : ℤ) * u) x) := by
  let E := P.hostField s
  let a := autEquivPow E (P.irreducible_cyclotomic_baseField s)
  let k := P.d ^ n
  let v := P.placeOfInt s (-(k : ℤ))
  let cE := (Complex.conjAe.restrictScalars ℚ).restrictNormal E
  let σ := cE * (a.symm v).restrictScalars ℚ
  have hζ := P.isPrimitiveRoot_hostRoot s
  have hζC := hζ.map_of_injective (algebraMap E ℂ).injective
  have hconjE (z : E) : ((cE z : E) : ℂ) = conj (z : ℂ) :=
    (Complex.conjAe.restrictScalars ℚ).restrictNormal_commutes E z
  have hpow (w : (ZMod (P.q₁ s))ˣ) :
      a.symm w (P.hostRoot s) = P.hostRoot s ^ (w : ZMod (P.q₁ s)).val :=
    (autEquivPow_apply_of_pow_eq_one E (P.irreducible_cyclotomic_baseField s)
      (a.symm w) hζ.pow_eq_one).trans (by simp [a])
  have hemb (w : (ZMod (P.q₁ s))ˣ) : P.hostEmbedding s w =
      (P.hostField s).val.comp (a.symm w).toAlgHom := by
    apply (hζ.powerBasis P.baseField).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen, hostEmbedding_hostRoot, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom, hpow w, map_pow]
    rfl
  refine ⟨a.symm u, σ, ?_, fun x ↦ ⟨by rw [hemb]; rfl, ?_⟩⟩
  · have hu : IsUnit ((-(k : ℤ) : ℤ) : ZMod P.q₀) := by
      push_cast
      exact ((ZMod.isUnit_iff_coprime k P.q₀).mpr
        (((P.coprime_q₁_d s).symm.coprime_dvd_right (P.q₀_dvd_q₁ s)).pow_left n)).neg
    have hv : (v : ZMod (P.q₁ s)) = -(k : ZMod (P.q₁ s)) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using P.val_placeOfInt_of_isUnit s hu
    have hmod : (k + (v : ZMod (P.q₁ s)).val) ≡ 0 [MOD P.q₁ s] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by simp [Nat.cast_add, hv])
    have hconj : conj (P.hostRoot s : ℂ) = (P.hostRoot s : ℂ)⁻¹ :=
      (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζC.pow_eq_one (NeZero.ne _))).symm
    apply (algebraMap E ℂ).injective
    simp only [σ, AlgEquiv.mul_apply, IntermediateField.algebraMap_apply,
      AlgEquiv.restrictScalars_apply, hconjE]
    rw [hpow v, IntermediateField.coe_pow, IntermediateField.coe_pow, map_pow, hconj, inv_pow]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add]
    simpa only [pow_zero, IntermediateField.algebraMap_apply] using
      pow_eq_pow_of_modEq hmod hζC.pow_eq_one
  · simp only [σ, AlgEquiv.mul_apply, AlgEquiv.restrictScalars_apply, hconjE, hemb,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, map_mul]
    rfl

-- Clear both denominators in the ring of integers, so the error is divisible by the
-- ramified uniformizer before any norm is taken.
private theorem exists_integral_ramified_difference (P : Parameters) (s n : ℕ)
    (σ : Gal(P.hostField s/ℚ)) (hσ : σ (P.hostRoot s) = P.hostRoot s ^ (P.d ^ n))
    (y : P.hostField s) {c : ℕ} (hy : IsIntegral ℤ ((c : P.hostField s) * y)) :
    ∃ w : 𝓞 (P.hostField s),
      (c : P.hostField s) ^ (P.d ^ n + 1) * (y ^ (P.d ^ n) - σ y) =
        algebraMap P.baseField (P.hostField s) P.baseRoot * (w : P.hostField s) := by
  let E := P.hostField s
  let k := P.d ^ n
  have hint : IsIntegral ℤ (P.baseRoot ^ 2) := by
    rw [P.baseRoot_sq]
    exact (isIntegral_natCast (R := ℤ) P.d).neg
  let θ : 𝓞 E := ⟨algebraMap P.baseField E P.baseRoot, (hint.of_pow (by decide)).algebraMap⟩
  have hθ : θ ^ 2 = -(P.d : 𝓞 E) := by
    apply RingOfIntegers.ext
    simp only [map_pow, map_neg, map_natCast]
    have ht : algebraMap (𝓞 E) E θ = algebraMap P.baseField E P.baseRoot := rfl
    rw [ht, ← map_pow, P.baseRoot_sq, map_neg, map_natCast]
  have hram : P.d ∈ ramifiedPrimes P.baseField :=
    (mem_ramifiedPrimes_iff_dvd_discr P.prime_d).mpr (by rw [P.discr_baseField]; simp)
  let b : 𝓞 E := ⟨_, hy⟩
  let b' : 𝓞 E := σ • b
  have hb : θ ∣ b ^ k - b' :=
    dvd_pow_sub_smul_of_mem_ramifiedPrimes P.finrank_baseField hram
      (P.prime_d.coprime_iff_not_dvd.mp (P.coprime_q₁_d s).symm) hθ
      (P.isPrimitiveRoot_hostRoot s) σ n hσ b
  have hd : θ ∣ (P.d : 𝓞 E) := by
    refine ⟨-θ, ?_⟩
    rw [mul_neg, ← sq, hθ, neg_neg]
  have hck : (P.d : ℤ) ∣ (c : ℤ) - (c : ℤ) ^ k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [k, ZMod.pow_card_pow]
  have hcθ : θ ∣ (c : 𝓞 E) - (c : 𝓞 E) ^ k :=
    hd.trans (by simpa using map_dvd (Int.castRingHom (𝓞 E)) hck)
  have hdiv : θ ∣ b ^ k * (c : 𝓞 E) - (c : 𝓞 E) ^ k * b' := by
    convert dvd_add (dvd_mul_of_dvd_left hb (c : 𝓞 E)) (dvd_mul_of_dvd_left hcθ b') using 1
    ring
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨w, ?_⟩
  have hθE : algebraMap (𝓞 E) E θ = algebraMap P.baseField E P.baseRoot := (rfl)
  have hbE : algebraMap (𝓞 E) E b = (c : E) * y := (rfl)
  have hwE := congrArg (algebraMap (𝓞 E) E) hw
  simp only [map_sub, map_mul, map_natCast, map_pow, b', algebraMap_smul_eq_apply, hbE, hθE,
    ← RingOfIntegers.coe_eq_algebraMap] at hwE
  rw [← hwE, pow_succ, mul_pow]
  ring

/-- At the ramified prime `d`, Frobenius to the `n`-th power agrees modulo `√−d` with
complex conjugation at the place labeled by `[-d ^ n] * u`. The coefficient `x` may have
a denominator prime to `d`. The case `n = 0` is included. -/
theorem norm_hostEmbedding_pow_sub_ramified_partner_le (P : Parameters) (s n : ℕ)
    {F : Type*} [NormedField F] [NormedAlgebra ℚ_[P.d] F]
    (ι : ℂ →+* F) (u : (ZMod (P.q₁ s))ˣ) (x : P.hostField s)
    (hx : ∃ c : ℕ, P.d.Coprime c ∧ IsIntegral ℤ ((c : P.hostField s) * x)) :
    ‖ι (P.hostEmbedding s u x) ^ (P.d ^ n) -
      ι (conj (P.hostEmbedding s (P.placeOfInt s (-(P.d ^ n : ℕ) : ℤ) * u) x))‖ ≤
      ‖ι (P.baseRoot : ℂ)‖ := by
  obtain ⟨g, σ, hσ, hplaces⟩ := exists_ramified_partner_automorphisms P s n u
  obtain ⟨c, hc, hint⟩ := hx
  have hyint : IsIntegral ℤ ((c : P.hostField s) * g x) := by
    simpa only [RingHom.toIntAlgHom_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, map_mul, map_natCast] using
      hint.map g.toRingEquiv.toRingHom.toIntAlgHom
  obtain ⟨w, hw⟩ := exists_integral_ramified_difference P s n σ hσ (g x) hyint
  let f := ι.comp (P.hostField s).val.toRingHom
  have hcnorm : ‖(c : F)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[P.d] F), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr hc
  have h₁ : f (g x) = ι (P.hostEmbedding s u x) := congrArg ι (hplaces x).1
  have h₂ : f (σ (g x)) =
      ι (conj (P.hostEmbedding s (P.placeOfInt s (-(P.d ^ n : ℕ) : ℤ) * u) x)) :=
    congrArg ι (hplaces x).2
  have hbase : f (algebraMap P.baseField (P.hostField s) P.baseRoot) = ι (P.baseRoot : ℂ) := (rfl)
  have heq := congrArg norm (congrArg f hw)
  simp only [map_mul, map_pow, map_natCast, map_sub, norm_mul, norm_pow, hcnorm, one_pow,
    one_mul, hbase, h₁, h₂] at heq
  have : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[P.d]
  have hw₁ := IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
    (w.isIntegral_coe.map f.toIntAlgHom)
  exact heq.trans_le (mul_le_of_le_one_right (norm_nonneg _) hw₁)

end TauCeti.OneSidedBound.Parameters
