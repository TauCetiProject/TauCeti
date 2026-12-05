/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Integral resolutions from level-normalized tight frames

An integral generator of norm `M` normalizes a tight frame of bound `M` without changing
its multiplicities. At primes away from the level and the denominators of the frame, both
its normalized coordinates and their complex conjugates belong to the local integer ring.
The reconstruction identity therefore holds in that ring, where it can be reduced modulo
a divisor of the rational prime to contract the linear forms in a theta product.

The level normalization is that of `New.Data.isResolution_resolutionVectors` and
`New.Data.isIntegralAbove_resolutionVectors` in `New/Derivatives/Sharpness/Cases.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open Finset

namespace TauCeti

/-- Dividing the coordinates of a tight frame by a scalar whose Hermitian square is the frame
bound gives a resolution of the identity, with the same multiplicities. -/
theorem sum_mul_div_star_div_eq_ite_of_tight_frame
    {K J X : Type*} [Field K] [StarRing K] [Fintype J] [DecidableEq X]
    {v : J → X → K} {m : J → ℕ} {δ : K} (hδ : δ ≠ 0)
    (hframe : ∀ x y, ∑ i, (m i : K) * v i x * star (v i y) =
      if x = y then δ * star δ else 0) (x y : X) :
    ∑ i, (m i : K) * (v i x / δ) * star (v i y / δ) = if x = y then 1 else 0 := by
  calc
    _ = (∑ i, (m i : K) * v i x * star (v i y)) / (δ * star δ) := by
      rw [sum_div]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [star_div₀, ← mul_div_assoc (m i : K), ← mul_div_mul_comm]
    _ = _ := by rw [hframe]; split <;> simp [hδ]

namespace PrimePadicIso

/-- Normalize a tight frame of bound `M` by a level generator `δ` of Hermitian square `M`.
If the coordinates become algebraic integers after multiplication by `Q`, then at a prime
coprime to `Q * M` the two normalized coordinate arrays give a resolution over the local
integer ring itself, not just over `ℂ`. The arrays are the coordinates and the conjugate
coordinates, respectively. -/
theorem exists_integral_resolution_of_tight_frame (ι : PrimePadicIso)
    {J X : Type*} [Fintype J] [DecidableEq X] {v : J → X → ℂ} {m : J → ℕ}
    {Q M : ℕ} {δ : ℂ} (hQ : ι.prime.Coprime Q) (hM : ι.prime.Coprime M)
    (hδ : IsIntegral ℤ δ) (hδM : δ * star δ = (M : ℂ))
    (hv : ∀ i x, IsIntegral ℤ ((Q : ℂ) * v i x))
    (hframe : ∀ x y, ∑ i, (m i : ℂ) * v i x * star (v i y) =
      if x = y then (M : ℂ) else 0) :
    ∃ a b : J → X → ι.integers,
      (∀ i x, (a i x : ℂ) = v i x / δ) ∧
      (∀ i x, (b i x : ℂ) = star (v i x / δ)) ∧
      (∀ x y, ∑ i, (m i : ι.integers) * a i x * b i y = if x = y then 1 else 0) := by
  have hnorm {z : ℂ} (hz : IsIntegral ℤ z) : ‖ι.iso z‖ ≤ 1 :=
    IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
      (hz.map ι.iso.toRingHom.toIntAlgHom)
  have hstar {z : ℂ} (hz : IsIntegral ℤ z) : IsIntegral ℤ (star z) :=
    hz.map Complex.conjAe.toRingEquiv.toRingHom.toIntAlgHom
  have hprod : ‖ι.iso δ‖ * ‖ι.iso (star δ)‖ = 1 := by
    rw [← norm_mul, ← map_mul, hδM, ι.norm_natCast_eq_one hM]
  have hone : ‖ι.iso δ‖ = 1 := by
    have h := mul_le_of_le_one_right (norm_nonneg (ι.iso δ)) (hnorm (hstar hδ))
    exact le_antisymm (hnorm hδ) (hprod ▸ h)
  have hconj : ‖ι.iso (star δ)‖ = 1 := by simpa only [hone, one_mul] using hprod
  have hδ₀ : δ ≠ 0 := by
    intro heq
    simp [heq] at hone
  have hmem (i : J) (x : X) : v i x / δ ∈ ι.integers := by
    have h := hnorm (hv i x)
    rw [map_mul, norm_mul, ι.norm_natCast_eq_one hQ, one_mul] at h
    simpa only [mem_integers, map_div₀, norm_div, hone, div_one] using h
  have hmemStar (i : J) (x : X) : star (v i x / δ) ∈ ι.integers := by
    have h := hnorm (hstar (hv i x))
    rw [star_mul, star_natCast, map_mul, norm_mul, ι.norm_natCast_eq_one hQ, mul_one] at h
    simpa only [mem_integers, star_div₀, map_div₀, norm_div, hconj, div_one] using h
  refine ⟨fun i x ↦ ⟨_, hmem i x⟩, fun i x ↦ ⟨_, hmemStar i x⟩,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun x y ↦ Subring.subtype_injective _ ?_⟩
  simpa only [map_sum, map_mul, map_natCast, apply_ite, map_one, map_zero,
    Subring.subtype_apply] using
    sum_mul_div_star_div_eq_ite_of_tight_frame hδ₀
      (by simpa only [hδM] using hframe) x y

end PrimePadicIso

namespace OneSidedBound.Parameters

/-- At a nonsplit prime, an embedded tight frame with denominator dividing the cyclotomic
order and bound the product of two split level primes gives an integral resolution of the
identity. The two level primes may be specified just by their congruence modulo `d`. -/
theorem exists_integral_resolution_of_level_primes (P : Parameters) (s : ℕ) (ι : PrimePadicIso)
    {J X : Type*} [Fintype J] [DecidableEq X] {v : J → X → ℂ} {m : J → ℕ}
    {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (h₀ : p₀ ≡ 1 [MOD P.d])
    (h₁ : p₁ ≡ 1 [MOD P.d]) (hns : legendreSym P.d ι.prime ≠ 1)
    {δ : ℂ} (hδ : IsIntegral ℤ δ) (hδM : δ * star δ = ((p₀ * p₁ : ℕ) : ℂ))
    (hv : ∀ i x, IsIntegral ℤ ((P.q₁ s : ℂ) * v i x))
    (hframe : ∀ x y, ∑ i, (m i : ℂ) * v i x * star (v i y) =
      if x = y then ((p₀ * p₁ : ℕ) : ℂ) else 0) :
    ∃ a b : J → X → ι.integers,
      (∀ i x, (a i x : ℂ) = v i x / δ) ∧
      (∀ i x, (b i x : ℂ) = star (v i x / δ)) ∧
      (∀ x y, ∑ i, (m i : ι.integers) * a i x * b i y = if x = y then 1 else 0) := by
  have hprime := ι.fact_prime.out
  have hQ : ι.prime.Coprime (P.q₁ s) :=
    hprime.coprime_iff_not_dvd.mpr fun h ↦ hns (P.legendreSym_eq_one_of_dvd_q₁ h)
  have hcop {q : ℕ} (hq : q.Prime) (hm : q ≡ 1 [MOD P.d]) : ι.prime.Coprime q := by
    refine hprime.coprime_iff_not_dvd.mpr fun hd ↦ hns ?_
    have he := (Nat.prime_dvd_prime_iff_eq hprime hq).mp hd
    have hc : (q : ZMod P.d) = 1 := by
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff q 1 P.d).mpr hm
    rw [he, legendreSym]
    simp [hc]
  exact ι.exists_integral_resolution_of_tight_frame hQ ((hcop hp₀ h₀).mul_right (hcop hp₁ h₁))
    hδ hδM hv hframe

end OneSidedBound.Parameters

end TauCeti
