/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Special inert primes of an extension of number fields

Let `F / K` be an extension of number fields. A prime `v` of `𝓞 K` is *special inert* in `F`
(`Ideal.IsSpecialInert`) when its absolute norm is an odd rational prime `p`, the prime `p` is
unramified in `F`, and the extended ideal `v 𝓞 F` is again prime. For a CM extension `F / F⁺`
these are the special inert places of Liu–Tian–Xiao–Zhang–Zhu: the places of `F⁺` inert in `F`,
over an odd prime `p` unramified in `F`, with completion `F⁺_v ≅ ℚ_p`. Arithmetic level raising
for unitary Shimura varieties takes place at such a place, where the unitary group is
unramified and its local integral models are smooth or strictly semistable.

The definition asks only that the absolute norm of `v` be prime; this already forces `v` to be a
nonzero maximal ideal (`Ideal.IsSpecialInert.ne_bot`, `Ideal.IsSpecialInert.isMaximal`) lying over
`p` (`Ideal.IsSpecialInert.liesOver`) with residue degree one over `ℤ`. The local invariants of a
special inert prime are then those of an unramified local extension: `v` is unramified of residue
degree one over `p`, so `F⁺_v ≅ ℚ_p`, and the prime `w = v 𝓞 F` above it is unramified over `v`
with residue degree `[F : K]`. For a CM extension this is residue degree two, so `F_w` is the
unramified quadratic extension of `ℚ_p`, with residue field of `p²` elements.

Conversely `v` stays prime in `F` as soon as some prime above it has full residue degree
`[F : K]` (`Ideal.IsSpecialInert.of_inertiaDeg_eq_finrank`). The predicate is transported along
compatible isomorphisms of the base and the extension (`Ideal.isSpecialInert_map_ringEquiv_iff`),
for instance along an isomorphism of CM fields, which respects complex conjugation and hence
maps maximal real subfields to each other.

## Main definitions

* `Ideal.IsSpecialInert v F`: the prime `v` of `𝓞 K` is special inert in `F`.

## Main results

* `Ideal.IsSpecialInert.inertiaDeg_eq_one`, `Ideal.IsSpecialInert.ramificationIdx_eq_one`: a
  special inert prime has residue degree one and is unramified over `ℤ`.
* `Ideal.IsSpecialInert.inertiaDeg_map`, `Ideal.IsSpecialInert.ramificationIdx_map`: the prime
  `v 𝓞 F` has residue degree `[F : K]` and ramification index one over `v`.
* `Ideal.map_algebraMap_eq_of_inertiaDeg_eq_finrank`: an ideal with a prime above it of full
  residue degree `[F : K]` generates that prime.
* `Ideal.IsSpecialInert.of_inertiaDeg_eq_finrank`: special inertness from a prime above `v` of
  full residue degree.
* `Ideal.isSpecialInert_map_ringEquiv_iff`: transport along compatible isomorphisms.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definitions 3.3.1–3.3.4.
-/

public section

open NumberField Module

namespace Ideal

variable {K : Type*} [Field K] [NumberField K]

/-- An ideal `v` of `𝓞 K` stays prime in an extension `F` of number fields as soon as some prime
`P` of `𝓞 F` above it has residue degree `[F : K]` over `v`: then `v 𝓞 F = P`. -/
theorem map_algebraMap_eq_of_inertiaDeg_eq_finrank {F : Type*} [Field F] [NumberField F]
    [Algebra K F] {v : Ideal (𝓞 K)} (P : Ideal (𝓞 F)) [P.IsPrime] [P.LiesOver v]
    (hP : P.inertiaDeg (𝓞 K) = finrank K F) : v.map (algebraMap (𝓞 K) (𝓞 F)) = P := by
  obtain rfl | hv := eq_or_ne v ⊥
  · rw [map_bot, eq_bot_of_liesOver_bot (𝓞 K) P]
  obtain ⟨J, hJ⟩ := dvd_iff_le.mpr (map_le_iff_le_comap.mpr (P.over_def v).le)
  have hN : absNorm (v.map (algebraMap (𝓞 K) (𝓞 F))) = absNorm P := by
    rw [absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F, ← hP,
      absNorm_pow_inertiaDeg v P]
  have hP₀ : absNorm P ≠ 0 := by
    rw [← absNorm_pow_inertiaDeg v P]
    exact pow_ne_zero _ (absNorm_eq_zero_iff.not.mpr hv)
  rw [hJ, map_mul, Nat.mul_eq_left hP₀, absNorm_eq_one_iff] at hN
  rw [hJ, hN, mul_top]

/-- A prime `v` of a number field `K` is *special inert* in an extension `F` of `K` if its
absolute norm is an odd rational prime `p`, the prime `p` is unramified in `F`, and `v` stays
prime in `𝓞 F`. Prime absolute norm makes `v` a nonzero prime of residue degree one over `p`
(`Ideal.IsSpecialInert.isMaximal`, `Ideal.IsSpecialInert.inertiaDeg_eq_one`).

For a CM field `F` over its maximal real subfield `F⁺ = K` these are the special inert places of
Liu–Tian–Xiao–Zhang–Zhu, Definition 3.3.4: places of `F⁺` inert in `F`, over an odd prime `p`
unramified in `F`, with `F⁺_v ≅ ℚ_p`. -/
structure IsSpecialInert (v : Ideal (𝓞 K)) (F : Type*) [Field F] [Algebra K F] : Prop where
  /-- The absolute norm of `v` is a rational prime `p`. -/
  prime_absNorm : (absNorm v).Prime
  /-- The rational prime `p` below `v` is odd. -/
  absNorm_ne_two : absNorm v ≠ 2
  /-- The rational prime `p` below `v` is unramified in `F`. -/
  isUnramifiedIn : Algebra.IsUnramifiedIn (𝓞 F) (span {(absNorm v : ℤ)})
  /-- The prime `v` stays prime in `F`. -/
  isPrime_map : (v.map (algebraMap (𝓞 K) (𝓞 F))).IsPrime

namespace IsSpecialInert

variable {v : Ideal (𝓞 K)} {F : Type*} [Field F] [Algebra K F]

/-- A special inert prime is nonzero. -/
theorem ne_bot (h : v.IsSpecialInert F) : v ≠ ⊥ :=
  absNorm_eq_zero_iff.not.mp h.prime_absNorm.ne_zero

/-- A special inert prime is a maximal ideal. -/
theorem isMaximal (h : v.IsSpecialInert F) : v.IsMaximal :=
  (isPrime_of_irreducible_absNorm h.prime_absNorm).isMaximal h.ne_bot

/-- The rational prime below a special inert prime is odd. -/
theorem odd_absNorm (h : v.IsSpecialInert F) : Odd (absNorm v) :=
  h.prime_absNorm.odd_of_ne_two h.absNorm_ne_two

/-- A special inert prime lies over the rational prime given by its absolute norm. -/
theorem liesOver (h : v.IsSpecialInert F) : v.LiesOver (span {(absNorm v : ℤ)}) := by
  have := h.isMaximal
  have : NeZero v := ⟨h.ne_bot⟩
  rw [← (Nat.prime_dvd_prime_iff_eq (Nat.absNorm_under_prime v) h.prime_absNorm).mp
    (Int.absNorm_under_dvd_absNorm v)]
  exact Int.liesOver_span_absNorm v

/-- A special inert prime has residue degree one over `ℤ`: its residue field is `𝔽_p`. -/
theorem inertiaDeg_eq_one (h : v.IsSpecialInert F) : v.inertiaDeg ℤ = 1 := by
  have := h.liesOver
  have := h.isMaximal
  exact Nat.pow_right_injective h.prime_absNorm.two_le
    ((pow_inertiaDeg (absNorm v) v).trans (pow_one _).symm)

/-- The prime `v 𝓞 F` above a special inert prime `v` lies over `v`. -/
theorem liesOver_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).LiesOver v :=
  ⟨h.isMaximal.eq_of_le (h.isPrime_map.comap _).ne_top le_comap_map⟩

variable [NumberField F]

/-- The prime `v 𝓞 F` above a special inert prime `v` is unramified over `ℤ`. -/
theorem ramificationIdx_int_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).ramificationIdx ℤ = 1 := by
  have := h.isPrime_map
  have := h.liesOver
  have := h.liesOver_map
  exact h.isUnramifiedIn.ramificationIdx_eq_one
    (LiesOver.trans (v.map (algebraMap (𝓞 K) (𝓞 F))) v _)

/-- A special inert prime is unramified over `ℤ`. -/
theorem ramificationIdx_eq_one (h : v.IsSpecialInert F) : v.ramificationIdx ℤ = 1 := by
  have := h.liesOver_map
  exact Nat.eq_one_of_mul_eq_one_right
    ((ramificationIdx_tower v (v.map (algebraMap (𝓞 K) (𝓞 F)))).symm.trans
      h.ramificationIdx_int_map)

/-- The prime `v 𝓞 F` above a special inert prime `v` is unramified over `v`. -/
theorem ramificationIdx_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).ramificationIdx (𝓞 K) = 1 := by
  have := h.liesOver_map
  exact Nat.eq_one_of_mul_eq_one_left
    ((ramificationIdx_tower v (v.map (algebraMap (𝓞 K) (𝓞 F)))).symm.trans
      h.ramificationIdx_int_map)

/-- The prime `v 𝓞 F` above a special inert prime `v` has residue degree `[F : K]` over `v`. -/
theorem inertiaDeg_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).inertiaDeg (𝓞 K) = finrank K F := by
  have := h.isPrime_map
  have := h.liesOver_map
  have h₁ := absNorm_pow_inertiaDeg v (v.map (algebraMap (𝓞 K) (𝓞 F)))
  rw [absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 F) F] at h₁
  exact Nat.pow_right_injective h.prime_absNorm.two_le h₁

/-- The prime `v 𝓞 F` above a special inert prime `v` has residue degree `[F : K]` over `ℤ`. -/
theorem inertiaDeg_int_map (h : v.IsSpecialInert F) :
    (v.map (algebraMap (𝓞 K) (𝓞 F))).inertiaDeg ℤ = finrank K F := by
  have := h.liesOver_map
  rw [inertiaDeg_tower v (v.map (algebraMap (𝓞 K) (𝓞 F))), h.inertiaDeg_eq_one, one_mul,
    h.inertiaDeg_map]

/-- **Special inertness from residue degrees.** A prime `v` of odd prime absolute norm `p`, with
`p` unramified in `F`, is special inert in `F` as soon as some prime of `𝓞 F` above `v` has
residue degree `[F : K]` over `v`. -/
theorem of_inertiaDeg_eq_finrank (hp : (absNorm v).Prime) (h₂ : absNorm v ≠ 2)
    (hunr : Algebra.IsUnramifiedIn (𝓞 F) (span {(absNorm v : ℤ)})) (P : Ideal (𝓞 F)) [P.IsPrime]
    [P.LiesOver v] (hP : P.inertiaDeg (𝓞 K) = finrank K F) : v.IsSpecialInert F := by
  refine ⟨hp, h₂, hunr, ?_⟩
  rwa [map_algebraMap_eq_of_inertiaDeg_eq_finrank P hP]

end IsSpecialInert

variable {F : Type*} [Field F] [NumberField F] [Algebra K F]
  {K' F' : Type*} [Field K'] [NumberField K'] [Field F'] [NumberField F'] [Algebra K' F']

/-- Special inertness is transported along an isomorphism `τ : K ≃ K'` of base fields and a
compatible isomorphism `σ : F ≃ F'` of extensions. -/
theorem IsSpecialInert.map_ringEquiv {v : Ideal (𝓞 K)} (h : v.IsSpecialInert F) (τ : K ≃+* K')
    (σ : F ≃+* F') (hστ : ∀ x, σ (algebraMap K F x) = algebraMap K' F' (τ x)) :
    (v.map (RingOfIntegers.mapRingEquiv τ)).IsSpecialInert F' := by
  have hp : Prime (absNorm v : ℤ) := Nat.prime_iff_prime_int.mp h.prime_absNorm
  have hmap : ((v.map (RingOfIntegers.mapRingEquiv τ)).map (algebraMap (𝓞 K') (𝓞 F'))) =
      (v.map (algebraMap (𝓞 K) (𝓞 F))).map (RingOfIntegers.mapRingEquiv σ) := by
    rw [← map_coe (RingOfIntegers.mapRingEquiv τ), ← map_coe (RingOfIntegers.mapRingEquiv σ),
      map_map, map_map]
    congr 1
    ext x
    simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
      RingOfIntegers.mapRingEquiv_apply, ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K F, IsScalarTower.algebraMap_apply (𝓞 K') K' F', hστ]
    simp [← RingOfIntegers.coe_eq_algebraMap]
  refine ⟨by simpa using h.prime_absNorm, by simpa using h.absNorm_ne_two, ?_, ?_⟩
  · rw [absNorm_map_of_ringEquiv, ← not_dvd_discr_iff_isUnramifiedIn F' (𝓞 F') hp,
      ← discr_eq_discr_of_algEquiv F σ.toRatAlgEquiv, not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hp]
    exact h.isUnramifiedIn
  · rw [hmap]
    have := h.isPrime_map
    exact map_isPrime_of_equiv _

/-- Special inertness is invariant under an isomorphism `τ : K ≃ K'` of base fields together with
a compatible isomorphism `σ : F ≃ F'` of extensions. -/
theorem isSpecialInert_map_ringEquiv_iff {v : Ideal (𝓞 K)} (τ : K ≃+* K') (σ : F ≃+* F')
    (hστ : ∀ x, σ (algebraMap K F x) = algebraMap K' F' (τ x)) :
    (v.map (RingOfIntegers.mapRingEquiv τ)).IsSpecialInert F' ↔ v.IsSpecialInert F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_ringEquiv τ σ hστ⟩
  have hστ' : ∀ x, σ.symm (algebraMap K' F' x) = algebraMap K F (τ.symm x) := fun x ↦ by
    rw [σ.symm_apply_eq, hστ, τ.apply_symm_apply]
  have hv :
      (v.map (RingOfIntegers.mapRingEquiv τ)).map (RingOfIntegers.mapRingEquiv τ.symm) = v := by
    rw [← map_coe (RingOfIntegers.mapRingEquiv τ), ← map_coe (RingOfIntegers.mapRingEquiv τ.symm),
      map_map]
    convert map_id v
    ext x
    simp
  simpa only [hv] using h.map_ringEquiv τ.symm σ.symm hστ'

end Ideal
