/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.GL2K0`, `TauCeti.GL2K1` and `TauCeti.bottomRowMod` occur in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel
-- `IsDedekindDomain.HeightOneSpectrum` and `Ideal.absNorm` occur in the statements below.
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.DedekindDomain.Dvr
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel.Index.Local
-- Non-public: coprime pairs lift modulo `I`, and the counts of units and of unimodular rows of
-- `A ⧸ I` are used only in the proofs.
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.DedekindDomain.Totient

/-!
# The indices of the congruence levels `K₀(I)` and `K₁(I)` over a Dedekind domain

Let `A` be a Dedekind domain and `I` an ideal of `A`. Over a Dedekind domain every unimodular row
of `(A ⧸ I)²` is the bottom row modulo `I` of an element of `SL₂(A)`
(`TauCeti.exists_bottomRowMod_eq_of_isDedekindDomain`): coprime residues lift to coprime elements
of `A` (`IsCoprime.exists_quotientMk_lifts`), and a coprime pair is the bottom row of a matrix of
determinant one. So the bottom row modulo `I` identifies the right cosets of `K₁(I)` with the
unimodular rows of `(A ⧸ I)²` and those of `K₀(I)` with the projective line `ℙ¹(A ⧸ I)`
(`TauCeti.GL2K1.index_eq_card`, `TauCeti.GL2K0.index_eq_card`), as over a local ring.

When `A` is infinite, with `N = Ideal.absNorm` and the products running over the height-one
primes `𝔭 ∣ I`, counting unimodular rows and units through the Chinese remainder theorem gives

* `[GL₂(A) : K₁(I)] = N I ^ 2 · ∏_{𝔭 ∣ I} (1 - N 𝔭 ^ (-2))`, Jordan's totient `J₂(I)`, and
* `[GL₂(A) : K₀(I)] = N I · ∏_{𝔭 ∣ I} (1 + (N 𝔭)⁻¹) = #ℙ¹(A ⧸ I)`,

since `[K₀(I) : K₁(I)] = #(A ⧸ I)ˣ = N I · ∏_{𝔭 ∣ I} (1 - (N 𝔭)⁻¹)`. For `A = ℤ` and `I = (N)` these
are the classical indices `N ∏_{p ∣ N} (1 + 1/p)` of `Γ₀(N)` and `N² ∏_{p ∣ N} (1 - 1/p²)` of
`Γ₁(N)`; for the ring of integers of an imaginary quadratic field they are the indices of the
Bianchi congruence subgroups `Γ₀(𝔫)` and `Γ₁(𝔫)` of `GL₂(𝓞_K)`. As in
`Ideal.card_units_quotient_mul_prod_absNorm`, the set of primes dividing `I` is passed as a
`Finset` `S` with `∀ v, v ∈ S ↔ v.asIdeal ∣ I`. When `A ⧸ I` is infinite both sides vanish:
`N I = 0`, and the points `(1 : t)` of `ℙ¹(A ⧸ I)` for `t : A ⧸ I` are distinct, so the indices
are `0`.

## Main results

* `TauCeti.exists_bottomRowMod_eq_of_isDedekindDomain`: over a Dedekind domain every unimodular
  row of `(A ⧸ I)²` is a bottom row modulo `I`.
* `TauCeti.GL2K1.index_mul_prod_absNorm_sq`:
  `[GL₂(A) : K₁(I)] · ∏_{𝔭 ∈ S} N 𝔭 ^ 2 = N I ^ 2 · ∏_{𝔭 ∈ S} (N 𝔭 ^ 2 - 1)` in `ℕ`.
* `TauCeti.GL2K0.index_mul_prod_absNorm`:
  `[GL₂(A) : K₀(I)] · ∏_{𝔭 ∈ S} N 𝔭 = N I · ∏_{𝔭 ∈ S} (N 𝔭 + 1)` in `ℕ`.
* `TauCeti.GL2K0.index_eq_prod_absNorm_pow_mul`: at a nonzero finite-index level, a prime power
  `Pᵉ` exactly dividing the level contributes `N(P)^(e-1) (N(P)+1)`.
* `TauCeti.GL2K0.index_eq_absNorm_mul_prod`: `[GL₂(A) : K₀(I)] = N I · ∏_{𝔭 ∣ I} (1 + (N 𝔭)⁻¹)`
  in any semifield of characteristic zero.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM 228, §1.2, for the indices
  of `Γ₀(N)` and `Γ₁(N)` in `SL₂(ℤ)`.
* J. Voight, *Quaternion Algebras*, GTM 288, Lemma 26.4.1 and 26.4.3 (pp. 438–440), for the
  projective line of a commutative ring and its count.
-/

public section

namespace TauCeti

open IsDedekindDomain Ideal
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (I : Ideal A)

/-- **Every unimodular row is a bottom row** over a Dedekind domain: every unimodular row of
`(A ⧸ I)²` is the bottom row modulo `I` of an element of `GL₂(A)`, which can be taken of
determinant one. Its coordinates are coprime residues, which lift to coprime elements of `A`, and
a coprime pair is the bottom row of a matrix of `SL₂(A)`. -/
theorem exists_bottomRowMod_eq_of_isDedekindDomain {v : Fin 2 → A ⧸ I}
    (hv : Module.IsUnimodular (A ⧸ I) v) :
    ∃ g : SL(2, A), bottomRowMod I (Matrix.SpecialLinearGroup.toGL g) = v := by
  obtain ⟨b, hb⟩ := TauCeti.Module.isUnimodular_pi_iff.mp hv
  have hcop : IsCoprime (v 0) (v 1) :=
    ⟨b 0, b 1, by simpa [Fin.sum_univ_two, mul_comm] using hb⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hcop.exists_quotientMk_lifts
  obtain ⟨g, hg0, hg1⟩ := hxy.exists_SL2_row 1
  refine ⟨g, funext fun j ↦ ?_⟩
  fin_cases j <;> simp [hg0, hg1, hx, hy]

section ClearedDenominators

variable [Infinite A] {S : Finset (HeightOneSpectrum A)}

/-- **The index of `K₁(I)`** over an infinite Dedekind domain: if `S` is the set of height-one
primes dividing `I`, then
`[GL₂(A) : K₁(I)] · ∏_{𝔭 ∈ S} N 𝔭 ^ 2 = N I ^ 2 · ∏_{𝔭 ∈ S} (N 𝔭 ^ 2 - 1)`, where
`N = Ideal.absNorm`. The index is the number of unimodular rows of `(A ⧸ I)²`; both sides vanish
when `A ⧸ I` is infinite. -/
theorem GL2K1.index_mul_prod_absNorm_sq (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    (GL2K1 I).index * ∏ v ∈ S, absNorm v.asIdeal ^ 2 =
      absNorm I ^ 2 * ∏ v ∈ S, (absNorm v.asIdeal ^ 2 - 1) := by
  rcases finite_or_infinite (A ⧸ I) with hI | hI
  swap
  · rw [← Subgroup.relIndex_mul_index (GL2K1.le_GL2K0 I), GL2K0.index_eq_zero_of_infinite,
      absNorm_eq_natCard, Nat.card_eq_zero_of_infinite]
    simp
  rw [GL2K1.index_eq_card I]
  simpa only [Fintype.card_fin] using
    Ideal.card_isUnimodular_quotient_mul_prod_absNorm_pow I hS (Fin 2)

/-- **The index of `K₀(I)`** over an infinite Dedekind domain: if `S` is the set of height-one
primes dividing `I`, then
`[GL₂(A) : K₀(I)] · ∏_{𝔭 ∈ S} N 𝔭 = N I · ∏_{𝔭 ∈ S} (N 𝔭 + 1)`, where `N = Ideal.absNorm`. This
is the number of points of `ℙ¹(A ⧸ I)`; both sides vanish when `A ⧸ I` is infinite. For the form
with the factors `1 + (N 𝔭)⁻¹` in a field, see `TauCeti.GL2K0.index_eq_absNorm_mul_prod`. -/
theorem GL2K0.index_mul_prod_absNorm (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    (GL2K0 I).index * ∏ v ∈ S, absNorm v.asIdeal =
      absNorm I * ∏ v ∈ S, (absNorm v.asIdeal + 1) := by
  rcases finite_or_infinite (A ⧸ I) with hI | hI
  swap
  · simp [GL2K0.index_eq_zero_of_infinite, absNorm_eq_natCard]
  -- `[GL₂(A) : K₁(I)] = #(A ⧸ I)ˣ · [GL₂(A) : K₀(I)]`; divide the count for `K₁(I)` by the
  -- totient `#(A ⧸ I)ˣ · ∏ N 𝔭 = N I · ∏ (N 𝔭 - 1)`, which is nonzero.
  have h1 := GL2K1.index_mul_prod_absNorm_sq I hS
  rw [← Subgroup.relIndex_mul_index (GL2K1.le_GL2K0 I), GL2K1.relIndex_GL2K0_eq_card_units] at h1
  have hN : absNorm I ≠ 0 := (absNorm_ne_zero_iff I).mpr ‹_›
  have hNv (v) (hv : v ∈ S) : 2 ≤ absNorm v.asIdeal := by
    have h0 := ne_zero_of_dvd_ne_zero hN (map_dvd absNorm ((hS v).mp hv))
    have h1 : absNorm v.asIdeal ≠ 1 := absNorm_eq_one_iff.not.mpr v.isPrime.ne_top
    omega
  have hsq (n : ℕ) : n ^ 2 - 1 = (n + 1) * (n - 1) := by simpa using Nat.sq_sub_sq n 1
  have hX : 0 < absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1) :=
    Nat.mul_pos (Nat.pos_of_ne_zero hN) (Finset.prod_pos fun v hv ↦ by have := hNv v hv; omega)
  refine Nat.eq_of_mul_eq_mul_right hX ?_
  calc (GL2K0 I).index * (∏ v ∈ S, absNorm v.asIdeal) *
        (absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1))
      = Nat.card (A ⧸ I)ˣ * (GL2K0 I).index * ∏ v ∈ S, absNorm v.asIdeal ^ 2 := by
        rw [← Ideal.card_units_quotient_mul_prod_absNorm I hS, Finset.prod_pow]
        ring
    _ = absNorm I * (∏ v ∈ S, (absNorm v.asIdeal + 1)) *
        (absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1)) := by
        rw [h1, Finset.prod_congr rfl fun v _ ↦ hsq (absNorm v.asIdeal), Finset.prod_mul_distrib]
        ring

end ClearedDenominators

open UniqueFactorizationMonoid

open Classical in
/-- Integral form of the level index. A prime power `Pᵉ` exactly dividing the level contributes
`N(P)^(e-1) (N(P)+1)`. At the unit ideal the product is empty. -/
theorem GL2K0.index_eq_prod_absNorm_pow_mul [Finite (A ⧸ I)] (hI : I ≠ 0) :
    (GL2K0 I).index = ∏ P ∈ (factors I).toFinset,
      Ideal.absNorm P ^ ((factors I).count P - 1) * (Ideal.absNorm P + 1) := by
  let S := (factors I).toFinset
  have hp (P : S) : Prime (P : Ideal A) := prime_of_factor _ (Multiset.mem_toFinset.mp P.property)
  have (P : S) : (P : Ideal A).IsMaximal := (Ideal.isPrime_of_prime (hp P)).isMaximal (hp P).ne_zero
  let B (P : S) := Localization.AtPrime (P : Ideal A)
  let m (P : S) := IsLocalRing.maximalIdeal (B P)
  let k (P : S) := (factors I).count (P : Ideal A)
  let e : A ⧸ I ≃+* ∀ P : S, B P ⧸ m P ^ k P :=
    (IsDedekindDomain.quotientEquivPiFactors hI).trans (RingEquiv.piCongrRight fun P : S ↦
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow (P : Ideal A) (B P) (k P)).toRingEquiv)
  rw [GL2K0.index_eq_prod_of_quotientEquivPi I (fun P : S ↦ m P ^ k P) e]
  conv_rhs => rw [← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  have hP : Finite (A ⧸ (P : Ideal A)) := Finite.of_surjective _
    (Ideal.Quotient.factor_surjective (Ideal.le_of_dvd
      (dvd_of_mem_factors (Multiset.mem_toFinset.mp P.property))))
  let eP : (A ⧸ (P : Ideal A)) ≃ IsLocalRing.ResidueField (B P) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal (P : Ideal A) (B P)).toEquiv
  have : Finite (IsLocalRing.ResidueField (B P)) := Finite.of_equiv _ eP
  have : IsDiscreteValuationRing (B P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A (hp P).ne_zero _
  have hk : k P ≠ 0 := (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp P.property)).ne'
  rw [GL2K0.index_maximalIdeal_pow hk, Ideal.absNorm_of_ne_bot (by simpa using (hp P).ne_zero),
    Submodule.cardQuot_apply, Nat.card_congr eP]

open Classical in
/-- The index of `Γ₀(I)` is the norm of its level times `∏_{P ∣ I} (1 + 1/N(P))`, where the
product runs over the distinct prime ideal divisors of `I`. Both sides are zero for an infinite
quotient, including the zero ideal of an infinite Dedekind domain. -/
theorem GL2K0.index_eq_absNorm_mul_prod {F : Type*} [Semifield F] [CharZero F]
    (hI : I ≠ 0 ∨ Infinite (A ⧸ I)) :
    ((GL2K0 I).index : F) =
      Ideal.absNorm I * ∏ P ∈ (factors I).toFinset, (1 + (Ideal.absNorm P : F)⁻¹) := by
  cases finite_or_infinite (A ⧸ I)
  case inr h =>
    have hnorm : Ideal.absNorm I = 0 := by
      rcases eq_or_ne I ⊥ with rfl | hI
      · exact Ideal.absNorm_bot
      · rw [Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply, Nat.card_eq_zero_of_infinite]
    simp [GL2K0.index_eq_zero_of_infinite I, hnorm]
  case inl h =>
    have hI := hI.resolve_right (fun hinf ↦ hinf.not_finite h)
    -- Both the index and norm factor over the prime-power decomposition.
    have hprod : ∏ P ∈ (factors I).toFinset, P ^ (factors I).count P = I := by
      rw [← Finset.prod_multiset_count, associated_iff_eq.mp (factors_prod hI)]
    have hN : (Ideal.absNorm I : F) =
        ∏ P ∈ (factors I).toFinset, (Ideal.absNorm P : F) ^ (factors I).count P := by
      simpa only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun J : Ideal A ↦ (Ideal.absNorm J : F)) hprod.symm
    have hNI : Ideal.absNorm I ≠ 0 := by
      rw [Ideal.absNorm_of_ne_bot (by simpa using hI), Submodule.cardQuot_apply]
      exact Nat.card_pos.ne'
    rw [GL2K0.index_eq_prod_absNorm_pow_mul I hI, Nat.cast_prod, hN, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hm := Multiset.mem_toFinset.mp hP
    have hk := (Multiset.count_pos.mpr hm).ne'
    have hq : (Ideal.absNorm P : F) ≠ 0 := Nat.cast_ne_zero.mpr <|
      ne_zero_of_dvd_ne_zero hNI
        (map_dvd Ideal.absNorm (dvd_of_mem_factors hm))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    rw [← pow_sub_one_mul hk (Ideal.absNorm P : F), mul_assoc]
    congr 1
    rw [mul_add, mul_one, mul_inv_cancel₀ hq]

end TauCeti
