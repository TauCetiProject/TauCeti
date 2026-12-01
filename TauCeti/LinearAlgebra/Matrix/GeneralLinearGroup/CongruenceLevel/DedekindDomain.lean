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
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CongruenceLevel.Index
import TauCeti.RingTheory.DedekindDomain.Totient
-- Non-public: coprime pairs lift modulo `I` in the proof of the bottom-row lift.
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain

/-!
# The indices of the congruence levels `K₀(I)` and `K₁(I)` over a Dedekind domain

Let `A` be a Dedekind domain and `I` an ideal of `A`. Over a Dedekind domain every unimodular row
of `(A ⧸ I)²` is the bottom row modulo `I` of an element of `SL₂(A)`
(`TauCeti.exists_bottomRowMod_eq_of_isDedekindDomain`): coprime residues lift to coprime elements
of `A` (`IsCoprime.exists_quotientMk_lifts`), and a coprime pair is the bottom row of a matrix of
determinant one. The coset counts in `CongruenceLevel/Index.lean` apply over any commutative ring.
For finite quotients they use stable range at most one to count the right cosets of `K₁(I)` by
unimodular rows and those of `K₀(I)` by points of the projective line `ℙ¹(A ⧸ I)`
(`TauCeti.GL2K1.index_eq_card`, `TauCeti.GL2K0.index_eq_card`).

For a nonzero level with finite quotient, the Dedekind totient formulas count the unimodular rows
and the units of the quotient. Using the relative index of `K₁(I)` in `K₀(I)` and writing
`N = Ideal.absNorm`, this gives

* `[GL₂(A) : K₁(I)] = N I ^ 2 · ∏_{𝔭 ∣ I} (1 - N 𝔭 ^ (-2))`, Jordan's totient `J₂(I)`, and
* `[GL₂(A) : K₀(I)] = N I · ∏_{𝔭 ∣ I} (1 + (N 𝔭)⁻¹) = #ℙ¹(A ⧸ I)`,

since `[K₀(I) : K₁(I)] = #(A ⧸ I)ˣ = N I · ∏_{𝔭 ∣ I} (1 - (N 𝔭)⁻¹)`. For `A = ℤ` and `I = (N)` these
are the classical indices `N ∏_{p ∣ N} (1 + 1/p)` of `Γ₀(N)` and `N² ∏_{p ∣ N} (1 - 1/p²)` of
`Γ₁(N)`; for the ring of integers of an imaginary quadratic field they are the indices of the
Bianchi congruence subgroups `Γ₀(𝔫)` and `Γ₁(𝔫)` of `GL₂(𝓞_K)`. When `A ⧸ I` is infinite,
the norm and both natural-number indices are zero.

The products are indexed by `S = (factors I).toFinset`, the distinct prime factors of the level.
The cleared-denominator and semifield formulas apply when `I ≠ 0` or `A ⧸ I` is infinite.

## Main results

* `TauCeti.exists_bottomRowMod_eq_of_isDedekindDomain`: over a Dedekind domain every unimodular
  row of `(A ⧸ I)²` is a bottom row modulo `I`.
* `TauCeti.GL2K1.index_mul_prod_absNorm_sq`:
  `[GL₂(A) : K₁(I)] · ∏_{𝔭 ∈ S} N 𝔭 ^ 2 = N I ^ 2 · ∏_{𝔭 ∈ S} (N 𝔭 ^ 2 - 1)` in `ℕ`.
* `TauCeti.GL2K0.index_mul_prod_absNorm`:
  `[GL₂(A) : K₀(I)] · ∏_{𝔭 ∈ S} N 𝔭 = N I · ∏_{𝔭 ∈ S} (N 𝔭 + 1)` in `ℕ`.
* `TauCeti.GL2K0.index_eq_prod_absNorm_pow_mul`, `TauCeti.GL2K1.index_eq_prod_absNorm_pow_mul`:
  at a nonzero finite-index level, `Pᵉ` exactly dividing the level contributes
  `N(P)^(e-1) (N(P)+1)` to the index of `K₀` and `N(P)^(2e-2) (N(P)^2-1)` to that of `K₁`.
* `TauCeti.GL2K0.index_eq_absNorm_mul_prod`: `[GL₂(A) : K₀(I)] = N I · ∏_{𝔭 ∣ I} (1 + (N 𝔭)⁻¹)`
  in any semifield of characteristic zero, for `I ≠ 0` or infinite `A ⧸ I`.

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

open UniqueFactorizationMonoid

open Classical in
/-- The cleared-denominator indices for finite quotients follow from Jordan's and Euler's
totient formulas. -/
private theorem level_indices_mul_prod_absNorm [Finite (A ⧸ I)] (hI : I ≠ 0) :
    ((GL2K0 I).index * ∏ P ∈ (factors I).toFinset, absNorm P =
      absNorm I * ∏ P ∈ (factors I).toFinset, (absNorm P + 1)) ∧
    ((GL2K1 I).index * ∏ P ∈ (factors I).toFinset, absNorm P ^ 2 =
      absNorm I ^ 2 * ∏ P ∈ (factors I).toFinset, (absNorm P ^ 2 - 1)) := by
  obtain rfl | htop := eq_or_ne I ⊤
  · simp only [GL2K0_top, GL2K1_top, Subgroup.index_top, absNorm_top]
    rw [← Ideal.one_eq_top, factors_one]
    simp
  have : Infinite A := not_finite_iff_infinite.mp fun hfin ↦ by
    let := (Finite.isField_of_domain A).toField
    exact htop ((Ideal.eq_bot_or_top I).resolve_left hI)
  let T := (factors I).toFinset
  let S := T.preimage HeightOneSpectrum.asIdeal HeightOneSpectrum.asIdeal_injective.injOn
  have hS (v : HeightOneSpectrum A) : v ∈ S ↔ v.asIdeal ∣ I := by
    rw [Finset.mem_preimage, Multiset.mem_toFinset]
    refine ⟨dvd_of_mem_factors, fun hd ↦ ?_⟩
    obtain ⟨P, hP, hassoc⟩ := exists_mem_factors_of_dvd hI v.irreducible hd
    exact (associated_iff_eq.mp hassoc).symm ▸ hP
  have hprod (f : Ideal A → ℕ) : (∏ v ∈ S, f v.asIdeal) = ∏ P ∈ T, f P :=
    Finset.prod_preimage _ T _ f fun P hP hn ↦ by
      have hp := prime_of_factor P (Multiset.mem_toFinset.mp hP)
      exact (hn ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, rfl⟩).elim
  have h1 : (GL2K1 I).index * ∏ P ∈ T, absNorm P ^ 2 =
      absNorm I ^ 2 * ∏ P ∈ T, (absNorm P ^ 2 - 1) := by
    rw [GL2K1.index_eq_card]
    simpa only [Fintype.card_fin, hprod (fun P ↦ absNorm P ^ 2),
      hprod (fun P ↦ absNorm P ^ 2 - 1)] using
      (Ideal.card_isUnimodular_quotient_mul_prod_absNorm_pow I hS (Fin 2))
  have hu : Nat.card (A ⧸ I)ˣ * ∏ P ∈ T, absNorm P =
      absNorm I * ∏ P ∈ T, (absNorm P - 1) := by
    simpa only [hprod absNorm, hprod (fun P ↦ absNorm P - 1)] using
      Ideal.card_units_quotient_mul_prod_absNorm I hS
  refine ⟨?_, h1⟩
  have hN := (absNorm_ne_zero_iff I).mpr ‹Finite (A ⧸ I)›
  have hpos : 0 < ∏ P ∈ T, absNorm P := Finset.prod_pos fun P hP ↦
    Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hN
      (map_dvd absNorm (dvd_of_mem_factors (Multiset.mem_toFinset.mp hP))))
  refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.card_pos (α := (A ⧸ I)ˣ)) hpos) ?_
  calc
    _ = (GL2K1 I).index * ∏ P ∈ T, absNorm P ^ 2 := by
      rw [GL2K1.index_eq_card_units_mul_index_GL2K0, Finset.prod_pow]
      ring
    _ = _ := by
      have hsq (n : ℕ) : n ^ 2 - 1 = (n + 1) * (n - 1) := by simpa using Nat.sq_sub_sq n 1
      rw [h1, Finset.prod_congr rfl fun P _ ↦ hsq (absNorm P), Finset.prod_mul_distrib, hu]
      ring

open Classical in
/-- **The index of `K₁(I)`** in cleared-denominator form, for a nonzero level or an infinite
quotient. The product runs over the distinct prime factors of the level. Both sides vanish
when `A ⧸ I` is infinite. -/
theorem GL2K1.index_mul_prod_absNorm_sq (hI : I ≠ 0 ∨ Infinite (A ⧸ I)) :
    (GL2K1 I).index * ∏ P ∈ (factors I).toFinset, absNorm P ^ 2 =
      absNorm I ^ 2 * ∏ P ∈ (factors I).toFinset, (absNorm P ^ 2 - 1) := by
  rcases finite_or_infinite (A ⧸ I) with hfin | hinf
  · have hne := hI.resolve_right (fun h ↦ h.not_finite hfin)
    exact (level_indices_mul_prod_absNorm I hne).2
  · have : Infinite A := Infinite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    simp [GL2K1.index_eq_zero_of_infinite, absNorm_eq_natCard]

open Classical in
/-- **The index of `K₀(I)`** in cleared-denominator form, for a nonzero level or an infinite
quotient. The product runs over the distinct prime factors of the level. Both sides vanish
when `A ⧸ I` is infinite. See
`TauCeti.GL2K0.index_eq_absNorm_mul_prod` for the semifield form with factors `1 + 1/N(P)`. -/
theorem GL2K0.index_mul_prod_absNorm (hI : I ≠ 0 ∨ Infinite (A ⧸ I)) :
    (GL2K0 I).index * ∏ P ∈ (factors I).toFinset, absNorm P =
      absNorm I * ∏ P ∈ (factors I).toFinset, (absNorm P + 1) := by
  rcases finite_or_infinite (A ⧸ I) with hfin | hinf
  · have hne := hI.resolve_right (fun h ↦ h.not_finite hfin)
    exact (level_indices_mul_prod_absNorm I hne).1
  · have : Infinite A := Infinite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    simp [GL2K0.index_eq_zero_of_infinite, absNorm_eq_natCard]

open Classical in
private theorem eq_prod_absNorm_pow_sub_one_mul [Finite (A ⧸ I)] (hI : I ≠ 0)
    (d x : ℕ) (f : Ideal A → ℕ)
    (hx : x * (∏ P ∈ (factors I).toFinset, absNorm P ^ d) =
      absNorm I ^ d * ∏ P ∈ (factors I).toFinset, f P) :
    x = ∏ P ∈ (factors I).toFinset, (absNorm P ^ ((factors I).count P - 1)) ^ d * f P := by
  have hN : absNorm I ≠ 0 := by
    simpa only [Ideal.absNorm_of_ne_bot (by simpa using hI), Submodule.cardQuot_apply] using
      (Nat.card_pos (α := A ⧸ I)).ne'
  refine Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun P hP ↦ pow_pos
    (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hN
      (map_dvd absNorm (dvd_of_mem_factors (Multiset.mem_toFinset.mp hP))))) d) ?_
  have hnorm : ∏ P ∈ (factors I).toFinset, absNorm P ^ (factors I).count P = absNorm I := by
    rw [← Finset.prod_multiset_map_count, ← map_multiset_prod,
      associated_iff_eq.mp (factors_prod hI)]
  calc
    _ = absNorm I ^ d * ∏ P ∈ (factors I).toFinset, f P := hx
    _ = (∏ P ∈ (factors I).toFinset, (absNorm P ^ ((factors I).count P - 1) * absNorm P) ^ d) *
        ∏ P ∈ (factors I).toFinset, f P := by
      rw [← hnorm, ← Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      rw [pow_sub_one_mul (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)).ne']
    _ = _ := by
      simp only [mul_pow, Finset.prod_mul_distrib]
      ring

open Classical in
/-- Integral form of the `K₀` level index. A prime power `Pᵉ` exactly dividing the level
contributes `N(P)^(e-1) (N(P)+1)`. At the unit ideal the product is empty. -/
theorem GL2K0.index_eq_prod_absNorm_pow_mul [Finite (A ⧸ I)] (hI : I ≠ 0) :
    (GL2K0 I).index = ∏ P ∈ (factors I).toFinset,
      absNorm P ^ ((factors I).count P - 1) * (absNorm P + 1) := by
  simpa only [pow_one] using eq_prod_absNorm_pow_sub_one_mul I hI 1 _ (fun P ↦ absNorm P + 1)
    (by simpa only [pow_one] using (level_indices_mul_prod_absNorm I hI).1)

open Classical in
/-- Integral form of the `K₁` level index. A prime power `Pᵉ` exactly dividing the level
contributes `N(P)^(2e-2) (N(P)^2-1)`. At the unit ideal the product is empty. -/
theorem GL2K1.index_eq_prod_absNorm_pow_mul [Finite (A ⧸ I)] (hI : I ≠ 0) :
    (GL2K1 I).index = ∏ P ∈ (factors I).toFinset,
      (absNorm P ^ ((factors I).count P - 1)) ^ 2 * (absNorm P ^ 2 - 1) :=
  eq_prod_absNorm_pow_sub_one_mul I hI 2 _ _ (level_indices_mul_prod_absNorm I hI).2

open Classical in
/-- The index of `Γ₀(I)` is the norm of its level times `∏_{P ∣ I} (1 + 1/N(P))`, where the
product runs over the distinct prime ideal divisors of `I`. Both sides are zero for an infinite
quotient, including the zero ideal of an infinite Dedekind domain. -/
theorem GL2K0.index_eq_absNorm_mul_prod {F : Type*} [Semifield F] [CharZero F]
    (hI : I ≠ 0 ∨ Infinite (A ⧸ I)) :
    ((GL2K0 I).index : F) =
      Ideal.absNorm I * ∏ P ∈ (factors I).toFinset, (1 + (Ideal.absNorm P : F)⁻¹) := by
  rcases finite_or_infinite (A ⧸ I) with hfin | hinf
  swap
  · have : Infinite A := Infinite.of_surjective _ (Ideal.Quotient.mk_surjective (I := I))
    simp [GL2K0.index_eq_zero_of_infinite, Ideal.absNorm_eq_natCard]
  have hne := hI.resolve_right (fun h ↦ h.not_finite hfin)
  -- The level is nonzero in this branch, which suffices to compute its norm over any A.
  have hN : absNorm I ≠ 0 := by
    simpa only [Ideal.absNorm_of_ne_bot (by simpa using hne), Submodule.cardQuot_apply] using
      (Nat.card_pos (α := A ⧸ I)).ne'
  have hNP (P) (hP : P ∈ (factors I).toFinset) : (absNorm P : F) ≠ 0 := Nat.cast_ne_zero.mpr
    (ne_zero_of_dvd_ne_zero hN (map_dvd absNorm (dvd_of_mem_factors (Multiset.mem_toFinset.mp hP))))
  have hfactor (P) (hP : P ∈ (factors I).toFinset) :
      (1 + (absNorm P : F)⁻¹) * absNorm P = (absNorm P + 1 : ℕ) := by
    rw [add_mul, one_mul, inv_mul_cancel₀ (hNP P hP), Nat.cast_add, Nat.cast_one]
  refine mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr hNP) ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, Finset.prod_congr rfl hfactor]
  exact_mod_cast GL2K0.index_mul_prod_absNorm I hI

end TauCeti
