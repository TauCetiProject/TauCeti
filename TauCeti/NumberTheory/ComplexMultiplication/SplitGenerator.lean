/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ComplexEmbedding
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Ideal
import TauCeti.NumberTheory.NumberField.Quadratic.Prime.Decomposition

/-!
# Split-prime elements of prime-power norm in imaginary quadratic orders

For a prime `d ≡ 3 (mod 4)` and a prime `p` splitting in `K = ℚ(√-d)` (`legendreSym d p = 1`),
constructs `α ∈ TauCeti.QuadraticOrder.complexOrder (-d)` with `α * conj α = p ^ h` (`h ≠ 0`)
and `v (conj α) = 1` for a given valuation `v : Valuation ℂ Γ₀`
(`TauCeti.ComplexMultiplication.exists_mul_conj_eq_pow_of_valuation`), plus the corollary
`‖ι (conj α)‖ = 1` for a ring homomorphism `ι` from `ℂ` to an ultrametric normed field such as
`ℂ_[p]` (`TauCeti.ComplexMultiplication.exists_mul_conj_eq_pow`).

## Provenance

Adapted and generalized from `New.QuadField.star_ne_of_chiK_eq_one` and
`New.exists_mul_conj_eq_pow` in `grh/src/Lib/CM/FormalGroup/PrimeNotation.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any prime `d ≡ 3 (mod 4)` with `legendreSym d p = 1`, any valuation
`Valuation ℂ Γ₀` and any ultrametric normed field in place of `ℂ_[p]`.
-/

public section

open NumberField Polynomial QuadraticAlgebra

namespace TauCeti.ComplexMultiplication

private theorem exists_pow_span_of_split {d p : ℕ} {D : ℤ} [Fact d.Prime] [Fact p.Prime]
    [Fact (¬ IsSquare D)] (hD : D = -(d : ℤ)) (hd : d % 4 = 3) (hp : legendreSym d p = 1)
    (𝔭 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) [h𝔭 : 𝔭.IsPrime]
    (hp_mem : (p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭) :
    ∃ (h : ℕ) (a : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), h ≠ 0 ∧
      𝔭 ^ h = Ideal.span {a} ∧ Ideal.absNorm 𝔭 = p ∧
      ringOfIntegersQuadraticConj (minpoly_integralSqrt_omega (d := D))
        (adjoin_integralSqrt_omega (d := D)) a ∉ 𝔭 := by
  have hd_p : d.Prime := Fact.out; have hp_p : p.Prime := Fact.out
  have hD4 : D % 4 = 1 := by omega
  have hsf : Squarefree D := hD ▸ (Nat.prime_iff_prime_int.mp hd_p).squarefree.neg
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hmin := minpoly_integralSqrt_omega (d := D); have hgen := adjoin_integralSqrt_omega (d := D)
  have h𝔭_norm : Ideal.absNorm 𝔭 = p := by
    have : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := ⟨(PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp hp_p).irreducible).eq_of_le
      (Ideal.comap_ne_top (algebraMap ℤ (𝓞 K)) h𝔭.ne_top)
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by simpa using hp_mem)))⟩
    have hsq : (QuadraticAlgebra.omega : K) ^ 2 = algebraMap ℤ K (-d) := by
      rw [sq, omega_mul_omega_eq_add, zero_smul, add_zero, Algebra.smul_def, mul_one]
      simp only [hD, Int.cast_neg, Int.cast_natCast, map_neg, map_natCast]
    rw [absNorm_eq_primeNorm (d := d) (p := p) hd hsq (by simpa using hgen) 𝔭,
      primeNorm_of_legendreSym_ne_neg_one (by rw [hp]; decide)]
  obtain ⟨r, hr, h𝔭_eq⟩ := (isPrime_and_natCast_mem_iff_of_mod_four_eq_one (p := p) hsf hD4).mp
    ⟨inferInstance, hp_mem⟩ |>.resolve_left fun ⟨hsp, _⟩ ↦ by
      have hsq : Ideal.absNorm 𝔭 = p ^ 2 := by
        rw [hsp, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_rat_eq_two hmin hgen]
      have := hp_p.one_lt; nlinarith
  let 𝔭' : Ideal (𝓞 K) :=
    Ideal.span {(p : 𝓞 K), halfGen minpoly_integralSqrt_omega hD4 - (1 - r : ℤ)}
  have h𝔭_ne : 𝔭 ≠ 𝔭' := by
    dsimp only [𝔭']
    rw [h𝔭_eq, ne_eq, span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff hsf hD4 hr,
      discr_eq_of_mod_four_eq_one hsf hD4, hD, dvd_neg, Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq hp_p hd_p]
    rintro rfl; have h0 := (legendreSym.eq_zero_iff p p).mpr (by simp); simp [h0] at hp
  obtain ⟨a, ha⟩ := (ClassGroup.isPrincipal_pow_card 𝔭).principal
  rw [Ideal.submodule_span_eq] at ha
  refine ⟨Nat.card (ClassGroup (𝓞 K)), a, Nat.card_pos.ne', ha, h𝔭_norm, fun hmem ↦ ?_⟩
  have hle' : 𝔭' ^ Nat.card (ClassGroup (𝓞 K)) ≤ 𝔭 := by
    dsimp only [𝔭']
    rw [← map_ringOfIntegersQuadraticConj_span_natCast_halfGen_sub hD4, ← h𝔭_eq, ← Ideal.map_pow,
      ha, Ideal.map_span, Set.image_singleton]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact h𝔭_ne ((isMaximal_span_natCast_halfGen_sub_one_sub hsf hD4 hr).eq_of_le h𝔭.ne_top
    (h𝔭.le_of_pow_le hle')).symm

/-- At a split prime `p` (`legendreSym d p = 1`) for a prime `d ≡ 3 (mod 4)` and any valuation
`v : Valuation ℂ Γ₀`, there exist `h ≠ 0` and `α` in the embedded maximal order
`complexOrder (-d)` such that `α * conj α = p ^ h` and `v (conj α) = 1`. -/
theorem exists_mul_conj_eq_pow_of_valuation {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd : d % 4 = 3) (hp : legendreSym d p = 1) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀) :
    ∃ (h : ℕ) (α : ℂ), h ≠ 0 ∧
      α ∈ TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) (Or.inr (by omega)) ∧
      α * (starRingEnd ℂ) α = (p : ℂ) ^ h ∧ v ((starRingEnd ℂ) α) = 1 := by
  let D : ℤ := -(d : ℤ); have hD4 : D % 4 = 1 := by omega
  have hsf : Squarefree D := (Nat.prime_iff_prime_int.mp Fact.out).squarefree.neg
  have : Fact (¬ IsSquare D) :=
    ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r, (Fact.out : d.Prime).two_le]⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let φₐ := complexEmbedding (a := (D : ℚ)) (by simp [D])
  have hmin := minpoly_integralSqrt_omega (d := D); have hgen := adjoin_integralSqrt_omega (d := D)
  let φO : 𝓞 K →+* v.valuationSubring := (φₐ.toRingHom.comp (algebraMap (𝓞 K) K)).codRestrict _
    fun x ↦ (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
      ((IsIntegral.map φₐ.toRingHom.toIntAlgHom x.property).tower_top)
  have hle {x : 𝓞 K} : v (φₐ x) ≤ 1 := (φO x).property
  have h𝔭_mem {x : 𝓞 K} : x ∈ (IsLocalRing.maximalIdeal v.valuationSubring).comap φO ↔
      v (φₐ x) < 1 := v.mem_maximalIdeal_iff
  have hp_top : Ideal.span {(p : 𝓞 K)} ≠ ⊤ := fun htop ↦ by
    have h1 := congrArg Ideal.absNorm htop
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top, RingOfIntegers.rank,
      finrank_rat_eq_two hmin hgen] at h1
    have := (Fact.out : p.Prime).one_lt; nlinarith
  -- If `v p < 1`, take the prime of `𝓞 K` below `v`; otherwise any prime above `p` will do.
  obtain ⟨𝔭, _, hp𝔭, hv𝔭⟩ : ∃ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime ∧ (p : 𝓞 K) ∈ 𝔭 ∧
      (v p < 1 → ∀ x ∉ 𝔭, v (φₐ x) = 1) := by
    by_cases hvp : v p < 1
    · exact ⟨_, Ideal.IsPrime.comap φO, h𝔭_mem.mpr (by simpa using hvp),
        fun _ x hx ↦ le_antisymm hle (not_lt.mp (mt h𝔭_mem.mpr hx))⟩
    · obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal _ hp_top
      exact ⟨M, hM.isPrime, hpM (Ideal.mem_span_singleton_self _), fun h ↦ absurd h hvp⟩
  obtain ⟨h, a, hh, ha, h𝔭_norm, hσa⟩ := exists_pow_span_of_split (D := D) rfl hd hp 𝔭 hp𝔭
  let σ := ringOfIntegersQuadraticConj hmin hgen
  have hstar : (starRingEnd ℂ) (φₐ a) = φₐ (σ a) := by
    have hconj := (ComplexEmbedding.isConj_quadraticConj_iff φₐ.toRingHom hmin hgen).mpr (by omega)
    dsimp only [σ]; rw [coe_ringOfIntegersQuadraticConj]; exact RingHom.congr_fun hconj (a : K)
  have hnorm : φₐ a * (starRingEnd ℂ) (φₐ a) = (p : ℂ) ^ h := by
    rw [hstar, ← map_mul, RingOfIntegers.coe_eq_algebraMap a,
      RingOfIntegers.coe_eq_algebraMap (σ a), ← map_mul,
      ← natCast_absNorm_span_singleton_eq_mul_ringOfIntegersQuadraticConj hmin hgen (by omega),
      ← ha, map_pow, h𝔭_norm]
    simp
  refine ⟨h, φₐ a, hh, ?_, hnorm, ?_⟩
  · have hD0 : NumberField.discr K ≤ 0 := by rw [discr_eq_of_mod_four_eq_one hsf hD4]; omega
    convert TauCeti.QuadraticOrder.apply_coe_mem_complexOrder (finrank_rat_eq_two hmin hgen) hD0
      φₐ.toRingHom a using 2
    simpa [D] using (discr_eq_of_mod_four_eq_one hsf hD4).symm
  · rw [hstar]
    rcases (show v p ≤ 1 by simpa using hle (x := p)).lt_or_eq with hvp | hvp
    · exact hv𝔭 hvp _ hσa
    -- If `v p = 1`, then `v α * v (conj α) = 1` with both factors at most `1`.
    · refine le_antisymm hle ?_
      calc 1 = v (φₐ a) * v (φₐ (σ a)) := by rw [← map_mul, ← hstar, hnorm, map_pow, hvp, one_pow]
        _ ≤ 1 * v (φₐ (σ a)) := mul_le_mul_left hle _
        _ = v (φₐ (σ a)) := one_mul _

/-- At a split prime `p` (`legendreSym d p = 1`) for a prime `d ≡ 3 (mod 4)` and any ring
homomorphism `ι : ℂ →+* K` into an ultrametric normed field `K` (such as `ℂ_[p]`), there exist
`h ≠ 0` and `α` in the embedded maximal order `complexOrder (-d)` such that `α * conj α = p ^ h`
and `‖ι (conj α)‖ = 1`. -/
theorem exists_mul_conj_eq_pow {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd : d % 4 = 3) (hp : legendreSym d p = 1) {K : Type*} [NormedField K]
    [IsUltrametricDist K] (ι : ℂ →+* K) :
    ∃ (h : ℕ) (α : ℂ), h ≠ 0 ∧
      α ∈ TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) (Or.inr (by omega)) ∧
      α * (starRingEnd ℂ) α = (p : ℂ) ^ h ∧ ‖ι ((starRingEnd ℂ) α)‖ = 1 := by
  obtain ⟨h, α, hh, hα, hmul, hunit⟩ :=
    exists_mul_conj_eq_pow_of_valuation hd hp ((NormedField.valuation (K := K)).comap ι)
  exact ⟨h, α, hh, hα, hmul, by
    simpa only [Valuation.comap_apply, NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one]
      using congrArg NNReal.toReal hunit⟩

end TauCeti.ComplexMultiplication
