/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
public import TauCeti.NumberTheory.QuadraticOrder.ComplexEmbedding
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.ComplexEmbedding
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Norm.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Quadratic.Prime.Decomposition

/-!
# Split-prime elements of prime-power norm in imaginary quadratic orders

For a prime `d ≡ 3 (mod 4)` and a prime `p` splitting in `K = ℚ(√-d)` (`legendreSym d p = 1`),
constructs `α ∈ TauCeti.QuadraticOrder.complexOrder (-d)` with `α * conj α = p ^ h` (`h ≠ 0`)
and `v (conj α) = 1` for any valuation `v : Valuation ℂ Γ₀` with `v p < 1`
(`TauCeti.ComplexMultiplication.exists_mul_conj_eq_pow_of_valuation`), plus the ultrametric
`ℚ_[p]`-algebra corollary (`TauCeti.ComplexMultiplication.exists_mul_conj_eq_pow`).

## Provenance

Adapted and generalized from `New.QuadField.star_ne_of_chiK_eq_one` and
`New.exists_mul_conj_eq_pow` in `grh/src/Lib/CM/FormalGroup/PrimeNotation.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to any prime `d ≡ 3 (mod 4)` with `legendreSym d p = 1` and any valuation
`Valuation ℂ Γ₀`.
-/

public section

open NumberField Polynomial QuadraticAlgebra

namespace TauCeti.ComplexMultiplication

private theorem map_conj_span_halfGen {D r : ℤ} {p : ℕ} [Fact (¬ IsSquare D)] (hD4 : D % 4 = 1) :
    let hmin := minpoly_integralSqrt_omega (d := D)
    let hgen := adjoin_integralSqrt_omega (d := D)
    (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), halfGen hmin hD4 - r}).map
      (ringOfIntegersQuadraticConj hmin hgen) =
      Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)), halfGen hmin hD4 - (1 - r : ℤ)} := by
  intro hmin hgen
  have hη : ringOfIntegersQuadraticConj hmin hgen (halfGen hmin hD4) = 1 - halfGen hmin hD4 := by
    apply RingOfIntegers.ext
    have h2 := congrArg (quadraticConj hmin hgen) (coe_halfGen hmin hD4)
    simp only [map_div₀, map_add, map_one, map_ofNat, quadraticConj_gen] at h2
    rw [coe_ringOfIntegersQuadraticConj, h2,
      show ((1 - halfGen hmin hD4 : 𝓞 _) : QuadraticAlgebra ℚ (D : ℚ) 0) =
        1 - (halfGen hmin hD4 : QuadraticAlgebra ℚ (D : ℚ) 0) from map_sub (algebraMap _ _) 1 _,
      coe_halfGen]; ring
  rw [Ideal.map_span, Set.image_pair, map_natCast, map_sub, map_intCast, hη]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_) <;> rintro _ (rfl | rfl)
  · exact Ideal.subset_span (Or.inl rfl)
  · rw [show (1 : _) - halfGen hmin hD4 - r = -(halfGen hmin hD4 - (1 - r : ℤ)) by
      push_cast; ring]; exact neg_mem (Ideal.subset_span (Or.inr rfl))
  · exact Ideal.subset_span (Or.inl rfl)
  · rw [show halfGen hmin hD4 - (1 - r : ℤ) = -(1 - halfGen hmin hD4 - r) by push_cast; ring]
    exact neg_mem (Ideal.subset_span (Or.inr rfl))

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
  let 𝔭' : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), halfGen hmin hD4 - (1 - r : ℤ)}
  have h𝔭_ne : 𝔭 ≠ 𝔭' := by
    dsimp only [𝔭']
    rw [h𝔭_eq, ne_eq, span_natCast_halfGen_sub_eq_span_natCast_halfGen_sub_iff hsf hD4 hr,
      discr_eq_of_mod_four_eq_one hsf hD4, hD, dvd_neg, Int.natCast_dvd_natCast,
      Nat.prime_dvd_prime_iff_eq hp_p hd_p]
    rintro rfl; have h0 := (legendreSym.eq_zero_iff p p).mpr (by simp); simp [h0] at hp
  have hne0 : 𝔭 ≠ 0 := fun h0 ↦ hp_p.ne_zero (by simpa [h0] using h𝔭_norm.symm)
  let c : ClassGroup (𝓞 K) := ClassGroup.mk0 ⟨𝔭, mem_nonZeroDivisors_of_ne_zero hne0⟩
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 K, 𝔭 ^ orderOf c = Ideal.span {a} := by
    have h1 : ClassGroup.mk0 (⟨𝔭, mem_nonZeroDivisors_of_ne_zero hne0⟩ ^ orderOf c) = 1 := by
      rw [map_pow]; exact pow_orderOf_eq_one c
    obtain ⟨a, ha⟩ := (Submodule.isPrincipal_iff _).mp ((ClassGroup.mk0_eq_one_iff _).mp h1)
    exact ⟨a, by simpa [SubmonoidClass.mk_pow, Ideal.submodule_span_eq] using ha⟩
  refine ⟨orderOf c, a, (orderOf_pos c).ne', ha, h𝔭_norm, fun hmem ↦ ?_⟩
  have hle' : 𝔭' ^ orderOf c ≤ 𝔭 := by
    dsimp only [𝔭']
    rw [← map_conj_span_halfGen hD4, ← h𝔭_eq, ← Ideal.map_pow, ha, Ideal.map_span,
      Set.image_singleton]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  exact h𝔭_ne (((isMaximal_span_natCast_halfGen_sub hsf hD4 (r := 1 - r) (by
    have : (1 - r) ^ 2 - (1 - r) - (D - 1) / 4 = r ^ 2 - r - (D - 1) / 4 := by ring
    rwa [this])).eq_of_le h𝔭.ne_top (h𝔭.le_of_pow_le hle')).symm)

/-- At a split prime `p` (`legendreSym d p = 1`) for a prime `d ≡ 3 (mod 4)` and any valuation
`v : Valuation ℂ Γ₀` with `v p < 1`, there exist `h ≠ 0` and `α` in the embedded maximal order
`complexOrder (-d)` such that `α * conj α = p ^ h` and `v (conj α) = 1`. -/
theorem exists_mul_conj_eq_pow_of_valuation {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd : d % 4 = 3) (hp : legendreSym d p = 1) {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀) (hvp : v p < 1) :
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
  let 𝔭 : Ideal (𝓞 K) := (IsLocalRing.maximalIdeal v.valuationSubring).comap φO
  have : 𝔭.IsPrime := Ideal.IsPrime.comap φO
  have h𝔭_mem {x : 𝓞 K} : x ∈ 𝔭 ↔ v (φₐ x) < 1 := v.mem_maximalIdeal_iff
  obtain ⟨h, a, hh, ha, h𝔭_norm, hσa⟩ :=
    exists_pow_span_of_split (D := D) rfl hd hp 𝔭 (h𝔭_mem.mpr (by
      change v (φₐ ((p : 𝓞 K) : K)) < 1; simpa using hvp))
  let σ := ringOfIntegersQuadraticConj hmin hgen
  have hstar : (starRingEnd ℂ) (φₐ a) = φₐ (σ a) := by
    have hconj := (ComplexEmbedding.isConj_quadraticConj_iff φₐ.toRingHom hmin hgen).mpr (by omega)
    dsimp only [σ]; rw [coe_ringOfIntegersQuadraticConj]; exact RingHom.congr_fun hconj (a : K)
  refine ⟨h, φₐ a, hh, ?_, ?_,
    le_antisymm (hstar ▸ (φO (σ a)).property) (not_lt.mp (hstar ▸ mt h𝔭_mem.mpr hσa))⟩
  · have hD0 : NumberField.discr K ≤ 0 := by rw [discr_eq_of_mod_four_eq_one hsf hD4]; omega
    have hmem := TauCeti.QuadraticOrder.map_toSubalgebra_intAddMulOrder_eq_complexOrder
      (finrank_rat_eq_two hmin hgen) hD0 1 φₐ.toRingHom
    have ha_mem : φₐ a ∈ (TauCeti.GlobalNumberFields.intAddMulOrder K 1).toSubalgebra.map
        φₐ.toRingHom.toIntAlgHom := ⟨(a : K), by
      simp only [GlobalNumberFields.NumberFieldOrder.intAddMulOrder_one,
        GlobalNumberFields.maximalNumberFieldOrder_toSubalgebra, Subalgebra.coe_toSubsemiring,
        SetLike.mem_coe]
      exact a.isIntegral_coe, rfl⟩
    rw [hmem] at ha_mem; convert ha_mem using 2
    simpa [D] using (discr_eq_of_mod_four_eq_one hsf hD4).symm
  · rw [hstar, ← map_mul, ← map_mul, ← algebraMap_norm_eq_mul_ringOfIntegersQuadraticConj hmin hgen,
      φₐ.commutes, eq_ratCast]
    have h0 : (0 : ℤ) ≤ Algebra.norm ℤ a := by
      have hnn : 0 ≤ Algebra.norm ℚ (a : K) := by
        rcases eq_or_ne (a : K) 0 with h0 | ha0
        · rw [h0, Algebra.norm_zero]
        · exact (norm_pos_of_radicand_neg hmin hgen (by omega) ha0).le
      exact_mod_cast (Algebra.coe_norm_int a) ▸ hnn
    have habs : (Algebra.norm ℚ (a : K) : ℂ) = ((Ideal.span {a}).absNorm : ℂ) := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int a]
      simpa only [Rat.cast_intCast, Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg h0).symm
    rw [habs, ← ha, map_pow, h𝔭_norm, Nat.cast_pow]

/-- At a split prime `p` (`legendreSym d p = 1`) for a prime `d ≡ 3 (mod 4)` and any ring
homomorphism `ι : ℂ →+* K` into an ultrametric normed `ℚ_[p]`-algebra `K` (such as `ℂ_[p]`),
there exist `h ≠ 0` and `α` in the embedded maximal order `complexOrder (-d)` such that
`α * conj α = p ^ h` and `‖ι (conj α)‖ = 1`. -/
theorem exists_mul_conj_eq_pow {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd : d % 4 = 3) (hp : legendreSym d p = 1) {K : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] (ι : ℂ →+* K) :
    ∃ (h : ℕ) (α : ℂ), h ≠ 0 ∧
      α ∈ TauCeti.QuadraticOrder.complexOrder (-d)
        (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg d)) (Or.inr (by omega)) ∧
      α * (starRingEnd ℂ) α = (p : ℂ) ^ h ∧ ‖ι ((starRingEnd ℂ) α)‖ = 1 := by
  have hvp : (NormedField.valuation (K := K)).comap ι p < 1 := by
    have hp_lt : ‖(p : K)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    simpa only [Valuation.comap_apply, map_natCast, NormedField.valuation_apply,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one] using hp_lt
  obtain ⟨h, α, hh, hα, hmul, hunit⟩ :=
    exists_mul_conj_eq_pow_of_valuation hd hp ((NormedField.valuation (K := K)).comap ι) hvp
  exact ⟨h, α, hh, hα, hmul, by
    simpa only [Valuation.comap_apply, NormedField.valuation_apply, coe_nnNorm, NNReal.coe_one]
      using congrArg NNReal.toReal hunit⟩

end TauCeti.ComplexMultiplication
