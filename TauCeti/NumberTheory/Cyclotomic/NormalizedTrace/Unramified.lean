/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.NormalizedTrace.Basic
public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Cyclotomic.Irreducible
public import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
public import TauCeti.NumberTheory.Padics.NormedAlgebra
public import TauCeti.RingTheory.RootsOfUnity.Ultrametric
public import Mathlib.FieldTheory.NormalizedTrace
public import Mathlib.Topology.Algebra.Valued.NormedValued
import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.Analysis.Normed.Group.Ultra
public import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.FieldTheory.Minpoly
import TauCeti.FieldTheory.Trace
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Cyclotomic normalized traces over a base with uniformizer `p`

Let `K` be a characteristic-zero ultrametric field whose norm defines a rank-one discrete
valuation with uniformizer `p`. The `p`-power cyclotomic polynomials over `K` are irreducible
and the absolute cyclotomic character is surjective. For any algebraic normed extension `L`
containing the roots of unity of `p`-power order, the normalized trace to `K` is bounded by
`‖p‖⁻¹` on `K(μ_{p^∞})`.

When `K` is complete and `L/K` normal, write `K_n = K(μ_{p^(n+1)})`. A primitive root `ζ`
at level `n+1` has minimal polynomial `X^p - ζ^p` over `K_n`. The normalized trace to `K_n`
of `(ζ - 1)^j` for `j < p` equals `(-1)^j`. The terms in the relative expansion of an element
of `K_{n+1}` in powers of `ζ - 1` have distinct norms, so the trace loses at most the factor
`‖p‖^(-1/p^(n+1))`. Composing the traces yields the uniform bound
`‖p‖^(-1/(p^n*(p-1)))` on the entire tower. No hypothesis on the cardinality of the
residue field is required.

## Main results

* `TauCeti.minpoly_primitiveRoot_succ_of_isUniformizer`
* `TauCeti.norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer`
* `TauCeti.norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer`
* `TauCeti.norm_normalizedTrace_adjoin_pow_eq_one_le_of_isUniformizer`
* `TauCeti.exists_cyclotomicTower_normalizedTraceCompletion_of_isUniformizer`: bounded
  retraction on the completion of the tower over the complete base

The corresponding estimates over `ℚ_p` in
`TauCeti.NumberTheory.Cyclotomic.PadicTower.NormalizedTrace.Level` are instances of these
results. The intrinsic bound also supplies the existing generic completed normalized-trace
construction over a complete base with uniformizer p.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.1.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.1.

The argument for the normalized trace to K through an expansion in powers of `ζ - 1`
generalizes the prior Qp argument in `Padics/AlgebraicClosure/NormalizedTrace.lean`, adapted
from `New.Period.exists_norm_normalizedTrace_le` in `src/Lib/PadicHodge/TateSen.lean` of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

open Polynomial Algebra IntermediateField
open scoped NNReal

public section

namespace TauCeti

section Normed

variable (p : ℕ) [Fact p.Prime] (K L : Type*) [NormedField K] [NormedField L]
  [IsUltrametricDist K] [IsUltrametricDist L] [NormedAlgebra K L] [CharZero K]
  [(NormedField.valuation (K := K)).IsRankOneDiscrete]

local notation "v" => (NormedField.valuation (K := K))

variable (hp : (NormedField.valuation (K := K)).IsUniformizer (p : K))
include hp

omit hp [IsUltrametricDist K] [(NormedField.valuation (K := K)).IsRankOneDiscrete] in
private theorem norm_p_pos : 0 < ‖(p : K)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private theorem one_lt_inv_norm_p_of_isUniformizer : 1 < ‖(p : K)‖⁻¹ :=
  (one_lt_inv₀ (norm_p_pos p K)).mpr (norm_lt_one_of_isUniformizer hp)

section Algebraic

variable [Algebra.IsAlgebraic K L]

omit [IsUltrametricDist L] in
/-- The normalized trace of a p-power root of unity to an unramified base has norm at most one. -/
theorem norm_normalizedTrace_le_one_of_pow_eq_one_of_isUniformizer {ζ : L} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) : ‖normalizedTrace K L ζ‖ ≤ 1 := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hζ)
  have hprim : IsPrimitiveRoot ζ (p ^ k) := hk ▸ IsPrimitiveRoot.orderOf ζ
  rcases k with _ | m
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hprim
    subst hprim
    have h1 : normalizedTrace K L 1 = 1 := by
      simpa using normalizedTrace_algebraMap_apply K K L 1
    simp [h1]
  rw [normalizedTrace_minpoly, ← hprim.minpoly_eq_cyclotomic_of_irreducible
    (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp _), nextCoeff_cyclotomic_prime_pow p,
    natDegree_cyclotomic, Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  split_ifs with hm
  · subst hm
    have hcop : p.Coprime (p - 1) :=
      (Nat.coprime_self_sub_right (Fact.out : p.Prime).one_le).mpr (Nat.coprime_one_right _)
    simp [IsUltrametricDist.norm_natCast_eq_one_of_coprime
      (norm_lt_one_of_isUniformizer hp) hcop]
  · simp

omit [IsUltrametricDist L] in
/-- The normalized traces of powers of the difference from one of a p-power root of unity
are bounded by one over an unramified base. -/
theorem norm_normalizedTrace_sub_one_pow_le_one_of_isUniformizer {ζ : L} {n : ℕ}
    (hζ : ζ ^ p ^ n = 1) (i : ℕ) : ‖normalizedTrace K L ((ζ - 1) ^ i)‖ ≤ 1 := by
  rw [sub_pow, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
  have hj : (ζ ^ j) ^ p ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have h_eq : (-1) ^ (j + i) * ζ ^ j * 1 ^ (i - j) * (i.choose j : L) =
      ((((-1) ^ (j + i) * i.choose j : ℤ) : K) • ζ ^ j) := by
    rw [Algebra.smul_def]; push_cast; ring
  rw [h_eq, map_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans
    (norm_normalizedTrace_le_one_of_pow_eq_one_of_isUniformizer p K L hp hj)

omit [IsUltrametricDist L] [Algebra.IsAlgebraic K L] in
/-- The powers of ζ - 1 up to the cyclotomic degree span the field generated by ζ. -/
private theorem exists_sum_smul_sub_one_pow_eq {n : ℕ} {ζ z : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    (hz : z ∈ IntermediateField.adjoin K {y : L | y ^ p ^ (n + 1) = 1}) :
    ∃ a : ℕ → K, ∑ i ∈ Finset.range (p ^ (n + 1)).totient, a i • (ζ - 1) ^ i = z := by
  classical
  have hζmem : ζ ∈ K⟮ζ - 1⟯ := by
    simpa using add_mem (mem_adjoin_simple_self K (ζ - 1)) (one_mem K⟮ζ - 1⟯)
  have h_mem : z ∈ K⟮ζ - 1⟯ := by
    rw [adjoin_pow_eq_one_eq_adjoin_primitiveRoot K L hζ] at hz
    exact (adjoin_simple_le_iff.mpr hζmem) hz
  have hroot : aeval (ζ - 1 + 1) (cyclotomic (p ^ (n + 1)) K) = 0 := by
    rw [sub_add_cancel, hζ.minpoly_eq_cyclotomic_of_irreducible
      (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp _)]
    exact minpoly.aeval K ζ
  simpa only [natDegree_cyclotomic] using
    TauCeti.Algebra.exists_sum_smul_pow_eq_of_mem_adjoin_of_monic_aeval_add_one
      (cyclotomic.monic _ K) hroot h_mem

omit [IsUltrametricDist L] [Algebra.IsAlgebraic K L] in
/-- The extension generated by a primitive p-power root has full cyclotomic degree. -/
theorem finrank_adjoin_primitiveRoot_of_isUniformizer {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    Module.finrank K K⟮ζ⟯ = (p ^ (n + 1)).totient :=
  finrank_adjoin_primitiveRoot_of_irreducible p K L
    (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp) hζ

omit [IsUltrametricDist L] [Algebra.IsAlgebraic K L] in
/-- The next primitive root has minimal polynomial X^p minus its p-th power. -/
theorem minpoly_primitiveRoot_succ_of_isUniformizer {n : ℕ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) :
    minpoly K⟮ζ ^ p⟯ ζ =
      X ^ p - C (⟨ζ ^ p, mem_adjoin_simple_self K (ζ ^ p)⟩ : K⟮ζ ^ p⟯) :=
  minpoly_primitiveRoot_succ_of_irreducible p K L
    (irreducible_cyclotomic_prime_pow_of_isUniformizer p v hp) hζ

end Algebraic

section Normal

variable [Normal K L]

omit [IsUltrametricDist L] in
/-- The relative normalized trace kills the strictly positive powers below p of a primitive
root at the next cyclotomic level. -/
theorem normalizedTrace_primitiveRoot_succ_pow_eq_zero_of_isUniformizer
    {n k : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (hk0 : 0 < k) (hkp : k < p) :
    normalizedTrace K⟮ζ ^ p⟯ L (ζ ^ k) = 0 := by
  let E := K⟮ζ ^ p⟯
  let μ : E := ⟨ζ ^ p, mem_adjoin_simple_self K (ζ ^ p)⟩
  have hμ : IsPrimitiveRoot μ (p ^ (n + 1)) := by
    apply IsPrimitiveRoot.of_map_of_injective (f := algebraMap E L) _ (algebraMap E L).injective
    exact hζ.pow_prime_of_succ
  let ξ : E := μ ^ p ^ n
  have hξ : IsPrimitiveRoot ξ p :=
    hμ.pow (pow_pos (Fact.out : p.Prime).pos _) (by ring)
  obtain ⟨τ, hτ⟩ : ∃ τ : L ≃ₐ[E] L, τ ζ = ζ * ξ := minpoly.exists_algEquiv_of_root'
    (Algebra.IsAlgebraic.isAlgebraic ζ) (by
      rw [minpoly_primitiveRoot_succ_of_isUniformizer p K L hp hζ]
      simp [E, mul_pow, ← SubmonoidClass.coe_pow, hξ.pow_eq_one])
  have h := normalizedTrace_map E L (τ : L →ₐ[E] L) (ζ ^ k)
  rw [AlgEquiv.coe_toAlgHom, map_pow, hτ, mul_pow, mul_comm (ζ ^ k),
    show ((ξ : L) ^ k) = algebraMap E L (ξ ^ k) by simp, ← Algebra.smul_def, map_smul,
    smul_eq_mul] at h
  have hne : ξ ^ k ≠ 1 := hξ.pow_ne_one_of_pos_of_lt hk0.ne' hkp
  have : (ξ ^ k - 1) * normalizedTrace E L (ζ ^ k) = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

omit [IsUltrametricDist L] in
/-- The relative normalized trace of the j-th power of ζ − 1 is (−1)^j for j < p. -/
theorem normalizedTrace_primitiveRoot_succ_sub_one_pow_of_isUniformizer
    {n j : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) (hj : j < p) :
    normalizedTrace K⟮ζ ^ p⟯ L ((ζ - 1) ^ j) = (-1) ^ j := by
  let E := K⟮ζ ^ p⟯
  have hdeg : ((X - C (1 : E)) ^ j).natDegree < p := by
    rwa [natDegree_pow, natDegree_X_sub_C, mul_one]
  have h := aeval_eq_sum_range' hdeg ζ
  rw [map_pow, map_sub, aeval_X, aeval_C, map_one] at h
  rw [h, map_sum, Finset.sum_eq_single 0 (fun i hi hi0 ↦ by
      rw [map_smul, normalizedTrace_primitiveRoot_succ_pow_eq_zero_of_isUniformizer p K L hp hζ
        (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi), smul_zero])
    (fun h ↦ absurd (Finset.mem_range.mpr (Fact.out : p.Prime).pos) h)]
  rw [pow_zero, map_smul, ← map_one (algebraMap E L), normalizedTrace_algebraMap_apply_eq_self,
    smul_eq_mul, mul_one, coeff_zero_eq_eval_zero]
  simp

omit hp [IsUltrametricDist K] [IsUltrametricDist L] [CharZero K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete] [Normal K L] in
/-- The powers of ζ − 1 below p span the next cyclotomic level over the preceding one. -/
private theorem exists_sum_smul_primitiveRoot_succ_sub_one_pow {ζ x : L} (hx : x ∈ K⟮ζ⟯) :
    ∃ b : ℕ → K⟮ζ ^ p⟯, ∑ i ∈ Finset.range p, b i • (ζ - 1) ^ i = x := by
  classical
  let E := K⟮ζ ^ p⟯
  let μ : E := ⟨ζ ^ p, mem_adjoin_simple_self K (ζ ^ p)⟩
  have hζmem : ζ ∈ E⟮ζ - 1⟯ := by
    simpa using add_mem (mem_adjoin_simple_self E (ζ - 1)) (one_mem E⟮ζ - 1⟯)
  have h_mem : x ∈ E⟮ζ - 1⟯ :=
    (adjoin_simple_le_iff.mpr (show ζ ∈ (E⟮ζ - 1⟯).restrictScalars K from hζmem)) hx
  have hroot : aeval (ζ - 1 + 1) (X ^ p - C μ) = 0 := by simp [μ, E]
  simpa only [natDegree_X_pow_sub_C] using
    TauCeti.Algebra.exists_sum_smul_pow_eq_of_mem_adjoin_of_monic_aeval_add_one
      (monic_X_pow_sub_C μ (Fact.out : p.Prime).ne_zero) hroot h_mem

variable [CompleteSpace K]

private theorem pairwise_norm_primitiveRoot_succ_smul_pow_ne
    {n : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2)))
    (b : ℕ → K⟮ζ ^ p⟯) (s : Finset ℕ) (hs : ∀ i ∈ s, i < p ∧ b i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i • (ζ - 1) ^ i‖ ≠ ‖b j • (ζ - 1) ^ j‖ := by
  let E := K⟮ζ ^ p⟯
  let c := ‖(p : K)‖⁻¹
  have hc : 1 < c := one_lt_inv_norm_p_of_isUniformizer p K hp
  have hμ : IsPrimitiveRoot (ζ ^ p) (p ^ (n + 1)) :=
    hζ.pow_prime_of_succ
  have he : Module.finrank K E = p ^ n * (p - 1) := by
    rw [finrank_adjoin_primitiveRoot_of_isUniformizer p K L hp hμ,
      Nat.totient_prime_pow_succ (Fact.out : p.Prime)]
  have hπde : ‖ζ - 1‖ ^ (Module.finrank K E * p) = c⁻¹ := by
    rw [he, show p ^ n * (p - 1) * p = p ^ (n + 1) * (p - 1) by ring,
      ← Nat.totient_prime_pow_succ (Fact.out : p.Prime), hζ.norm'_sub_one_pow_totient_prime_pow,
      ← map_natCast (algebraMap K L), norm_algebraMap']
    exact (inv_inv _).symm
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (ζ ^ p))
  have hmap (z : E) : ‖algebraMap E L z‖ = ‖z‖ := by
    rw [IntermediateField.algebraMap_apply, AddSubgroupClass.coe_norm]
  refine pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow hmap hc hπde fun j hj ↦ ?_
  obtain ⟨k, hk⟩ := exists_norm_pow_finrank_eq_zpow_of_isUniformizer hp E (hs j hj).2
  refine ⟨(hs j hj).1, -k, ?_⟩
  simpa only [c, inv_zpow', neg_neg] using hk

/-- The normalized trace between consecutive levels of the cyclotomic tower loses at most
the inverse norm of p to the power 1 / p^(n+1), over any complete base with uniformizer p. -/
theorem norm_normalizedTrace_primitiveRoot_succ_le_of_isUniformizer
    {n : ℕ} {ζ x : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 2))) (hx : x ∈ K⟮ζ⟯) :
    ‖normalizedTrace K⟮ζ ^ p⟯ L x‖ ≤ (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ (n + 1))⁻¹ * ‖x‖ := by
  classical
  let E := K⟮ζ ^ p⟯
  obtain ⟨b, rfl⟩ := exists_sum_smul_primitiveRoot_succ_sub_one_pow p K L hx
  let π := ζ - 1
  let c := ‖(p : K)‖⁻¹
  let C := c ^ ((p : ℝ) ^ (n + 1))⁻¹
  have hp1 := norm_lt_one_of_isUniformizer hp
  have hc : 1 < c := one_lt_inv_norm_p_of_isUniformizer p K hp
  have hC : 0 < C := Real.rpow_pos_of_pos (zero_lt_one.trans hc) _
  have hπe : ‖π‖ ^ (p ^ (n + 1) * (p - 1)) = ‖(p : K)‖ := by
    rw [← Nat.totient_prime_pow_succ (Fact.out : p.Prime), hζ.norm'_sub_one_pow_totient_prime_pow,
      ← map_natCast (algebraMap K L), norm_algebraMap']
  have hπC : ‖π‖ ^ (p - 1) * C = 1 := by
    have he : ‖π‖ ^ (p - 1) = C⁻¹ := by
      rw [← Real.pow_rpow_inv_natCast (pow_nonneg (norm_nonneg _) (p - 1))
        (pow_ne_zero (n + 1) (Fact.out : p.Prime).ne_zero), ← pow_mul, mul_comm (p - 1),
        hπe, Nat.cast_pow]
      simp only [C, c, Real.inv_rpow (norm_nonneg _), inv_inv]
    rw [he, inv_mul_cancel₀ hC.ne']
  have hπ1 : ‖π‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) (Nat.mul_ne_zero (pow_ne_zero _
      (Fact.out : p.Prime).ne_zero) (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt))).mp
      (hπe.trans_le hp1.le)
  rw [← Finset.sum_filter_ne_zero]
  refine IsUltrametricDist.norm_map_sum_le_mul_of_pairwise_ne
    (normalizedTrace E L).toAddMonoidHom _ _ hC.le ?_ ?_
  · refine pairwise_norm_primitiveRoot_succ_smul_pow_ne p K L hp hζ b _ fun j hj ↦ ?_
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp hj, fun h ↦ hj0 (by simp [h])⟩
  intro i hi
  have hip := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  -- The additive homomorphism in the sum estimate is the underlying normalized trace map.
  change ‖normalizedTrace K⟮ζ ^ p⟯ L (b i • (ζ - 1) ^ i)‖ ≤ C * ‖b i • π ^ i‖
  rw [map_smul, normalizedTrace_primitiveRoot_succ_sub_one_pow_of_isUniformizer p K L hp hζ hip,
    smul_eq_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
  calc ‖b i‖ = ‖b i‖ * ‖π‖ ^ (p - 1) * C := by rw [mul_assoc, hπC, mul_one]
    _ ≤ ‖b i • π ^ i‖ * C := by
        rw [Algebra.smul_def, norm_mul, norm_pow, IntermediateField.algebraMap_apply,
          AddSubgroupClass.coe_norm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hπ1 (Nat.le_sub_one_of_lt hip)) (norm_nonneg _))
          hC.le
    _ = _ := mul_comm _ C

variable [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

/-- The normalized trace from the roots of order p^(n+2) to the level of order p^(n+1)
has norm bounded by the inverse norm of p to the power 1 / p^(n+1). -/
theorem norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer
    (n : ℕ) {x : L} (hx : x ∈ IntermediateField.adjoin K {z : L | z ^ p ^ (n + 2) = 1}) :
    ‖normalizedTrace (IntermediateField.adjoin K {z : L | z ^ p ^ (n + 1) = 1}) L x‖ ≤
      (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ (n + 1))⁻¹ * ‖x‖ := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ (n + 2))
  have hμ : IsPrimitiveRoot (ζ ^ p) (p ^ (n + 1)) :=
    hζ.pow_prime_of_succ
  rw [adjoin_pow_eq_one_eq_adjoin_primitiveRoot K L hμ]
  rw [adjoin_pow_eq_one_eq_adjoin_primitiveRoot K L hζ] at hx
  exact norm_normalizedTrace_primitiveRoot_succ_le_of_isUniformizer p K L hp hζ hx

/-- The normalized traces from the cyclotomic tower to the level generated by the roots
of order p^(n+1) are uniformly bounded. The bound tends to one as n increases. -/
theorem norm_normalizedTrace_adjoin_pow_eq_one_le_of_isUniformizer (n : ℕ) {x : L}
    (hx : x ∈ cyclotomicTower p K L) :
    ‖normalizedTrace (IntermediateField.adjoin K {z : L | z ^ p ^ (n + 1) = 1}) L x‖ ≤
      (‖(p : K)‖⁻¹) ^ ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ * ‖x‖ := by
  let E (j : ℕ) := IntermediateField.adjoin K {z : L | z ^ p ^ (j + 1) = 1}
  let c := ‖(p : K)‖⁻¹
  have hp0 := norm_p_pos p K
  have hc : 1 < c := one_lt_inv_norm_p_of_isUniformizer p K hp
  have hmono : Monotone E := fun _ _ h ↦ monotone_adjoin_pow_eq_one p K L (Nat.succ_le_succ h)
  have hb (j : ℕ) {y : L} (hy : y ∈ E j) :
      ‖normalizedTrace (E j) L y‖ ≤ c ^ ((p : ℝ) ^ j * ((p : ℝ) - 1))⁻¹ * ‖y‖ := by
    rw [AddSubgroupClass.coe_norm _ (normalizedTrace (E j) L y),
      TauCeti.Algebra.normalizedTrace_eq_self_of_mem hy]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_rpow hc.le (by
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      positivity))
  suffices h : ∀ k j {y : L}, y ∈ E (j + k) →
      ‖normalizedTrace (E j) L y‖ ≤ c ^ ((p : ℝ) ^ j * ((p : ℝ) - 1))⁻¹ * ‖y‖ by
    obtain ⟨m, hm⟩ := mem_cyclotomicTower_iff.mp hx
    have hm' : x ∈ E m := monotone_adjoin_pow_eq_one p K L m.le_succ hm
    rcases le_or_gt m n with hmn | hmn
    · exact hb n (hmono hmn hm')
    · exact h (m - n) n (by rwa [Nat.add_sub_cancel' hmn.le])
  intro k
  induction k with
  | zero => exact fun j y hy ↦ hb j hy
  | succ k ih =>
    intro j y hy
    have hy' : y ∈ E (j + 1 + k) := by rwa [show j + 1 + k = j + (k + 1) by omega]
    rw [← TauCeti.Algebra.normalizedTrace_normalizedTrace_of_le (hmono j.le_succ) y]
    refine (norm_normalizedTrace_adjoin_pow_eq_one_succ_le_of_isUniformizer p K L hp j
      (SetLike.coe_mem _)).trans ?_
    rw [← AddSubgroupClass.coe_norm]
    calc _ ≤ c ^ ((p : ℝ) ^ (j + 1))⁻¹ *
          (c ^ ((p : ℝ) ^ (j + 1) * ((p : ℝ) - 1))⁻¹ * ‖y‖) := by
          gcongr
          exact ih (j + 1) hy'
      _ = _ := by
          rw [← mul_assoc, ← Real.rpow_add (zero_lt_one.trans hc), ← inv_pow_mul_sub_one_eq p]

end Normal

variable [Algebra.IsAlgebraic K L] [∀ n, HasEnoughRootsOfUnity L (p ^ n)]

/-- Tate's normalized trace bound on the cyclotomic tower over a discretely normed base
whose uniformizer is p. The bound is the inverse norm of p. -/
theorem norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer {z : L}
    (hz : z ∈ cyclotomicTower p K L) :
    ‖normalizedTrace K L z‖ ≤ ‖(p : K)‖⁻¹ * ‖z‖ := by
  classical
  obtain ⟨n, hn⟩ := mem_cyclotomicTower_iff.mp hz
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (p ^ (n + 1))
  obtain ⟨a, rfl⟩ := exists_sum_smul_sub_one_pow_eq p K L hp hζ
    (monotone_adjoin_pow_eq_one p K L n.le_succ hn)
  let e := (p ^ (n + 1)).totient
  let π := ζ - 1
  have hp0 := norm_p_pos p K
  have hp1 := norm_lt_one_of_isUniformizer hp
  have hπe : ‖π‖ ^ e = ‖(p : K)‖ := by
    simpa only [← map_natCast (algebraMap K L), norm_algebraMap'] using
      hζ.norm'_sub_one_pow_totient_prime_pow
  have hφ : 0 < e := Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hπ1 : ‖π‖ ≤ 1 :=
    (pow_le_one_iff_of_nonneg (norm_nonneg _) hφ.ne').mp (hπe.trans_le hp1.le)
  rw [← Finset.sum_filter_ne_zero]
  refine IsUltrametricDist.norm_map_sum_le_mul_of_pairwise_ne
    (normalizedTrace K L).toAddMonoidHom _ _ (by positivity) ?_ ?_
  · refine pairwise_norm_smul_pow_ne_of_isUniformizer hp hπe fun j hj ↦ ?_
    obtain ⟨hj, hj0⟩ := Finset.mem_filter.mp hj
    exact ⟨Finset.mem_range.mp hj, fun h ↦ hj0 (by simp [h])⟩
  intro i hi
  have hie : i ≤ e := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
  calc ‖normalizedTrace K L (a i • π ^ i)‖ ≤ ‖a i‖ := by
        rw [map_smul, norm_smul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (norm_normalizedTrace_sub_one_pow_le_one_of_isUniformizer p K L hp hζ.pow_eq_one i)
    _ = ‖(p : K)‖⁻¹ * (‖a i‖ * ‖π‖ ^ e) := by
        rw [hπe, mul_left_comm, inv_mul_cancel₀ hp0.ne', mul_one]
    _ ≤ ‖(p : K)‖⁻¹ * ‖a i • π ^ i‖ := by
        rw [norm_smul, norm_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg _) hπ1 hie) (norm_nonneg _)) (by positivity)

/-- The uniformizer-base trace bound on the algebraic cyclotomic tower itself. -/
theorem norm_normalizedTrace_cyclotomicTower_le_of_isUniformizer
    (x : cyclotomicTower p K L) :
    ‖normalizedTrace K (cyclotomicTower p K L) x‖ ≤ ‖(p : K)‖⁻¹ * ‖x‖ := by
  simpa [← Algebra.normalizedTrace_intermediateField K L x] using
    norm_normalizedTrace_le_of_mem_cyclotomicTower_of_isUniformizer p K L hp x.property

/-- The bottom-level normalized trace extends to a bounded retraction on the completion
of the cyclotomic tower over a complete base with uniformizer p. -/
theorem exists_cyclotomicTower_normalizedTraceCompletion_of_isUniformizer [CompleteSpace K] :
    ∃ R : UniformSpace.Completion (cyclotomicTower p K L) →L[K] K,
      (∀ x : cyclotomicTower p K L, R x = normalizedTrace K (cyclotomicTower p K L) x) ∧
      (∀ a : K, R (algebraMap K _ a) = a) ∧
      ∀ x, ‖R x‖ ≤ ‖(p : K)‖⁻¹ * ‖x‖ := by
  let F := cyclotomicTower p K L
  let h := norm_normalizedTrace_cyclotomicTower_le_of_isUniformizer p K L hp
  exact ⟨normalizedTraceCompletion K F _ h,
    normalizedTraceCompletion_coe K F _ h, normalizedTraceCompletion_algebraMap K F _ h,
    norm_normalizedTraceCompletion_apply_le K F _ h⟩

end Normed

end TauCeti
