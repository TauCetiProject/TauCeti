/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Valuation.Discrete.AddVal
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Norms in finite extensions of discretely normed fields

For a discretely normed field with uniformizer `ϖ`, the norms of its nonzero elements are
integer powers of `‖ϖ‖`. The degree-th power of the norm in a finite extension of a complete
base field has the same property. The results over `ℚ_p` are special cases.

Let `K` be a normed field extension of `ℚ_[p]` of finite degree `n`. The norm of `K` is the
spectral norm, so an element `x` whose minimal polynomial has degree `d` and constant coefficient
`a₀` satisfies `‖x‖ ^ d = ‖a₀‖`. Since `d` divides `n` and `‖a₀‖` is an integer power of `p`, the
`n`-th power of the norm of every nonzero element of `K` is an integer power of `p`. In particular,
any algebraic element `x` over `ℚ_[p]` with `‖x‖ < 1` satisfies `‖x‖ ^ d ≤ p⁻¹`.

In any normed field extension of `ℚ_[p]`, an element `π` with `‖π‖ ^ e = ‖p‖` behaves like a
uniformizer: the nonzero terms `aᵢ πⁱ`, `i < e`, have pairwise distinct norms. More generally, in
any normed field with `‖π‖ ^ (d * e) = c⁻¹` for some `c > 1`, the terms `bᵢ πⁱ`, `i < e`, have
pairwise distinct norms when every `‖bᵢ‖ ^ d` lies in `c ^ ℤ`; this applies to coefficients in a
subfield of degree `d` over `ℚ_[p]`, a relative expansion.

## Main results

* `TauCeti.norm_lt_one_of_isUniformizer` and `TauCeti.norm_eq_zpow_ord_of_isUniformizer`:
  the norm of a uniformizer is less than one and other norms are powers of it.
* `TauCeti.exists_norm_pow_finrank_eq_zpow_of_isUniformizer`: finite-extension norm powers.
* `TauCeti.pairwise_norm_smul_pow_ne_of_isUniformizer`: distinct norms of coordinate terms.

* `TauCeti.exists_norm_pow_finrank_eq_zpow`: in an extension of `ℚ_[p]` of degree `n`, the `n`-th
  powers of the nonzero norms lie in `p ^ ℤ`.
* `TauCeti.norm_pow_natDegree_minpoly_le`: an algebraic element `x` over `ℚ_[p]` with `‖x‖ < 1`
  satisfies `‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹`.
* `TauCeti.pairwise_norm_mul_pow_ne`: if `‖π‖ ^ (d * e) = c⁻¹` with `c > 1` and every
  `‖bᵢ‖ ^ d` lies in `c ^ ℤ`, the terms `bᵢ πⁱ` (`i < e`) have pairwise distinct norms.
* `TauCeti.pairwise_norm_smul_pow_ne`: if `‖π‖ ^ e = p⁻¹`, the nonzero terms `aᵢ πⁱ`
  (`aᵢ ∈ ℚ_[p]`, `i < e`) have pairwise distinct norms.

## Provenance

`TauCeti.norm_pow_natDegree_minpoly_le` is adapted from `New.Selmer.norm_pow_natDegree_minpoly_le`
in `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl p` to arbitrary normed
field extensions of `ℚ_[p]`.

## References

* J. Neukirch, *Algebraic Number Theory*, Grundlehren 322, Springer, 1999, Chapter II, §4.
-/

public section

namespace Padic

variable (p : ℕ) [Fact p.Prime]

private theorem normedFieldValuation_isEquiv :
    (NormedField.valuation (K := ℚ_[p])).IsEquiv (ValuativeRel.valuation ℚ_[p]) := by
  intro x y
  rw [Padic.valuation_le_valuation_iff_norm_le]
  rfl

instance normedFieldValuation_isRankOneDiscrete :
    (NormedField.valuation (K := ℚ_[p])).IsRankOneDiscrete :=
  Valuation.IsRankOneDiscrete.of_isEquiv (normedFieldValuation_isEquiv p).symm

/-- The residue prime is a uniformizer for the valuation induced by the p-adic norm. -/
theorem isUniformizer_p_normedFieldValuation :
    (NormedField.valuation (K := ℚ_[p])).IsUniformizer (p : ℚ_[p]) := by
  rw [Valuation.isUniformizer_iff_intAddVal_eq_one, (normedFieldValuation_isEquiv p).intAddVal_eq,
    Padic.intAddVal_valuation, Padic.addValuation.apply
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero), Padic.valuation_p]
  rfl

end Padic

namespace TauCeti

section Uniformizer

open scoped NNReal

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    [(NormedField.valuation (K := K)).IsRankOneDiscrete]
    {ϖ : K} (hϖ : (NormedField.valuation (K := K)).IsUniformizer ϖ)
include hϖ

/-- A uniformizer of the valuation induced by the norm has norm strictly less than one. -/
theorem norm_lt_one_of_isUniformizer : ‖ϖ‖ < 1 := by
  exact_mod_cast hϖ.val_lt_one

/-- Every nonzero element has norm equal to the norm of the uniformizer raised to its
normalized discrete order. -/
theorem norm_eq_zpow_ord_of_isUniformizer {x : K} (hx : x ≠ 0) :
    ‖x‖ = ‖ϖ‖ ^ Valuation.ord (NormedField.valuation (K := K)).discreteNormalization x := by
  let v := NormedField.valuation (K := K)
  have hv := (v.ord_discreteNormalization_eq_iff (v.ne_zero_iff.mpr hx)).mp rfl
  rw [← hϖ.val] at hv
  have hreal := congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) hv
  simpa only [v, NormedField.valuation_apply, NNReal.coe_zpow, coe_nnNorm] using hreal

/-- The degree-th power of the norm in a finite extension of a complete discretely normed
field is an integral power of the norm of its uniformizer. -/
theorem exists_norm_pow_finrank_eq_zpow_of_isUniformizer (L : Type*) [NormedField L]
    [NormedAlgebra K L] [CompleteSpace K] [FiniteDimensional K L] {x : L} (hx : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ ^ Module.finrank K L = ‖ϖ‖ ^ k := by
  have hint : IsIntegral K x := .of_finite K x
  obtain ⟨k, hk⟩ := minpoly.degree_dvd hint
  refine ⟨Valuation.ord (NormedField.valuation (K := K)).discreteNormalization
    ((minpoly K x).coeff 0) * k, ?_⟩
  rw [hk, pow_mul,
    NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero K hint.isAlgebraic,
    norm_eq_zpow_ord_of_isUniformizer hϖ (minpoly.coeff_zero_ne_zero hint hx),
    zpow_mul, zpow_natCast]

end Uniformizer

/-- **Norms in a finite extension of `ℚ_[p]`.** If `K` is a normed field extension of `ℚ_[p]` of
finite degree `n`, then the `n`-th power of the norm of every nonzero element of `K` is an integer
power of `p`. -/
theorem exists_norm_pow_finrank_eq_zpow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_norm_pow_finrank_eq_zpow_of_isUniformizer
    (Padic.isUniformizer_p_normedFieldValuation p) K hx
  exact ⟨-m, by simpa only [Padic.norm_p, inv_zpow'] using hm⟩

/-- **Norm bound for topologically nilpotent algebraic elements over `ℚ_[p]`.** If `K` is a normed
field extension of `ℚ_[p]` and `x : K` is algebraic over `ℚ_[p]` with `‖x‖ < 1`, then
`‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹`. -/
theorem norm_pow_natDegree_minpoly_le {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {x : K} (hx : IsAlgebraic ℚ_[p] x) (hnorm : ‖x‖ < 1) :
    ‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹ := by
  have hpos : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos hx.isIntegral).ne'
  have hcoeff : ‖x‖ ^ (minpoly ℚ_[p] x).natDegree = ‖(minpoly ℚ_[p] x).coeff 0‖ :=
    NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero ℚ_[p] hx
  have hlt : ‖(minpoly ℚ_[p] x).coeff 0‖ < (p : ℝ) ^ (0 : ℤ) := by
    simpa [← hcoeff] using pow_lt_one₀ (norm_nonneg x) hnorm hpos
  simpa [hcoeff] using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one _ 0).mp hlt

/-- **Distinct norms of the terms of a relative `π`-adic expansion.** In a normed field, let
`c > 1` and `‖π‖ ^ (d * e) = c⁻¹`. If the coefficients `bᵢ`, `i < e`, satisfy
`‖bᵢ‖ ^ d ∈ c ^ ℤ`, then the terms `bᵢ πⁱ` have pairwise distinct norms: the `d e`-th power of
the norm of `bᵢ πⁱ` is `c⁻¹ ^ (e (-kᵢ) + i)` when `‖bᵢ‖ ^ d = c ^ kᵢ`, and these exponents differ
modulo `e`. -/
theorem pairwise_norm_mul_pow_ne {L : Type*} [NormedField L] {c : ℝ} (hc : 1 < c) {π : L}
    {d e : ℕ} (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → L} {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < e ∧ ∃ k : ℤ, ‖b i‖ ^ d = c ^ k) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i * π ^ i‖ ≠ ‖b j * π ^ j‖ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have key (i : ℕ) (k : ℤ) (hk : ‖b i‖ ^ d = c ^ k) :
      ‖b i * π ^ i‖ ^ (d * e) = c⁻¹ ^ ((e : ℤ) * (-k) + i) := by
    have hπi : (‖π‖ ^ i) ^ (d * e) = c⁻¹ ^ i := by rw [pow_right_comm, hπ]
    rw [norm_mul, norm_pow, mul_pow, hπi, pow_mul, hk, ← zpow_natCast (c ^ k), ← zpow_mul,
      zpow_add₀ (inv_ne_zero hc0.ne'), zpow_natCast, inv_zpow',
      show -((e : ℤ) * -k) = k * e by ring]
  intro i hi j hj hij h
  obtain ⟨hie, ki, hki⟩ := hs i hi
  obtain ⟨hje, kj, hkj⟩ := hs j hj
  have h' := congrArg (· ^ (d * e)) h
  simp only [key i ki hki, key j kj hkj] at h'
  have h_mod := congrArg (· % (e : ℤ)) (zpow_right_injective₀ (inv_pos.mpr hc0)
    (inv_ne_one.mpr hc.ne') h')
  simp only [Int.mul_add_emod_self_left] at h_mod
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hie),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hje)] at h_mod
  exact hij (by exact_mod_cast h_mod)

/-- The relative distinct-norm criterion for coefficients in an isometrically embedded field. -/
theorem pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow {E L : Type*} [NormedField E]
    [NormedField L] [Algebra E L] (hmap : ∀ b : E, ‖algebraMap E L b‖ = ‖b‖)
    {c : ℝ} (hc : 1 < c) {π : L}
    {d e : ℕ} (hπ : ‖π‖ ^ (d * e) = c⁻¹) {b : ℕ → E} {s : Finset ℕ}
    (hs : ∀ i ∈ s, i < e ∧ ∃ k : ℤ, ‖b i‖ ^ d = c ^ k) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖b i • π ^ i‖ ≠ ‖b j • π ^ j‖ := by
  simp only [Algebra.smul_def]
  refine pairwise_norm_mul_pow_ne hc hπ fun i hi ↦ ?_
  simpa only [hmap] using hs i hi

/-- For a base with a discrete norm, the nonzero terms of an expansion in powers of `π`
have distinct norms if `‖π‖ ^ e` is the norm of a uniformizer of the base. -/
theorem pairwise_norm_smul_pow_ne_of_isUniformizer {K L : Type*} [NormedField K]
    [IsUltrametricDist K] [(NormedField.valuation (K := K)).IsRankOneDiscrete]
    [NormedField L] [NormedAlgebra K L] {ϖ : K}
    (hϖ : (NormedField.valuation (K := K)).IsUniformizer ϖ)
    {π : L} {e : ℕ} {a : ℕ → K} {s : Finset ℕ}
    (hπe : ‖π‖ ^ e = ‖ϖ‖) (hs : ∀ i ∈ s, i < e ∧ a i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖a i • π ^ i‖ ≠ ‖a j • π ^ j‖ := by
  have hϖ0 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ.ne_zero
  refine pairwise_norm_smul_pow_ne_of_norm_pow_eq_zpow (fun _ ↦ norm_algebraMap' _ _)
    (c := ‖ϖ‖⁻¹) (d := 1)
    ((one_lt_inv₀ hϖ0).mpr (norm_lt_one_of_isUniformizer hϖ))
    (by rwa [one_mul, inv_inv]) fun j hj ↦ ?_
  refine ⟨(hs j hj).1, -Valuation.ord (NormedField.valuation (K := K)).discreteNormalization
    (a j), ?_⟩
  rw [pow_one, norm_eq_zpow_ord_of_isUniformizer hϖ (hs j hj).2, inv_zpow', neg_neg]

/-- **Distinct norms of the terms of a `π`-adic expansion.** In a normed field extension of
`ℚ_[p]`, if `‖π‖ ^ e = p⁻¹`, the nonzero terms `aᵢ πⁱ`, `i < e`, of a `ℚ_p`-combination of
powers of `π` have pairwise distinct norms: the norm of `aᵢ πⁱ` is `‖π‖ ^ (e v(aᵢ) + i)`, and
these exponents differ modulo `e`. -/
theorem pairwise_norm_smul_pow_ne {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {π : K} {e : ℕ} {a : ℕ → ℚ_[p]} {s : Finset ℕ}
    (hπe : ‖π‖ ^ e = (p : ℝ)⁻¹) (hs : ∀ i ∈ s, i < e ∧ a i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖a i • π ^ i‖ ≠ ‖a j • π ^ j‖ := by
  apply pairwise_norm_smul_pow_ne_of_isUniformizer (Padic.isUniformizer_p_normedFieldValuation p)
    (by rwa [Padic.norm_p]) hs

/-- The reciprocal exponents in the cyclotomic trace estimates telescope. -/
theorem inv_pow_mul_sub_one_eq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((p : ℝ) ^ n * ((p : ℝ) - 1))⁻¹ =
      ((p : ℝ) ^ (n + 1))⁻¹ + ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1))⁻¹ := by
  have h1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  have h2 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp
  ring

end TauCeti
