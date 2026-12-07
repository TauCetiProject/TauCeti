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
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Norms in finite extensions of `ℚ_[p]`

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

namespace TauCeti

/-- **Norms in a finite extension of `ℚ_[p]`.** If `K` is a normed field extension of `ℚ_[p]` of
finite degree `n`, then the `n`-th power of the norm of every nonzero element of `K` is an integer
power of `p`. -/
theorem exists_norm_pow_finrank_eq_zpow {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {x : K} (hx : x ≠ 0) :
    ∃ m : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] K = (p : ℝ) ^ m := by
  have hint : IsIntegral ℚ_[p] x := .of_finite ℚ_[p] x
  obtain ⟨k, hk⟩ := minpoly.degree_dvd hint
  refine ⟨-((minpoly ℚ_[p] x).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul,
    NormedAlgebra.norm_pow_natDegree_minpoly_eq_norm_coeff_zero ℚ_[p] hint.isAlgebraic,
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero hint hx), zpow_mul,
    zpow_natCast]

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
    rw [norm_mul, norm_pow, mul_pow, pow_mul, hk, ← pow_mul, mul_comm i, pow_mul, hπ,
      zpow_add₀ (inv_ne_zero hc0.ne'), zpow_mul, zpow_natCast, zpow_natCast]
    congr 1
    rw [inv_pow, inv_zpow, zpow_neg, inv_inv, ← zpow_natCast c e, ← zpow_mul, ← zpow_natCast,
      ← zpow_mul, mul_comm]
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

/-- **Distinct norms of the terms of a `π`-adic expansion.** In a normed field extension of
`ℚ_[p]`, if `‖π‖ ^ e = p⁻¹`, the nonzero terms `aᵢ πⁱ`, `i < e`, of a `ℚ_p`-combination of
powers of `π` have pairwise distinct norms: the norm of `aᵢ πⁱ` is `‖π‖ ^ (e v(aᵢ) + i)`, and
these exponents differ modulo `e`. -/
theorem pairwise_norm_smul_pow_ne {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {π : K} {e : ℕ} {a : ℕ → ℚ_[p]} {s : Finset ℕ}
    (hπe : ‖π‖ ^ e = (p : ℝ)⁻¹) (hs : ∀ i ∈ s, i < e ∧ a i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖a i • π ^ i‖ ≠ ‖a j • π ^ j‖ := by
  simp only [Algebra.smul_def]
  refine pairwise_norm_mul_pow_ne (c := p) (d := 1) (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    (by rwa [one_mul]) fun i hi ↦ ⟨(hs i hi).1, -(a i).valuation, ?_⟩
  rw [pow_one, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (hs i hi).2]

end TauCeti
