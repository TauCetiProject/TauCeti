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
public import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import TauCeti.Analysis.Normed.Unbundled.SpectralNorm.Basic

/-!
# Norms in finite extensions of `ℚ_[p]`

Let `K` be a normed field extension of `ℚ_[p]` of finite degree `n`. The norm of `K` is the
spectral norm, so an element `x` whose minimal polynomial has degree `d` and constant coefficient
`a₀` satisfies `‖x‖ ^ d = ‖a₀‖`. Since `d` divides `n` and `‖a₀‖` is an integer power of `p`, the
`n`-th power of the norm of every nonzero element of `K` is an integer power of `p`. In particular,
any algebraic element `x` over `ℚ_[p]` with `‖x‖ < 1` satisfies `‖x‖ ^ d ≤ p⁻¹`.

In any normed field extension of `ℚ_[p]`, an element `π` with `‖π‖ ^ e = ‖p‖` behaves like a
uniformizer: the nonzero terms `aᵢ πⁱ`, `i < e`, have pairwise distinct norms. This is the case
`d = 1`, `c = p` of `TauCeti.pairwise_norm_mul_pow_ne`, which also applies to coefficients in a
subfield of degree `d` over `ℚ_[p]`, a relative expansion.

## Main results

* `TauCeti.exists_norm_pow_finrank_eq_zpow`: in an extension of `ℚ_[p]` of degree `n`, the `n`-th
  powers of the nonzero norms lie in `p ^ ℤ`.
* `TauCeti.norm_pow_natDegree_minpoly_le`: an algebraic element `x` over `ℚ_[p]` with `‖x‖ < 1`
  satisfies `‖x‖ ^ (minpoly ℚ_[p] x).natDegree ≤ (p : ℝ)⁻¹`.
* `TauCeti.pairwise_norm_smul_pow_ne`: if `‖π‖ ^ e = p⁻¹`, the nonzero terms `aᵢ πⁱ`
  (`aᵢ ∈ ℚ_[p]`, `i < e`) have pairwise distinct norms.
* `TauCeti.norm_smul_pow_le_norm_sum`: if the norm is moreover ultrametric, each term `aᵢ πⁱ` is
  bounded by the norm of the sum `∑ aⱼ πʲ` over `j < e`.
* `TauCeti.norm_le_one_of_norm_sum_smul_pow_le_one`: if this sum has norm at most `1`, the
  coefficients `aᵢ` are `p`-adic integers.

## Provenance

`TauCeti.norm_pow_natDegree_minpoly_le` is adapted from `New.Selmer.norm_pow_natDegree_minpoly_le`
in `grh/src/Lib/General/NumberTheory/LargeResidueField.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl p` to arbitrary normed
field extensions of `ℚ_[p]`.

`TauCeti.norm_smul_pow_le_norm_sum` is adapted and generalized from a step of the proof of
`New.Period.exists_norm_normalizedTrace_le` in `src/Lib/PadicHodge/TateSen.lean` of the same
repository.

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

/-- **Distinct norms of the terms of a `π`-adic expansion.** In a normed field extension of
`ℚ_[p]`, if `‖π‖ ^ e = p⁻¹`, the nonzero terms `aᵢ πⁱ`, `i < e`, of a `ℚ_p`-combination of
powers of `π` have pairwise distinct norms: the norm of `aᵢ πⁱ` is `‖π‖ ^ (e v(aᵢ) + i)`, and
these exponents differ modulo `e`. -/
theorem pairwise_norm_smul_pow_ne {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] {π : K} {e : ℕ} {a : ℕ → ℚ_[p]} {s : Finset ℕ}
    (hπe : ‖π‖ ^ e = (p : ℝ)⁻¹) (hs : ∀ i ∈ s, i < e ∧ a i ≠ 0) :
    (s : Set ℕ).Pairwise fun i j ↦ ‖a i • π ^ i‖ ≠ ‖a j • π ^ j‖ := by
  simp only [Algebra.smul_def]
  refine pairwise_norm_mul_pow_ne (c := p) (d := 1) (by exact_mod_cast (Fact.out : p.Prime).pos)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne') (by rwa [one_mul])
    fun i hi ↦ ⟨(hs i hi).1, -(a i).valuation, ?_⟩
  rw [pow_one, norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (hs i hi).2]

/-- **The terms of a `π`-adic expansion are bounded by the sum.** In an ultrametric normed field
extension of `ℚ_[p]`, if `‖π‖ ^ e = p⁻¹`, each term `aᵢ πⁱ`, `i < e`, has norm at most the norm
of `∑ aⱼ πʲ` over `j < e`, because the nonzero terms have pairwise distinct norms. -/
theorem norm_smul_pow_le_norm_sum {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {π : K} {e : ℕ} {a : ℕ → ℚ_[p]}
    (hπe : ‖π‖ ^ e = (p : ℝ)⁻¹) {i : ℕ} (hi : i < e) :
    ‖a i • π ^ i‖ ≤ ‖∑ j ∈ Finset.range e, a j • π ^ j‖ := by
  classical
  by_cases h : a i • π ^ i = 0
  · simp [h]
  have hi' : i ∈ {j ∈ Finset.range e | a j • π ^ j ≠ 0} :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩
  rw [← Finset.sum_filter_ne_zero, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne ⟨i, hi'⟩
    (pairwise_norm_smul_pow_ne hπe fun j hj ↦ ?_)]
  · exact Finset.le_sup' (fun j ↦ ‖a j • π ^ j‖) hi'
  obtain ⟨hj, hj0⟩ := Finset.mem_filter.1 hj
  exact ⟨Finset.mem_range.1 hj, fun h0 ↦ hj0 (by simp [h0])⟩

/-- **Integrality of the coefficients of a `π`-adic expansion.** In an ultrametric normed field
extension of `ℚ_[p]`, if `‖π‖ ^ e = p⁻¹` and `∑ aⱼ πʲ` over `j < e` has norm at most `1`, then each
coefficient `aᵢ`, `i < e`, is a `p`-adic integer. -/
theorem norm_le_one_of_norm_sum_smul_pow_le_one {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {π : K} {e : ℕ} {a : ℕ → ℚ_[p]}
    (hπe : ‖π‖ ^ e = (p : ℝ)⁻¹) (hx : ‖∑ j ∈ Finset.range e, a j • π ^ j‖ ≤ 1) {i : ℕ}
    (hi : i < e) : ‖a i‖ ≤ 1 := by
  have hp1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hπ0 : 0 < ‖π‖ := (norm_nonneg π).lt_of_ne fun h ↦ by
    rw [← h, zero_pow (Nat.ne_zero_of_lt hi)] at hπe
    exact (inv_pos.2 hp0).ne hπe
  have hπ1 : ‖π‖ < 1 := lt_of_not_ge fun h ↦
    (one_le_pow₀ h (n := e)).not_gt (hπe ▸ inv_lt_one_of_one_lt₀ hp1)
  rcases eq_or_ne (a i) 0 with h | h
  · simp [h]
  have hterm := (norm_smul_pow_le_norm_sum hπe hi).trans hx
  rw [norm_smul, norm_pow] at hterm
  have := (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ hπ0 hπ1 hi)
    (norm_pos_iff.2 h)).trans_le hterm
  rw [hπe, ← div_eq_mul_inv, div_lt_one hp0] at this
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (a i) 0).2 (by simpa using this)

end TauCeti
