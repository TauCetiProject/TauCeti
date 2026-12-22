/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.OrderedEulerProduct
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.PrimeSum
public import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Order.Filter.AtTopBot

/-!
# Ordered limits of a Dirichlet `L`-function at `s = 1`

For a nontrivial Dirichlet character `χ` of positive level, the ordered partial sums
`∑ n ∈ Icc 1 K, χ n / n` of its Dirichlet series converge to `L(χ, 1)`
(`DirichletCharacter.tendsto_sum_Icc_div_LFunction_one`). This is the bounded Tauberian theorem
`TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one` applied to the coefficients `χ n`,
which have norm at most `1`, and to `L(χ, s)`, which is entire because `χ ≠ 1`.

Similarly, the finite Euler products
`∏ p ≤ B, (1 - χ p / p)⁻¹` over the primes up to `B` converge to `L(χ, 1)` as `B → ∞`
(`DirichletCharacter.tendsto_prod_primesLE_inv_LFunction_one`). Deleting the factors at a finite
set `S` of primes multiplies the limit by `∏ p ∈ S, (1 - χ p / p)`. Mathlib's
`DirichletCharacter.LSeries_eulerProduct` is the corresponding statement on the half-plane
`1 < re s`, where the Euler product converges absolutely; the boundary point `s = 1` needs the
nonvanishing of `L(χ, s)` on the whole line `re s = 1` and a Tauberian argument.

These are limits of ordered cutoffs. At `s = 1` neither the Euler product nor the Dirichlet series
of `χ` converges absolutely, so nothing here asserts an unconditional `HasProd` or `HasSum`, or a
value of the totalized `LSeries` at `1`. The same limits hold along real cutoffs `x → ∞`, with
the sums over `n ≤ x` and the products over the primes `p ≤ x`; the truncation bound
`2 B / (K + 1)` at a natural cutoff `K` becomes `2 B / x` at a real cutoff `x > 0`.

The proof of the Euler product limit combines three results:
* `DirichletCharacter.exists_differentiableOn_exp_eq_LFunction` continues the logarithm of
  `L(χ, s)`, the `L`-series of the coefficients `DirichletCharacter.eulerLogCoeff χ`, to an open
  neighbourhood of the closed half-plane `1 ≤ re s`;
* the bounded Tauberian theorem `TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one` turns
  that continuation into convergence of the ordered sums `∑ n ∈ Icc 1 K, χ.eulerLogCoeff n / n`
  to a logarithm `L` of `L(χ, 1)`;
* `TauCeti.LSeries.tendsto_prod_primesLE_inv_of_tendsto_sum` compares those sums with the
  logarithms of the finite Euler products, which therefore converge to `exp L = L(χ, 1)`.

Conjugating every Euler factor replaces `χ` by `χ⁻¹`, since the values of `χ` on units have norm
`1` (Mathlib's `MulChar.star_apply'`); ordered convergence transports along this with the
conjugated limit (`DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_inv_iff`).

## Main results

* `DirichletCharacter.tendsto_sum_Icc_div_LFunction_one`: the ordered partial sums of the
  Dirichlet series of `χ` converge to `L(χ, 1)`.
* `DirichletCharacter.norm_LFunction_one_sub_sum_Icc_div_le`: if the partial sums of `χ` are at
  most `B`, the partial sum of the Dirichlet series up to `K` is within `2 B / (K + 1)` of
  `L(χ, 1)`, by Abel's inequality `TauCeti.norm_sub_sum_Icc_smul_le_of_tendsto`.
* `DirichletCharacter.exists_tendsto_sum_Icc_eulerLogCoeff_div`: the ordered sums of
  `χ.eulerLogCoeff n / n` converge to a logarithm of `L(χ, 1)`.
* `DirichletCharacter.tendsto_prod_primesLE_inv_LFunction_one`: the ordered Euler product
  converges to `L(χ, 1)`.
* `DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one`: the same with the
  factors at a finite set of primes deleted.
* `DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_inv_iff`: conjugation of the
  ordered Euler products.
* `DirichletCharacter.exists_tendsto_sum_primesLE_div`: the ordered prime sums
  `∑ p ≤ B, χ p / p` converge to a limit `ℓ` with `exp (ℓ + T) = L(χ, 1)`, where `T` is the
  absolutely convergent higher-prime-power tail. This removes that tail from the ordered sums of
  `χ.eulerLogCoeff n / n` with
  `TauCeti.LSeries.tendsto_sum_Icc_div_iff_tendsto_sum_primesLE_div`.
* `DirichletCharacter.tendsto_sum_Icc_natFloor_div_LFunction_one`,
  `DirichletCharacter.norm_LFunction_one_sub_sum_Icc_natFloor_div_le`,
  `DirichletCharacter.tendsto_prod_primesLE_natFloor_inv_LFunction_one` and
  `DirichletCharacter.tendsto_prod_primesLE_natFloor_filter_notMem_inv_LFunction_one`: the
  ordered series, its truncation bound and the ordered Euler products along real cutoffs.

## References

* D. J. Newman, *Simple analytic proof of the prime number theorem*, Amer. Math. Monthly 87
  (1980), 693–696.
* D. Zagier, *Newman's short proof of the prime number theorem*, Amer. Math. Monthly 104
  (1997), 705–708.
-/

public section

open Filter Finset Complex
open scoped Topology ComplexConjugate

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- **The ordered Dirichlet series of a character at `s = 1`.** For a nontrivial Dirichlet
character `χ` of positive level, the ordered partial sums `∑ n ∈ Icc 1 K, χ n / n` converge to
`L(χ, 1)`. This is a limit of ordered cutoffs: the series `∑ χ n / n` does not converge
absolutely (Mathlib's `DirichletCharacter.not_LSeriesSummable_at_one`), and no unconditional
`HasSum` is asserted. -/
theorem tendsto_sum_Icc_div_LFunction_one [NeZero N] (hχ : χ ≠ 1) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, χ n / (n : ℂ)) atTop (𝓝 (LFunction χ 1)) :=
  TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one (fun n _ ↦ χ.norm_le_one n)
    isOpen_univ (Set.subset_univ _) (differentiable_LFunction hχ).differentiableOn
    fun _ hs ↦ χ.LFunction_eq_LSeries hs ▸ (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

/-- **Truncating `L(χ, 1)`.** If every partial sum `∑ n ∈ Icc 1 K, χ n` of a nontrivial
Dirichlet character `χ` of positive level has norm at most `B`, then the partial sum of the
Dirichlet series up to `K` is within `2 * B / (K + 1)` of `L(χ, 1)`. With the Pólya–Vinogradov
bound for `B`, this is the standard truncation of `L(χ, 1)` at a cutoff larger than the modulus. -/
theorem norm_LFunction_one_sub_sum_Icc_div_le [NeZero N] (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ K : ℕ, ‖∑ n ∈ Icc 1 K, χ n‖ ≤ B) (K : ℕ) :
    ‖LFunction χ 1 - ∑ n ∈ Icc 1 K, χ n / (n : ℂ)‖ ≤ 2 * B / (K + 1) := by
  have hsmul (n : ℕ) : ((n : ℝ)⁻¹ : ℝ) • χ n = χ n / (n : ℂ) := by
    simp [Complex.real_smul, div_eq_inv_mul]
  have hw : AntitoneOn (fun n : ℕ ↦ (n : ℝ)⁻¹) (Set.Ioi K) := fun m hm n _ hmn ↦
    inv_anti₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)) (Nat.cast_le.mpr hmn)
  have h := TauCeti.norm_sub_sum_Icc_smul_le_of_tendsto (a := fun n ↦ χ n) hw
    (fun n _ ↦ inv_nonneg.mpr n.cast_nonneg) (fun n _ ↦ hB n)
    (by simpa only [hsmul] using χ.tendsto_sum_Icc_div_LFunction_one hχ)
  simp only [hsmul] at h
  rwa [Nat.cast_add, Nat.cast_one, ← div_eq_mul_inv] at h

/-- **The ordered logarithmic sums at `s = 1`.** For a nontrivial Dirichlet character `χ` of
positive level, the ordered partial sums `∑ n ∈ Icc 1 K, χ n Λ n / (n log n)` converge to a
logarithm of `L(χ, 1)`.

The limit is the value at `1` of the holomorphic continuation of the logarithm of `L(χ, s)` from
`DirichletCharacter.exists_differentiableOn_exp_eq_LFunction`; it need not be the principal
logarithm of `L(χ, 1)`. -/
theorem exists_tendsto_sum_Icc_eulerLogCoeff_div [NeZero N] (hχ : χ ≠ 1) :
    ∃ L : ℂ, Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, χ.eulerLogCoeff n / n) atTop (𝓝 L) ∧
      exp L = LFunction χ 1 := by
  obtain ⟨Ω, hΩ, hcover, F, hF, hexp, hseries⟩ := χ.exists_differentiableOn_exp_eq_LFunction hχ
  exact ⟨F 1, TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one
    (fun n _ ↦ χ.norm_eulerLogCoeff_le_one n) hΩ hcover hF hseries,
    hexp 1 (hcover (by simp))⟩

/-- **The ordered Euler product with finitely many factors deleted.** For a nontrivial Dirichlet
character `χ` of positive level and a finite set `S` of primes, the finite Euler products over
the primes `p ≤ B` outside `S` converge to `L(χ, 1) * ∏ p ∈ S, (1 - χ p / p)` as `B → ∞`. -/
theorem tendsto_prod_primesLE_filter_notMem_inv_LFunction_one [NeZero N] (hχ : χ ≠ 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Tendsto (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ p / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1 * ∏ p ∈ S, (1 - χ p / (p : ℂ)))) := by
  obtain ⟨L, hL, hexp⟩ := χ.exists_tendsto_sum_Icc_eulerLogCoeff_div hχ
  rw [← hexp]
  exact TauCeti.LSeries.tendsto_prod_primesLE_filter_notMem_inv_of_tendsto_sum
    (c := fun n ↦ χ n) (fun p _ ↦ χ.norm_le_one p)
    (fun _ hn ↦ χ.eulerLogCoeff_eq_zero_of_not_isPrimePow hn)
    (fun _ _ hp _ ↦ χ.eulerLogCoeff_prime_pow hp) hL hS

/-- **The ordered Euler product of a Dirichlet `L`-function at `s = 1`.** For a nontrivial
Dirichlet character `χ` of positive level, the finite Euler products `∏ p ≤ B, (1 - χ p / p)⁻¹`
converge to `L(χ, 1)` as `B → ∞`. This is a limit of ordered cutoffs, not an unconditional
product. -/
theorem tendsto_prod_primesLE_inv_LFunction_one [NeZero N] (hχ : χ ≠ 1) :
    Tendsto (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B, (1 - χ p / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1)) := by
  simpa using χ.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one hχ (S := ∅) (by simp)

/-- **Conjugating the ordered Euler products.** Conjugating each Euler factor of `χ` gives the
corresponding factor of `χ⁻¹`, so the ordered Euler products of `χ⁻¹`, with the factors at a
finite set `S` deleted, converge to `conj L` if and only if those of `χ` converge to `L`. -/
theorem tendsto_prod_primesLE_filter_notMem_inv_inv_iff (S : Finset ℕ) (L : ℂ) :
    Tendsto (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ⁻¹ p / (p : ℂ))⁻¹) atTop
        (𝓝 (conj L)) ↔
      Tendsto (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ p / (p : ℂ))⁻¹) atTop
        (𝓝 L) := by
  have hconj : (fun B : ℕ ↦ ∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ⁻¹ p / (p : ℂ))⁻¹) =
      fun B ↦ conj (∏ p ∈ Nat.primesLE B with p ∉ S, (1 - χ p / (p : ℂ))⁻¹) := by
    ext B
    simp [← MulChar.star_apply']
  rw [hconj]
  refine ⟨fun h ↦ ?_, fun h ↦ (continuous_conj.tendsto L).comp h⟩
  simpa only [Function.comp_def, conj_conj] using (continuous_conj.tendsto (conj L)).comp h

/-- **The ordered prime sums of a Dirichlet character at `s = 1`.** For a nontrivial Dirichlet
character `χ` of positive level, the ordered sums `∑ p ≤ B, χ p / p` over the primes up to `B`
converge. Their limit `ℓ` satisfies `exp (ℓ + T) = L(χ, 1)`, where `T` is the absolutely
convergent sum of the higher-prime-power terms `χ p ^ (k + 2) / ((k + 2) * p ^ (k + 2))`.

This is a limit of ordered cutoffs; no unconditional sum of `χ p / p` over the primes is
asserted. -/
theorem exists_tendsto_sum_primesLE_div [NeZero N] (hχ : χ ≠ 1) :
    ∃ ℓ : ℂ, Tendsto (fun B : ℕ ↦ ∑ p ∈ Nat.primesLE B, χ p / (p : ℂ)) atTop (𝓝 ℓ) ∧
      exp (ℓ + ∑' q : Nat.Primes × ℕ,
        χ q.1 ^ (q.2 + 2) / (((q.2 + 2 : ℕ) : ℂ) * (q.1 : ℂ) ^ (q.2 + 2))) = LFunction χ 1 := by
  obtain ⟨L, hL, hexp⟩ := χ.exists_tendsto_sum_Icc_eulerLogCoeff_div hχ
  refine ⟨_, (TauCeti.LSeries.tendsto_sum_Icc_div_iff_tendsto_sum_primesLE_div
    (c := fun n ↦ χ n) (fun p _ ↦ χ.norm_le_one p)
    (fun _ hn ↦ χ.eulerLogCoeff_eq_zero_of_not_isPrimePow hn)
    (fun _ _ hp _ ↦ χ.eulerLogCoeff_prime_pow hp)).mp hL, ?_⟩
  rwa [sub_add_cancel]

/-! ### Real cutoffs

The ordered limits above are taken along natural cutoffs. Over a real cutoff `x`, the sums and
products run over `n ≤ x` and over the primes `p ≤ x`, that is, up to `⌊x⌋₊`. -/

/-- **The ordered Dirichlet series of a character along real cutoffs.** For a nontrivial
Dirichlet character `χ` of positive level, the sums `∑ n ∈ Icc 1 ⌊x⌋₊, χ n / n` over `n ≤ x`
converge to `L(χ, 1)` as the real number `x` tends to infinity. -/
theorem tendsto_sum_Icc_natFloor_div_LFunction_one [NeZero N] (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ ↦ ∑ n ∈ Icc 1 ⌊x⌋₊, χ n / (n : ℂ)) atTop (𝓝 (LFunction χ 1)) :=
  TauCeti.tendsto_comp_natFloor_iff.mpr (χ.tendsto_sum_Icc_div_LFunction_one hχ)

/-- **Truncating `L(χ, 1)` at a real cutoff.** If every partial sum `∑ n ∈ Icc 1 K, χ n` of a
nontrivial Dirichlet character `χ` of positive level has norm at most `B`, then for every real
`x > 0` the sum of `χ n / n` over `n ≤ x` is within `2 * B / x` of `L(χ, 1)`. -/
theorem norm_LFunction_one_sub_sum_Icc_natFloor_div_le [NeZero N] (hχ : χ ≠ 1) {B : ℝ}
    (hB : ∀ K : ℕ, ‖∑ n ∈ Icc 1 K, χ n‖ ≤ B) {x : ℝ} (hx : 0 < x) :
    ‖LFunction χ 1 - ∑ n ∈ Icc 1 ⌊x⌋₊, χ n / (n : ℂ)‖ ≤ 2 * B / x := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (χ.norm_LFunction_one_sub_sum_Icc_div_le hχ hB ⌊x⌋₊).trans ?_
  gcongr
  exact (Nat.lt_floor_add_one x).le

/-- **The ordered Euler product along real cutoffs, with finitely many factors deleted.** For a
nontrivial Dirichlet character `χ` of positive level and a finite set `S` of primes, the
products of `(1 - χ p / p)⁻¹` over the primes `p ≤ x` outside `S` converge to
`L(χ, 1) * ∏ p ∈ S, (1 - χ p / p)` as the real number `x` tends to infinity. -/
theorem tendsto_prod_primesLE_natFloor_filter_notMem_inv_LFunction_one [NeZero N] (hχ : χ ≠ 1)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊ with p ∉ S, (1 - χ p / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1 * ∏ p ∈ S, (1 - χ p / (p : ℂ)))) :=
  TauCeti.tendsto_comp_natFloor_iff.mpr
    (χ.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one hχ hS)

/-- **The ordered Euler product along real cutoffs.** For a nontrivial Dirichlet character `χ` of
positive level, the products of `(1 - χ p / p)⁻¹` over the primes `p ≤ x` converge to `L(χ, 1)`
as the real number `x` tends to infinity. -/
theorem tendsto_prod_primesLE_natFloor_inv_LFunction_one [NeZero N] (hχ : χ ≠ 1) :
    Tendsto (fun x : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - χ p / (p : ℂ))⁻¹) atTop
      (𝓝 (LFunction χ 1)) :=
  TauCeti.tendsto_comp_natFloor_iff.mpr (χ.tendsto_prod_primesLE_inv_LFunction_one hχ)

end DirichletCharacter
