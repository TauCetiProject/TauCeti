/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The quadratic Gauss sum, from the Jacobi theta function

For every natural number `N`, Gauss's evaluation of the quadratic Gauss sum is

```text
∑_{r = 0}^{N - 1} e^{2πi r² / N} = (1 + i) / 2 · (1 + (-i)^N) · √N,
```

that is `√N`, `0`, `i√N` or `(1 + i)√N` according as `N ≡ 1, 2, 3, 0 (mod 4)` (for `N = 0`
both sides vanish). Mathlib's
`gaussSum_sq` determines the square of a quadratic Gauss sum, so only its sign is new here, and
the sign is genuinely archimedean: it depends on the choice of `e^{2πi/N}` among the primitive
`N`-th roots of unity.

For `N > 0`, Gauss's evaluation follows by conjugating Landsberg–Schaar reciprocity at
`(m, n) = (2, N)` and evaluating the two-term sum `G(-N, 2)`.
The case `N = 0` is the empty-sum case.

Comparing two theta-function expansions at the cusp `-m/n` along `τ = -m/n + it`, `t → 0⁺`, gives
**Landsberg–Schaar reciprocity** of the Gauss sums `G(m, n) = ∑_{k < n} e^{-πi k² m / n}`: for
positive integers `m, n` with `mn` even,

```text
n^{-1/2} G(m, n) = e^{-πi/4} m^{-1/2} G(-n, m),
```

with principal square roots, extending DLMF 20.11.2 to arbitrary common divisors.
Directly, `√t θ(τ)` tends to `G(m, n) / n`; through the functional equation, `-1/τ` approaches
the cusp `n/m`, and the same residue-class splitting there gives `G(-n, m)` divided by the limit
of the square roots.

The residue-class splitting `TauCeti.jacobiTheta_intCast_div_add` used in this proof is
available by importing `TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable`.

## Main definitions

* `TauCeti.thetaGaussSum m n`: the Gauss sum `G(m, n) = ∑_{k < n} e^{-πi k² m / n}`.

## Main results

* `TauCeti.sum_range_cexp_two_pi_I_sq_div`: Gauss's evaluation of the quadratic Gauss sum.
* `TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`: its half for a modulus `4M`, the
  Gauss sum of the discriminant form of the rank-one lattice `⟨2M⟩`.
* `TauCeti.tendsto_sqrt_mul_jacobiTheta_neg_intCast_div_add_I_mul`: `√t θ(-m/N + it) → G(m, N)/N`
  as `t → 0⁺`, for positive `N` with `mN` even.
* `TauCeti.thetaGaussSum_reciprocity`: the Landsberg–Schaar reciprocity.

## Attribution

The residue-class splitting at a general rational cusp and the proof of the reciprocity are
adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
`DLMF/Theta/GaussReciprocity.lean` (`jacobiTheta_rational_add`,
`tendsto_sqrt_mul_jacobiTheta_rational`, `sqrt_mul_jacobiTheta_inversion_eq_sum`,
`sum_reciprocity`) and `DLMF/Theta/Generalizations.lean` (`thetaGaussSum`,
`thetaGaussSum_reciprocity`).

## References

* C. F. Gauss, *Summatio quarumdam serierum singularium* (1811).
* H. Rademacher, *Topics in Analytic Number Theory*, Chapter 9 (the Landsberg–Schaar relation).
* B. C. Berndt, R. J. Evans and K. S. Williams, *Gauss and Jacobi Sums*, Chapter 1.
* K. Chandrasekharan, *Elliptic Functions*, Ch. IX §1, Thm. 1 and Cor. 2.
* NIST *Digital Library of Mathematical Functions*, 20.11.1–20.11.2.
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace TauCeti

/-! ### Landsberg–Schaar reciprocity -/

/-- The quadratic Gauss sum `G(m, n) = ∑_{k < n} e^{-πi k² m / n}`, for an integer `m` and a
natural number `n` (the empty sum `0` for `n = 0`). The summand has period `n` in `k` when `mn` is
even, and period `2n` in general. -/
noncomputable def thetaGaussSum (m : ℤ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, cexp (-(π * I * k ^ 2 * m / n))

/-- The defining formula of `thetaGaussSum`. -/
theorem thetaGaussSum_def (m : ℤ) (n : ℕ) :
    thetaGaussSum m n = ∑ k ∈ Finset.range n, cexp (-(π * I * k ^ 2 * m / n)) := (rfl)

/-- The Gauss sum of length `0` is the empty sum. -/
@[simp]
theorem thetaGaussSum_zero_right (m : ℤ) : thetaGaussSum m 0 = 0 := by
  simp [thetaGaussSum]

/-- For `m = 0` every phase is `1`, so `G(0, n) = n`. -/
@[simp]
theorem thetaGaussSum_zero_left (n : ℕ) : thetaGaussSum 0 n = n := by
  simp [thetaGaussSum]

/-- The Gauss sum of length `1` is its term `k = 0`, equal to `1`. -/
@[simp]
theorem thetaGaussSum_one_right (m : ℤ) : thetaGaussSum m 1 = 1 := by
  simp [thetaGaussSum]

/-- The Gauss sum of length `2` is `1 + (-i)^m`. -/
@[simp]
theorem thetaGaussSum_two_right (m : ℤ) : thetaGaussSum m 2 = 1 + (-I) ^ m := by
  simp only [thetaGaussSum, Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.cast_zero, Nat.cast_one, zero_pow two_ne_zero, one_pow, mul_zero, zero_mul,
    zero_div, neg_zero, Complex.exp_zero, zero_add, mul_one]
  have hphase : cexp (-(π * I / 2)) = -I := by
    have harg : -(π * I / 2) = -(π / 2) * I := by ring
    rw [harg, Complex.exp_mul_I]
    simp
  rw [← hphase, ← Complex.exp_intCast_mul]
  congr 2
  ring

/-- Conjugating a quadratic Gauss sum negates its numerator. -/
@[simp]
theorem conj_thetaGaussSum (m : ℤ) (n : ℕ) :
    conj (thetaGaussSum m n) = thetaGaussSum (-m) n := by
  simp only [thetaGaussSum, map_sum, ← Complex.exp_conj, map_neg, map_div₀,
    map_mul, map_pow, conj_ofReal, map_natCast, map_intCast, conj_I, Int.cast_neg]
  congr 1
  funext k
  congr 1
  ring

/-- `G(-a, N)` as a sum over `Fin N` with the phases `e^{aπi r² / N}` of
`jacobiTheta_intCast_div_add`. -/
theorem thetaGaussSum_neg_eq_sum_fin (a : ℤ) (N : ℕ) :
    thetaGaussSum (-a) N = ∑ r : Fin N, cexp (a * π * I * (r : ℕ) ^ 2 / N) := by
  rw [thetaGaussSum, ← Fin.sum_univ_eq_sum_range (fun k ↦ cexp (-(π * I * k ^ 2 * _ / N)))]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg cexp ?_
  push_cast
  ring

/-- `G(-2, N)` is the classical quadratic Gauss sum with phases `e^{2πi r²/N}`. -/
theorem thetaGaussSum_neg_two_eq_sum_range (N : ℕ) :
    thetaGaussSum (-2) N = ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) := by
  have h := thetaGaussSum_neg_eq_sum_fin 2 N
  norm_num only [Int.cast_ofNat] at h
  exact h.trans (Fin.sum_univ_eq_sum_range (fun r ↦ cexp (2 * π * I * r ^ 2 / N)) N)

/-- A fixed weighted sum of theta values tends to the sum of its weights at imaginary infinity. -/
private theorem tendsto_sum_mul_jacobiTheta₂ {α ι : Type*} [Fintype ι] {l : Filter α}
    {τ : α → ℂ} (hτ : Tendsto τ l (comap im atTop)) (w z : ι → ℂ) :
    Tendsto (fun t ↦ ∑ r, w r * jacobiTheta₂ (z r) (τ t)) l (𝓝 (∑ r, w r)) := by
  simpa only [mul_one, Function.comp_def] using
    tendsto_finsetSum Finset.univ fun r _ ↦
      ((tendsto_jacobiTheta₂_comap_im_atTop (z r)).comp hτ).const_mul (w r)

/-- **The theta function at a rational cusp.** For an integer `m` and a positive integer `N` with
`mN` even, `√t θ(-m/N + it) → G(m, N) / N` as `t → 0⁺`. -/
theorem tendsto_sqrt_mul_jacobiTheta_neg_intCast_div_add_I_mul (m : ℤ) (N : ℕ) [NeZero N]
    (heven : Even (m * N)) :
    Tendsto (fun t : ℝ ↦ (√t : ℂ) * jacobiTheta (-m / N + I * t)) (𝓝[>] 0)
      (𝓝 (thetaGaussSum m N / N)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- The phases of `G(m, N)`.
  have hG : thetaGaussSum m N / N =
      (N : ℂ)⁻¹ * ∑ r : Fin N, cexp (-m * π * I * (r : ℕ) ^ 2 / N) := by
    rw [← Int.cast_neg, ← thetaGaussSum_neg_eq_sum_fin, neg_neg, div_eq_inv_mul]
  -- For `t > 0`, the residue-class splitting at `a = -m`, `δ = it` writes the left side as a
  -- finite sum of theta values at `θ₂(r/N, i/(N²t))`.
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (N : ℂ)⁻¹ * ∑ r : Fin N, cexp (-m * π * I * (r : ℕ) ^ 2 / N) *
      jacobiTheta₂ ((r : ℕ) / N) (I / ((((N : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ))) =
        (√t : ℂ) * jacobiTheta (-m / N + I * t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hst : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
    have hroot : (-I * ((N : ℂ) ^ 2 * (I * t))) ^ (1 / 2 : ℂ) = N * √t := by
      have hsq : (N * (√t : ℂ)) ^ 2 = -I * ((N : ℂ) ^ 2 * (I * t)) := by
        rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le]
        linear_combination ((N : ℂ) ^ 2 * t) * I_sq
      rw [← hsq, one_div]
      exact sq_cpow_two_inv (by simpa using mul_pos hNpos (Real.sqrt_pos.2 ht))
    have harg : -1 / ((N : ℂ) ^ 2 * (I * t)) = I / ((((N : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ)) := by
      push_cast
      field_simp
      linear_combination -I_sq
    have h := jacobiTheta_intCast_div_add (-m) N (by rw [neg_mul]; exact heven.neg) (I * t)
    rw [hroot, harg, Int.cast_neg] at h
    rw [h]
    field_simp
  rw [hG]
  refine Tendsto.congr' heq (Tendsto.const_mul _ ?_)
  simpa only [zero_add] using tendsto_sum_mul_jacobiTheta₂
    (tendsto_add_I_div_nhdsGT_zero 0 (pow_pos hNpos 2))
    (fun r : Fin N ↦ cexp (-m * π * I * (r : ℕ) ^ 2 / N)) (fun r ↦ (r : ℕ) / N)

/-- The inverted rational cusp and its transformed theta argument. -/
private theorem theta_cusp_inversion (m n : ℕ) [NeZero m] [NeZero n] {t : ℝ} (ht : 0 < t)
    {τ δ : ℂ} (hτ : τ = -(m : ℂ) / n + I * t) (hδ : δ = -1 / τ - n / m) :
    (m : ℂ) ^ 2 * δ = -((m : ℂ) * n) * I * t / τ ∧
      -1 / ((m : ℂ) ^ 2 * δ) =
        1 / ((m : ℂ) * n) + I / ((((n : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hτ0 : τ ≠ 0 := fun h ↦ by
    have himτ : τ.im = t := by simp [hτ, Complex.div_im]
    exact ht.ne' (by simpa only [himτ, Complex.zero_im] using congrArg im h)
  have hq : -(m : ℂ) + I * n * t ≠ 0 := fun h ↦ hmC <| by
    simpa using congrArg re h
  obtain ⟨h₁, h₂⟩ := Complex.neg_inv_div_add_I_mul (neg_ne_zero.2 hmC) hnC htC hq
  have hw : -(-(m : ℂ) / n) + I * ((-(m : ℂ)) ^ 2 / ((n : ℂ) ^ 2 * t)) ≠ 0 := by
    have hre : (-(-(m : ℂ) / n) +
        I * ((-(m : ℂ)) ^ 2 / ((n : ℂ) ^ 2 * t))).re = (m : ℝ) / n := by
      simp [← ofReal_natCast, ← ofReal_pow, ← ofReal_mul, ← ofReal_div, neg_div]
    exact fun h ↦ (div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
      (Nat.cast_ne_zero.2 (NeZero.ne n))) (by simpa only [hre, zero_re] using congrArg re h)
  have hδeq : δ = -(-(-(m : ℂ) / n) +
      I * ((-(m : ℂ)) ^ 2 / ((n : ℂ) ^ 2 * t)))⁻¹ := by
    rw [hδ, hτ, neg_div, one_div, h₁, neg_div_neg_eq]
    ring
  have hδ' : (m : ℂ) ^ 2 * δ = -((m : ℂ) * n) * I * t / τ := by
    rw [← hδeq, ← hτ] at h₂
    field_simp at h₂ ⊢
    linear_combination -I * h₂ + (τ * (m : ℂ) * δ) * I_sq
  have harg : -1 / ((m : ℂ) ^ 2 * δ) =
      1 / ((m : ℂ) * n) + I / ((((n : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ)) := by
    rw [hδeq]
    push_cast
    field_simp
  exact ⟨hδ', harg⟩

/-- The theta function at `τ = -m/n + it` after the functional equation: `-1/τ` lies near the
cusp `n/m`, and the residue-class splitting there gives, for `t > 0`, a finite sum of theta values
`θ₂(r/m, 1/(mn) + i/(n²t))` with a prefactor continuous in `t`. -/
private theorem eventually_sqrt_mul_jacobiTheta_neg_div_add_I_mul_eq (m n : ℕ) [NeZero m]
    [NeZero n] (heven : Even (m * n)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (√t : ℂ) * jacobiTheta (-(m : ℂ) / n + I * t) =
      1 / ((-I * (-(m : ℂ) / n + I * t)) ^ (1 / 2 : ℂ) *
        (-((m : ℂ) * n) / (-(m : ℂ) / n + I * t)) ^ (1 / 2 : ℂ)) *
      ∑ r : Fin m, cexp (n * π * I * (r : ℕ) ^ 2 / m) *
        jacobiTheta₂ ((r : ℕ) / m)
          (1 / ((m : ℂ) * n) + I / ((((n : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ))) := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  set τ : ℂ := -(m : ℂ) / n + I * t with hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by
    have him := congrArg im h
    have himτ : τ.im = t := by simp [hτ, Complex.div_im]
    exact ht.ne' (by simpa only [himτ, Complex.zero_im] using him)
  -- `-1/τ = n/m + δ` with `m²δ = -mnit/τ`.
  set δ : ℂ := -1 / τ - n / m with hδ
  obtain ⟨hδ', harg⟩ := theta_cusp_inversion m n ht hτ hδ
  clear_value δ τ
  have hroot_arg : -I * (-((m : ℂ) * n) * I * t / τ) =
      (t : ℂ) * (-((m : ℂ) * n) / τ) := by
    linear_combination ((m : ℂ) * n * t / τ) * I_sq
  have hcusp : (n : ℂ) / m + δ = -1 / τ := by rw [hδ]; ring
  have hroot : (-I * ((m : ℂ) ^ 2 * δ)) ^ (1 / 2 : ℂ) =
      (√t : ℂ) * (-((m : ℂ) * n) / τ) ^ (1 / 2 : ℂ) := by
    rw [hδ', hroot_arg, ofReal_mul_cpow ht.le,
      ← ofReal_sqrt_eq_cpow ht.le]
  have hθ := jacobiTheta_intCast_div_add n m (by exact_mod_cast (Nat.mul_comm m n ▸ heven)) δ
  rw [Int.cast_natCast, hcusp, harg, hroot] at hθ
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, exp_zero, mul_one]
  rw [← jacobiTheta_eq_jacobiTheta₂, hθ]
  have hs0 : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  field_simp

/-- The limit of `√t θ(-m/n + it)` as `t → 0⁺` computed through the functional equation: it is
`G(-n, m)` divided by the limits `(im/n)^{1/2}` and `(n²)^{1/2}` of the two principal square roots
of `eventually_sqrt_mul_jacobiTheta_neg_div_add_I_mul_eq`. -/
private theorem tendsto_sqrt_mul_jacobiTheta_neg_div_add_I_mul_nhds_mul_thetaGaussSum
    (m n : ℕ) [NeZero m] [NeZero n] (heven : Even (m * n)) :
    Tendsto (fun t : ℝ ↦ (√t : ℂ) * jacobiTheta (-(m : ℂ) / n + I * t)) (𝓝[>] 0)
      (𝓝 (1 / ((-I * (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) * n) * thetaGaussSum (-(n : ℤ)) m)) := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  -- The point `τ = -m/n + it` tends to `-m/n`, and both square roots are continuous there.
  have hτ : Tendsto (fun t : ℝ ↦ -(m : ℂ) / n + I * t) (𝓝[>] 0) (𝓝 (-(m : ℂ) / n)) := by
    have h : Continuous fun t : ℝ ↦ -(m : ℂ) / n + I * t := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  have hτ0 : -(m : ℂ) / n ≠ 0 := div_ne_zero (neg_ne_zero.2 hmC) hnC
  have hu : -I * (-(m : ℂ) / n) ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inr ?_)
    simp [← ofReal_natCast, ← ofReal_neg, ← ofReal_div, NeZero.ne m, NeZero.ne n]
  have hdenom : -((m : ℂ) * n) / (-(m : ℂ) / n) = (n : ℂ) ^ 2 := by field_simp
  have hv : -((m : ℂ) * n) / (-(m : ℂ) / n) ∈ slitPlane := by
    rw [hdenom, ← ofReal_natCast, ← ofReal_pow]
    exact mem_slitPlane_iff.2 (Or.inl (by rw [ofReal_re]; exact sq_pos_of_pos hnR))
  have hroot : (-((m : ℂ) * n) / (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) = n := by
    rw [hdenom, one_div]
    exact sq_cpow_two_inv (by simpa using hnR)
  have hcoef := tendsto_const_nhds (x := (1 : ℂ)).div
    ((((continuousAt_cpow_const (b := 1 / 2) hu).tendsto.comp (hτ.const_mul (-I)))).mul
      ((continuousAt_cpow_const (b := 1 / 2) hv).tendsto.comp (tendsto_const_nhds.div hτ hτ0)))
    (mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hu)))
      (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hv))))
  -- The theta values in the finite sum tend to `1`.
  have hsum := tendsto_sum_mul_jacobiTheta₂
    (tendsto_add_I_div_nhdsGT_zero (1 / ((m : ℂ) * n)) (pow_pos hnR 2))
    (fun r : Fin m ↦ cexp (n * π * I * (r : ℕ) ^ 2 / m)) (fun r ↦ (r : ℕ) / m)
  simp only [Function.comp_def] at hcoef
  rw [hroot] at hcoef
  rw [thetaGaussSum_neg_eq_sum_fin, Int.cast_natCast]
  exact (hcoef.mul hsum).congr'
    ((eventually_sqrt_mul_jacobiTheta_neg_div_add_I_mul_eq m n heven).mono fun _ h ↦ h.symm)

/-- **Landsberg–Schaar reciprocity**, extending DLMF 20.11.2 to arbitrary common divisors:
for positive integers `m, n` with `mn` even,
`n^{-1/2} G(m, n) = e^{-πi/4} m^{-1/2} G(-n, m)`, where `G(-n, m) = ∑_{j < m} e^{πi j² n / m}`.
No coprimality is needed. -/
theorem thetaGaussSum_reciprocity {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Even (m * n)) :
    (n : ℂ) ^ (-(1 / 2) : ℂ) * thetaGaussSum m n =
      cexp (-(π * I / 4)) * (m : ℂ) ^ (-(1 / 2) : ℂ) * thetaGaussSum (-(n : ℤ)) m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- Both limits of `√t θ(-m/n + it)` as `t → 0⁺`.
  have hleft := tendsto_sqrt_mul_jacobiTheta_neg_intCast_div_add_I_mul m n (by exact_mod_cast hmn)
  rw [Int.cast_natCast] at hleft
  have heq := tendsto_nhds_unique hleft
    (tendsto_sqrt_mul_jacobiTheta_neg_div_add_I_mul_nhds_mul_thetaGaussSum m n hmn)
  -- The square roots in the limit.
  have hA : (-I * (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) = √m / √n * cexp (π * I / 4) := by
    have harg : -I * (-(m : ℂ) / n) = ((m / n : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, ofReal_mul_I_cpow_one_half, abs_of_pos (by positivity),
      Real.sign_of_pos (by positivity), Real.sqrt_div' _ hnR.le, ofReal_one, mul_one]
    push_cast
    congr 2
    ring
  rw [hA] at heq
  rw [← neg_div, ← ofReal_natCast n, ← ofReal_natCast m,
    ofReal_cpow_neg_one_half (Nat.cast_nonneg n),
    ofReal_cpow_neg_one_half (Nat.cast_nonneg m), exp_neg]
  have hsm : (√m : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hmR).ne'
  have hsn : (√n : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hnR).ne'
  field_simp at heq ⊢
  linear_combination heq

/-- **Gauss's evaluation of the quadratic Gauss sum**: for every natural number `N`,
`∑_{r < N} e^{2πi r²/N} = (1 + i)/2 · (1 + (-i)^N) · √N`. -/
theorem sum_range_cexp_two_pi_I_sq_div (N : ℕ) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) = (1 + I) / 2 * (1 + (-I) ^ N) * √N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have h := thetaGaussSum_reciprocity (m := 2) (by decide) (Nat.pos_of_ne_zero hN) (even_two_mul N)
  have htwo : thetaGaussSum (-(N : ℤ)) 2 = 1 + I ^ N := by
    rw [thetaGaussSum_two_right, zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_I, neg_neg]
  have hsum := (conj_thetaGaussSum 2 N).trans (thetaGaussSum_neg_two_eq_sum_range N)
  have hphase : conj (cexp (-(π * I / 4))) * (√2 : ℂ)⁻¹ = (1 + I) / 2 := by
    rw [← Complex.exp_conj]
    simp only [map_neg, map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]
    have harg : -((π : ℂ) * -I / 4) = π * I / 4 := by ring
    rw [harg, ← Complex.sqrt_two_mul_exp_pi_mul_I_div_four]
    have h2 : (√2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt zero_le_two
    have hinv : (√2 : ℂ)⁻¹ = (√2 : ℂ) / 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_div_assoc, ← pow_two, h2]
      norm_num
    rw [hinv]
    ring
  simp only [Nat.cast_ofNat] at h
  rw [← neg_div, ← ofReal_natCast N, ofReal_cpow_neg_one_half (Nat.cast_nonneg N),
    neg_div, cpow_neg, ofNat_cpow_one_half, htwo] at h
  have hc := congrArg conj h
  simp only [map_mul, map_inv₀, conj_ofReal, map_add, map_one, map_pow, conj_I] at hc
  rw [hsum, hphase] at hc
  have hsN : (√N : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2
    (Nat.pos_of_ne_zero hN))).ne'
  field_simp at hc
  linear_combination hc / 2

/-- **Half of Gauss's quadratic sum of modulus `4M`**:
`∑_{k < 2M} e^{2πi k² / (4M)} = (1 + i) √M`. The summand has period `2M`, so this is half of
the sum over the full range `r < 4M`. -/
theorem sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul (M : ℕ) :
    ∑ k ∈ Finset.range (2 * M), cexp (2 * π * I * ((k : ℂ) ^ 2 / (4 * M))) =
      (1 + I) * √(M : ℝ) := by
  set f : ℕ → ℂ := fun k ↦ cexp (2 * π * I * ((k : ℂ) ^ 2 / (4 * M)))
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  -- The full Gauss sum of modulus `4M` runs over two periods of `f`.
  have hper (k : ℕ) : f (2 * M + k) = f k := by
    have h : 2 * π * I * (((2 * M + k : ℕ) : ℂ) ^ 2 / (4 * M)) =
        2 * π * I * ((k : ℂ) ^ 2 / (4 * M)) + (k + M : ℕ) * (2 * π * I) := by
      push_cast
      field_simp
      ring
    simp only [f, h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hsum : ∑ r ∈ Finset.range (4 * M), cexp (2 * π * I * r ^ 2 / (4 * M : ℕ)) =
      2 * ∑ k ∈ Finset.range (2 * M), f k := by
    have hf (r : ℕ) : cexp (2 * π * I * r ^ 2 / (4 * M : ℕ)) = f r := by
      simp only [f]
      push_cast
      ring_nf
    simp only [hf]
    rw [show 4 * M = 2 * M + 2 * M by ring, Finset.sum_range_add]
    simp only [hper]
    ring
  have hgauss := sum_range_cexp_two_pi_I_sq_div (4 * M)
  have hI : (-I) ^ (4 * M) = 1 := by
    rw [pow_mul, show (-I) ^ 4 = 1 by ring_nf; rw [I_pow_four], one_pow]
  have hsqrt : ((√((4 * M : ℕ) : ℝ) : ℝ) : ℂ) = 2 * √(M : ℝ) := by
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num), h4]
    push_cast
    ring
  rw [hsum, hI, hsqrt] at hgauss
  linear_combination hgauss / 2

end TauCeti
