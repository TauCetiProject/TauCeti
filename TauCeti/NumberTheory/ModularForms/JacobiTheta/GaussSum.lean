/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Quadratic Gauss sums, from the Jacobi theta function

The **Landsberg–Schaar reciprocity** of the quadratic Gauss sums
`G(m, n) = ∑_{k < n} e^{-πi k² m/n}`: for positive integers `m`, `n` with `mn` even,

```text
n^{-1/2} G(m, n) = e^{-πi/4} m^{-1/2} ∑_{k < m} e^{πi k² n/m}.
```

At `(m, n) = (N, 2)` the left side is a two-term sum, and the identity becomes Gauss's evaluation
of the quadratic Gauss sum: for every natural number `N`,

```text
∑_{r = 0}^{N - 1} e^{2πi r² / N} = (1 + i) / 2 · (1 + (-i)^N) · √N,
```

that is `√N`, `0`, `i√N` or `(1 + i)√N` according as `N ≡ 1, 2, 3, 0 (mod 4)` (for `N = 0`
both sides vanish). Mathlib's `gaussSum_sq` determines the square of a quadratic Gauss sum, so only
its sign is new here, and the sign is genuinely archimedean: it depends on the choice of
`e^{2πi/N}` among the primitive `N`-th roots of unity.

The proof compares two asymptotic expansions of the Jacobi theta function
`θ(τ) = ∑_n e^{πi n² τ}` (Mathlib's `jacobiTheta`) at a rational cusp, the classical
theta-function route of Landsberg and Schaar. When `mn` is even the phase `e^{-πi k² m/n}` has
period `n` in `k`, so splitting `θ(-m/n + δ)` into the residue classes modulo `n` and applying the
functional equation `jacobiTheta₂_functional_equation` to each class expresses it through
`G(m, n)` (`TauCeti.jacobiTheta_neg_div_add_eq_sum`). On the vertical line `τ = -m/n + iε` this
expansion gives `n√ε θ(τ) → G(m, n)` as `ε → 0⁺`, since the transformed theta arguments tend to
`i∞`, where every `θ₂(z, ·)` tends to `1`. The functional equation moves `τ` to
`-1/τ = n/m + δ'`, where the same expansion at the cusp `n/m` produces the second Gauss sum. The
first functional equation contributes the principal square root `√(-iτ)`, which tends to
`e^{πi/4} √(m/n)`; the second contributes `√(-i m² δ')`, and after `√ε` is extracted from it the
remaining root `√(-mn/τ)` tends to `n`.

## Main results

* `TauCeti.jacobiTheta_neg_div_add_eq_sum`: the expansion of `θ(-m/n + δ)` through the residue
  classes modulo `n`, when `mn` is even.
* `TauCeti.sum_range_cexp_neg_pi_I_sq_mul_div_reciprocity`: the Landsberg–Schaar reciprocity.
* `TauCeti.sum_range_cexp_two_pi_I_sq_div`: Gauss's evaluation of the quadratic Gauss sum.
* `TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`: its half for a modulus `4M`, the
  Gauss sum of the discriminant form of the rank-one lattice `⟨2M⟩`.

## References

* C. F. Gauss, *Summatio quarumdam serierum singularium* (1811).
* H. Rademacher, *Topics in Analytic Number Theory*, Chapter 9 (the Landsberg–Schaar relation).
* B. C. Berndt, R. J. Evans and K. S. Williams, *Gauss and Jacobi Sums*, Chapter 1.
* K. Chandrasekharan, *Elliptic Functions*, Grundlehren 281, Springer, 1985, Ch. IX §1, Theorem 1
  and Corollary 2.
* NIST *Digital Library of Mathematical Functions*, equation 20.11.2.
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

/-- Adding an integer multiple of `2πi` does not change `cexp`. -/
private theorem cexp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) :
    cexp (x + k * (2 * π * I)) = cexp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The expansion of `θ` at the cusp `-m/n`.** For an integer `m` and a positive integer `n`
with `mn` even,
`θ(-m/n + δ) = (-i n² δ)^{-1/2} ∑_{r < n} e^{-πi r² m/n} θ₂(r/n, -1/(n² δ))`
(for `im δ ≤ 0` both sides vanish).
As `δ → 0` with `im (-1/(n² δ)) → ∞`, each `θ₂(r/n, -1/(n² δ))` tends to `1`, so the quadratic
Gauss sum `∑_{r < n} e^{-πi r² m/n}` governs the growth of `θ` at the cusp. -/
theorem jacobiTheta_neg_div_add_eq_sum (m : ℤ) (n : ℕ) [NeZero n] (hmn : Even (m * n)) (δ : ℂ) :
    jacobiTheta (-m / n + δ) = 1 / (-I * (n ^ 2 * δ)) ^ (1 / 2 : ℂ) *
      ∑ r : Fin n, cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) *
        jacobiTheta₂ ((r : ℕ) / n) (-1 / (n ^ 2 * δ)) := by
  have hτim : (-m / n + δ : ℂ).im = δ.im := by simp
  rcases le_or_gt δ.im 0 with hδ | hδ
  · -- Both sides vanish: `-1 / (n² δ)` lies in the closed lower half-plane with `δ`.
    have him : (-1 / ((n : ℂ) ^ 2 * δ)).im ≤ 0 := by
      rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (normSq_nonneg _)
      rw [← ofReal_natCast, ← ofReal_pow, im_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hδ
    rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_undef _ (hτim ▸ hδ),
      Finset.sum_eq_zero fun r _ ↦ by rw [jacobiTheta₂_undef _ him, mul_zero], mul_zero]
  obtain ⟨t, ht⟩ := hmn
  have ht' : (t : ℂ) = m * n / 2 := by
    have : (m : ℂ) * n = t + t := by exact_mod_cast ht
    linear_combination -this / 2
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hδ0 : δ ≠ 0 := fun h ↦ by simp [h] at hδ
  set T : ℂ := n ^ 2 * δ with hT
  have hT0 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN) hδ0
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂,
    ((summable_jacobiTheta₂_term_iff _ _).2 (hτim ▸ hδ)).tsum_int_eq_sum_fin_tsum n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set a : ℂ := (r : ℕ) / n with ha
  -- Each residue class is a shifted theta series in `T`, to which the functional equation applies;
  -- the parity of `mn` makes the discarded phase an integer multiple of `2πi`.
  have hterm (q : ℤ) : jacobiTheta₂_term (q * n + (r : ℕ)) 0 (-m / n + δ) =
      cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) * cexp (π * I * T * a ^ 2) *
        jacobiTheta₂_term q (T * a) T := by
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add,
      ← cexp_add_int_mul_two_pi_I _ (q ^ 2 * t + q * (r : ℕ) * m)]
    congr 1
    rw [hT, ha]
    push_cast
    rw [ht']
    field_simp
    ring
  rw [tsum_congr hterm, tsum_mul_left, ← jacobiTheta₂, jacobiTheta₂_functional_equation,
    mul_div_cancel_left₀ _ hT0]
  have hcancel : cexp (π * I * T * a ^ 2) * cexp (-π * I * (T * a) ^ 2 / T) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  linear_combination (1 / (-I * T) ^ (1 / 2 : ℂ) * cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) *
    jacobiTheta₂ a (-1 / T)) * hcancel

/-- The principal square root of `w ^ 2` is `w` when `w` lies in the right half-plane. -/
private theorem cpow_one_div_two_eq_of_sq {w z : ℂ} (h : w ^ 2 = z) (hw : 0 < w.re) :
    z ^ (1 / 2 : ℂ) = w := by
  rw [← h, one_div]
  exact sq_cpow_two_inv hw

/-- The principal square root of a natural number `k`, as a complex power, is the real `√k`. -/
private theorem natCast_cpow_one_div_two (k : ℕ) : (k : ℂ) ^ (1 / 2 : ℂ) = √(k : ℝ) := by
  simpa using (ofReal_sqrt_eq_cpow (Nat.cast_nonneg (α := ℝ) k)).symm

/-- A combination of the values `θ₂(r/n, τ)`, `r < n`, tends to the sum of its coefficients as
`im τ → ∞`. -/
private theorem tendsto_sum_mul_jacobiTheta₂ {α : Type*} {l : Filter α} {τ : α → ℂ}
    (hτ : Tendsto τ l (comap im atTop)) (n : ℕ) (c : Fin n → ℂ) :
    Tendsto (fun x ↦ ∑ r : Fin n, c r * jacobiTheta₂ ((r : ℕ) / n) (τ x)) l
      (𝓝 (∑ r : Fin n, c r)) := by
  simpa using tendsto_finsetSum Finset.univ fun r _ ↦
    ((tendsto_jacobiTheta₂_comap_im_atTop _).comp hτ).const_mul (c r)

/-- The expansion `jacobiTheta_neg_div_add_eq_sum` on the vertical line above `-m/n`:
for `ε > 0`, `θ(-m/n + iε) = (n√ε)⁻¹ ∑_{r < n} e^{-πi r² m/n} θ₂(r/n, i/(n²ε))`. -/
private theorem jacobiTheta_neg_div_add_I_mul (m : ℤ) (n : ℕ) [NeZero n] (hmn : Even (m * n))
    {ε : ℝ} (hε : 0 < ε) :
    jacobiTheta (-m / n + I * ε) = 1 / (n * √ε) *
      ∑ r : Fin n, cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) *
        jacobiTheta₂ ((r : ℕ) / n) (I / (n ^ 2 * ε)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  have hsqrt : (-I * (n ^ 2 * (I * ε))) ^ (1 / 2 : ℂ) = n * √ε := by
    refine cpow_one_div_two_eq_of_sq ?_ ?_
    · rw [mul_pow, ← ofReal_pow, Real.sq_sqrt hε.le]
      linear_combination ((n : ℂ) ^ 2 * ε) * I_sq
    · rw [← ofReal_natCast, re_ofReal_mul, ofReal_re]
      exact mul_pos hn (Real.sqrt_pos.2 hε)
  rw [jacobiTheta_neg_div_add_eq_sum m n hmn, hsqrt,
    show -1 / ((n : ℂ) ^ 2 * (I * ε)) = I / (n ^ 2 * ε) by
      field_simp
      linear_combination -I_sq]

/-- The second expansion of `θ(-m/n + iε)`: the functional equation moves it to
`-1/(-m/n + iε) = n/m + δ'`, at which `jacobiTheta_neg_div_add_eq_sum` applies with the roles of
`m` and `n` exchanged. -/
private theorem jacobiTheta_neg_div_add_I_mul_eq_inv {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Even (m * n)) {ε : ℝ} (hε : 0 < ε) :
    jacobiTheta (-m / n + I * ε) = 1 / (-I * (-m / n + I * ε)) ^ (1 / 2 : ℂ) *
      (1 / (√ε * (-(m * n) / (-m / n + I * ε)) ^ (1 / 2 : ℂ)) *
        ∑ r : Fin m, cexp (π * I * (r : ℕ) ^ 2 * n / m) *
          jacobiTheta₂ ((r : ℕ) / m) (1 / (m * n) + I / (n ^ 2 * ε))) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hε0 : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε.ne'
  set τ : ℂ := -m / n + I * ε with hτ
  have hτim : τ.im = ε := by simp [hτ]
  have hτ0 : τ ≠ 0 := fun h ↦ hε.ne' (by rw [← hτim, h, zero_im])
  clear_value τ
  -- The point `-1/τ = n/m + δ'`, with `δ' = -1/τ - n/m`.
  set δ : ℂ := -1 / τ - n / m with hδ
  have hmτ : (m : ℂ) + n * τ = n * I * ε := by
    rw [hτ]
    field_simp
    ring
  have hm2δ : (m : ℂ) ^ 2 * δ = -(m * n * I * ε) / τ := by
    rw [hδ, eq_div_iff hτ0]
    field_simp
    linear_combination -hmτ
  have hδ' : -1 / τ = -((-n : ℤ) : ℂ) / m + δ := by
    rw [hδ]
    push_cast
    ring
  have hnm : Even ((-n : ℤ) * m) := by
    rw [neg_mul, even_neg, mul_comm]
    exact_mod_cast hmn
  have hθ : jacobiTheta τ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
    simpa [jacobiTheta_eq_jacobiTheta₂] using jacobiTheta₂_functional_equation 0 τ
  rw [hθ, hδ', jacobiTheta_neg_div_add_eq_sum (-n) m hnm, hm2δ]
  have hsqrt : (-I * (-(m * n * I * ε) / τ)) ^ (1 / 2 : ℂ) =
      √ε * (-(m * n) / τ) ^ (1 / 2 : ℂ) := by
    rw [show -I * (-(m * n * I * ε) / τ) = (ε : ℂ) * (-(m * n) / τ) by
        rw [mul_div_assoc', mul_div_assoc']
        congr 1
        linear_combination ((m : ℂ) * n * ε) * I_sq,
      ofReal_mul_cpow hε.le, ← ofReal_sqrt_eq_cpow hε.le]
  have harg : -1 / (-(m * n * I * ε) / τ) = 1 / (m * n) + I / (n ^ 2 * ε) := by
    rw [hτ]
    field_simp
    linear_combination (-(m : ℂ)) * I_sq
  rw [hsqrt, harg]
  congr 2
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  push_cast
  ring_nf

/-- The two expansions of `θ(-m/n + iε)` compared: the Gauss-sum expansion at the cusp `-m/n`,
multiplied by `n√ε`, equals the expansion obtained through the functional equation. -/
private theorem sum_mul_jacobiTheta₂_I_div_eq {m n : ℕ} [NeZero m] [NeZero n]
    (hmn : Even (m * n)) {ε : ℝ} (hε : 0 < ε) :
    ∑ r : Fin n, cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) *
        jacobiTheta₂ ((r : ℕ) / n) (I / (n ^ 2 * ε)) =
      n * (1 / (-I * (-m / n + I * ε)) ^ (1 / 2 : ℂ)) *
        (1 / (-(m * n) / (-m / n + I * ε)) ^ (1 / 2 : ℂ)) *
        ∑ r : Fin m, cexp (π * I * (r : ℕ) ^ 2 * n / m) *
          jacobiTheta₂ ((r : ℕ) / m) (1 / (m * n) + I / (n ^ 2 * ε)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsε := ofReal_sqrt_ne_zero hε
  have h₁ := jacobiTheta_neg_div_add_I_mul m n (by exact_mod_cast hmn) hε
  push_cast at h₁
  have h₂ := jacobiTheta_neg_div_add_I_mul_eq_inv hmn hε
  rw [h₁] at h₂
  generalize ∑ r : Fin n, cexp (-(π * I * (r : ℕ) ^ 2 * m / n)) *
    jacobiTheta₂ ((r : ℕ) / n) (I / (n ^ 2 * ε)) = s₁ at h₂ ⊢
  generalize ∑ r : Fin m, cexp (π * I * (r : ℕ) ^ 2 * n / m) *
    jacobiTheta₂ ((r : ℕ) / m) (1 / (m * n) + I / (n ^ 2 * ε)) = s₂ at h₂ ⊢
  generalize (-I * (-m / n + I * ε)) ^ (1 / 2 : ℂ) = A at h₂ ⊢
  generalize (-(m * n) / (-m / n + I * ε)) ^ (1 / 2 : ℂ) = X at h₂ ⊢
  field_simp at h₂ ⊢
  linear_combination h₂

/-- The factor relating the two expansions of `θ(-m/n + iε)` tends to `e^{-πi/4} √n / √m` as
`ε → 0⁺`, by the continuity of the principal square root at `im/n` and at `n²`. -/
private theorem tendsto_natCast_mul_one_div_cpow_mul_one_div_cpow {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) :
    Tendsto (fun ε : ℝ ↦ n * (1 / (-I * (-m / n + I * ε)) ^ (1 / 2 : ℂ)) *
        (1 / (-(m * n) / (-m / n + I * ε)) ^ (1 / 2 : ℂ))) (𝓝[>] 0)
      (𝓝 (cexp (-(π * I / 4)) * √n / √m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hτ : Tendsto (fun ε : ℝ ↦ -m / n + I * ε) (𝓝[>] 0) (𝓝 (-m / n)) := by
    have : Continuous (fun ε : ℝ ↦ -(m : ℂ) / n + I * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcpow {f : ℝ → ℂ} {z : ℂ} (hf : Tendsto f (𝓝[>] 0) (𝓝 z)) (hz : z ∈ slitPlane) :
      Tendsto (fun ε ↦ 1 / f ε ^ (1 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (1 / z ^ (1 / 2 : ℂ))) :=
    tendsto_const_nhds.div ((continuousAt_cpow_const hz).tendsto.comp hf)
      (by simpa [cpow_eq_zero_iff] using slitPlane_ne_zero hz)
  -- `-iτ(ε) → im/n`, whose principal square root is `√(m/n) e^{πi/4}`.
  have hIm : -I * (-m / n : ℂ) = ((m / n : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hA := hcpow (hτ.const_mul (-I)) (Or.inr (by rw [hIm]; simp [hm'.ne', hn'.ne']))
  rw [hIm, ofReal_mul_I_cpow_one_half, Real.sign_of_pos (by positivity),
    abs_of_pos (by positivity), Real.sqrt_div hm'.le] at hA
  -- `-mn/τ(ε) → n²`, whose principal square root is `n`.
  have hn2 : -(m * n) / (-m / n : ℂ) = n ^ 2 := by
    field_simp
  have hX := hcpow (tendsto_const_nhds.div hτ (by simp [hm.ne', hn.ne']))
    (by rw [hn2]; exact Or.inl (by simpa [← ofReal_natCast, ← ofReal_pow] using by positivity))
  rw [hn2, cpow_one_div_two_eq_of_sq rfl (by simpa using hn')] at hX
  convert (tendsto_const_nhds (x := (n : ℂ))).mul hA |>.mul hX using 2
  have hsm := ofReal_sqrt_ne_zero hm'
  have hsn := ofReal_sqrt_ne_zero hn'
  rw [Complex.exp_neg, show π * I / 4 = π * (1 : ℝ) / 4 * I by push_cast; ring]
  push_cast
  field_simp

/-- **Landsberg–Schaar reciprocity.** For positive integers `m` and `n` with `mn` even,
`n^{-1/2} ∑_{k < n} e^{-πi k² m/n} = e^{-πi/4} m^{-1/2} ∑_{k < m} e^{πi k² n/m}`,
with the principal powers of the positive reals `n` and `m`. No coprimality of `m` and `n` is
needed, but the parity hypothesis is: at `m = n = 1` the left side is `1` and the right side is
`e^{-πi/4}`. -/
theorem sum_range_cexp_neg_pi_I_sq_mul_div_reciprocity {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : Even (m * n)) :
    (n : ℂ) ^ (-(1 / 2) : ℂ) * ∑ k ∈ Finset.range n, cexp (-(π * I * k ^ 2 * m / n)) =
      cexp (-(π * I / 4)) * (m : ℂ) ^ (-(1 / 2) : ℂ) *
        ∑ k ∈ Finset.range m, cexp (π * I * k ^ 2 * n / m) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  -- Let `ε → 0⁺` in `sum_mul_jacobiTheta₂_I_div_eq`: the theta values tend to `1`.
  have hτ₁ : Tendsto (fun ε : ℝ ↦ I / ((n : ℂ) ^ 2 * ε)) (𝓝[>] 0) (comap im atTop) := by
    have h := tendsto_add_I_div_nhdsGT_zero 0 ((n : ℝ) ^ 2) (by positivity)
    push_cast [zero_add] at h
    exact h
  have hτ₂ : Tendsto (fun ε : ℝ ↦ 1 / ((m : ℂ) * n) + I / ((n : ℂ) ^ 2 * ε)) (𝓝[>] 0)
      (comap im atTop) := by
    have h := tendsto_add_I_div_nhdsGT_zero (1 / (m * n)) ((n : ℝ) ^ 2) (by positivity)
    push_cast at h
    exact h
  have heq := tendsto_nhds_unique
    (tendsto_sum_mul_jacobiTheta₂ hτ₁ n fun r ↦ cexp (-(π * I * (r : ℕ) ^ 2 * m / n)))
    (((tendsto_natCast_mul_one_div_cpow_mul_one_div_cpow hm hn).mul
      (tendsto_sum_mul_jacobiTheta₂ hτ₂ m fun r ↦ cexp (π * I * (r : ℕ) ^ 2 * n / m))).congr'
      (eventually_nhdsWithin_of_forall fun ε hε ↦ (sum_mul_jacobiTheta₂_I_div_eq hmn hε).symm))
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cexp (-(π * I * k ^ 2 * m / n))),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ cexp (π * I * k ^ 2 * n / m)), heq, cpow_neg, cpow_neg]
  rw [natCast_cpow_one_div_two, natCast_cpow_one_div_two]
  have hsm := ofReal_sqrt_ne_zero hm'
  have hsn := ofReal_sqrt_ne_zero hn'
  generalize ∑ r : Fin m, cexp (π * I * (r : ℕ) ^ 2 * n / m) = G
  field_simp

/-- **Gauss's evaluation of the quadratic Gauss sum**: for every natural number `N`,
`∑_{r < N} e^{2πi r²/N} = (1 + i)/2 · (1 + (-i)^N) · √N`. For `N > 0` it is the Landsberg–Schaar
reciprocity `sum_range_cexp_neg_pi_I_sq_mul_div_reciprocity` at `(m, n) = (N, 2)`, whose left side
is the two-term sum `2^{-1/2} (1 + e^{-πiN/2})`. -/
theorem sum_range_cexp_two_pi_I_sq_div (N : ℕ) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) = (1 + I) / 2 * (1 + (-I) ^ N) * √N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := sum_range_cexp_neg_pi_I_sq_mul_div_reciprocity hN two_pos ⟨N, by ring⟩
  rw [show Finset.range 2 = Finset.range (1 + 1) from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, cpow_neg, cpow_neg, natCast_cpow_one_div_two,
    natCast_cpow_one_div_two] at h
  have hω : cexp (-(π * I * ((1 : ℕ) : ℂ) ^ 2 * N / ((2 : ℕ) : ℂ))) = (-I) ^ N := by
    rw [← exp_neg_pi_div_two_mul_I, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have he : cexp (-(π * I / 4)) = √2 / 2 * (1 - I) := by
    rw [show -(π * I / 4) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    push_cast
    ring
  have hG : ∑ k ∈ Finset.range N, cexp (π * I * k ^ 2 * ((2 : ℕ) : ℂ) / N) =
      ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) :=
    Finset.sum_congr rfl fun k _ ↦ by push_cast; ring_nf
  rw [hω, he, hG] at h
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt zero_le_two]; simp
  have hs2 := ofReal_sqrt_ne_zero (zero_lt_two (α := ℝ))
  have hsN := ofReal_sqrt_ne_zero (Nat.cast_pos.2 hN : (0 : ℝ) < N)
  generalize ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) = G at h ⊢
  push_cast at h
  simp only [zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, neg_zero, Complex.exp_zero] at h
  field_simp at h
  rw [h2] at h
  linear_combination (-(1 + I) / 4) * h + G / 2 * I_sq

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

