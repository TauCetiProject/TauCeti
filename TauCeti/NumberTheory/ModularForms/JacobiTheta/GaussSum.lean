/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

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

The proof compares two asymptotic expansions of the Jacobi theta function
`θ(τ) = ∑_n e^{πi n² τ}` (Mathlib's `jacobiTheta`) as `τ` tends to the cusp `2/N`, along the
curve `τ = -1 / (iY - N/2)`, `Y → 0⁺`. Splitting `n` into residue classes modulo `N` and applying
the functional equation `jacobiTheta₂_functional_equation` to each class expresses `θ(τ)` through
the Gauss sum; splitting `n` by parity and applying the functional equation to
`θ(-1/τ) = θ(iY - N/2)` expresses it through `θ(iY)` and `θ(4iY)`. The square roots of the two
functional equations combine to the constant `(1 + i)√N` exactly, so the two expansions give an
identity for every `Y > 0`. As `Y → 0⁺` the theta arguments in this identity, `i/Y`, `i/(4Y)` and
the transformed arguments `1/(2N) + i/(4Y)` of the residue-class series, all tend to `i∞`, so
their theta values tend to `1` (`θ(τ) → 1` as `im τ → ∞`), and the identity becomes the
evaluation. This is the classical theta-function route of Landsberg and Schaar.

The same comparison at the cusp `-m/n`, along `τ = -m/n + it`, `t → 0⁺`, gives the
**Landsberg–Schaar reciprocity** of the Gauss sums `G(m, n) = ∑_{k < n} e^{-πi k² m / n}`: for
positive integers `m, n` with `mn` even,

```text
n^{-1/2} G(m, n) = e^{-πi/4} m^{-1/2} G(-n, m),
```

with principal square roots and no coprimality condition (DLMF 20.11.2). Directly, `√t θ(τ)`
tends to `G(m, n) / n`; through the functional equation, `-1/τ` approaches the cusp `n/m`, and
the same residue-class splitting there gives `G(-n, m)` divided by the limit of the square roots.

## Main definitions

* `TauCeti.thetaGaussSum m n`: the Gauss sum `G(m, n) = ∑_{k < n} e^{-πi k² m / n}`.

## Main results

* `TauCeti.sum_range_cexp_two_pi_I_sq_div`: Gauss's evaluation of the quadratic Gauss sum.
* `TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul`: its half for a modulus `4M`, the
  Gauss sum of the discriminant form of the rank-one lattice `⟨2M⟩`.
* `TauCeti.jacobiTheta_intCast_div_add`: the splitting of `θ(a/N + δ)` into residue classes
  modulo `N`, for `aN` even.
* `TauCeti.tendsto_sqrt_mul_jacobiTheta_neg_intCast_div_add_I_mul`: `√t θ(-m/N + it) → G(m, N)/N`
  as `t → 0⁺`, for `mN` even.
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
open scoped Real

namespace TauCeti

/-- Adding an integer multiple of `2πi` does not change `cexp`. -/
private theorem cexp_add_int_mul_two_pi_I (x : ℂ) (k : ℤ) :
    cexp (x + k * (2 * π * I)) = cexp x := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Splitting `θ(a/N + δ)` into residue classes.** For an integer `a` and a positive integer
`N` with `aN` even, the factor `e^{πi n² a/N}` is constant on the class of `n ≡ r` modulo `N`,
equal to `e^{aπi r²/N}`, and the remaining shifted theta series in `T = N²δ` is transformed by the
functional equation:
`θ(a/N + δ) = (-iN²δ)^{-1/2} ∑_{r < N} e^{aπi r²/N} θ₂(r/N, -1/(N²δ))`.
For `im δ ≤ 0` both sides are the junk value `0`. -/
theorem jacobiTheta_intCast_div_add (a : ℤ) (N : ℕ) [NeZero N] (heven : Even (a * N)) (δ : ℂ) :
    jacobiTheta (a / N + δ) = 1 / (-I * (N ^ 2 * δ)) ^ (1 / 2 : ℂ) *
      ∑ r : Fin N, cexp (a * π * I * (r : ℕ) ^ 2 / N) *
        jacobiTheta₂ ((r : ℕ) / N) (-1 / (N ^ 2 * δ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  set T : ℂ := N ^ 2 * δ with hT
  have hTim : T.im = N ^ 2 * δ.im := by simp [hT, ← ofReal_natCast, ← ofReal_pow]
  have hτim : ((a : ℂ) / N + δ).im = δ.im := by
    rw [add_im, ← ofReal_intCast, ← ofReal_natCast, ← ofReal_div, ofReal_im, zero_add]
  rcases le_or_gt δ.im 0 with hδ | hδ
  · -- For `im δ ≤ 0` both theta values are the junk value `0`.
    have him : (-1 / T).im ≤ 0 := by
      rw [neg_div, one_div, neg_im, inv_im, neg_div, neg_neg, hTim]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hδ)
        (normSq_nonneg _)
    rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_undef _ (hτim ▸ hδ)]
    simp [jacobiTheta₂_undef _ him]
  have hT0 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 hN) fun h ↦ by simp [h] at hδ
  obtain ⟨b, hb⟩ := heven
  have hb' : (a : ℂ) * N = b + b := by exact_mod_cast hb
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂,
    tsum_int_eq_sum_fin_tsum ((summable_jacobiTheta₂_term_iff _ _).2 (hτim ▸ hδ)) N,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  set x : ℂ := (r : ℕ) / N with hx
  -- Each residue class is a shifted theta series in `T`, to which the functional equation applies.
  have hterm (q : ℤ) : jacobiTheta₂_term (q * N + (r : ℕ)) 0 (a / N + δ) =
      cexp (a * π * I * (r : ℕ) ^ 2 / N) * cexp (π * I * T * x ^ 2) *
        jacobiTheta₂_term q (T * x) T := by
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add, ← Complex.exp_add,
      ← cexp_add_int_mul_two_pi_I _ (-(b * q ^ 2 + a * q * (r : ℕ)))]
    congr 1
    rw [hT, hx]
    push_cast
    field_simp
    linear_combination ((q : ℂ) ^ 2 * N) * hb'
  rw [tsum_congr hterm, tsum_mul_left, ← jacobiTheta₂, jacobiTheta₂_functional_equation,
    mul_div_cancel_left₀ _ hT0]
  have hcancel : cexp (π * I * T * x ^ 2) * cexp (-π * I * (T * x) ^ 2 / T) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    field_simp
    ring
  linear_combination (1 / (-I * T) ^ (1 / 2 : ℂ) * cexp (a * π * I * (r : ℕ) ^ 2 / N) *
    jacobiTheta₂ x (-1 / T)) * hcancel

/-- The principal square root of `w ^ 2` is `w` when `w` lies in the right half-plane. -/
private theorem cpow_one_div_two_eq_of_sq {w z : ℂ} (h : w ^ 2 = z) (hw : 0 < w.re) :
    z ^ (1 / 2 : ℂ) = w := by
  rw [← h, one_div]
  exact sq_cpow_two_inv hw

/-- If `N² (τ - 2/N) = -2NY / u`, `s² = u`, `0 < re s` and `0 ≤ im s`, then the
principal square root of `-i · N² (τ - 2/N)` is `(1 + i)√(NY) / s`. -/
private theorem cpow_one_div_two_neg_I_mul_sq_mul_sub {N : ℕ} {Y : ℝ} {u s τ : ℂ}
    (hNpos : (0 : ℝ) < N) (hY : 0 < Y) (hs2 : s ^ 2 = u)
    (hsre : 0 < s.re) (hsim : 0 ≤ s.im)
    (hT : (N : ℂ) ^ 2 * (τ - 2 / N) = -(2 * N * Y) / u) :
    (-I * ((N : ℂ) ^ 2 * (τ - 2 / N))) ^ (1 / 2 : ℂ) = (1 + I) * √(N * Y) * s⁻¹ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  have hu0 : u ≠ 0 := hs2 ▸ pow_ne_zero 2 hs0
  have hnormSq : 0 < normSq s := normSq_pos.2 hs0
  refine cpow_one_div_two_eq_of_sq ?_ ?_
  · rw [mul_pow, mul_pow, inv_pow, hs2, ← ofReal_pow, Real.sq_sqrt (by positivity), hT]
    field_simp
    push_cast
    linear_combination ((N : ℂ) * Y) * I_sq
  · rw [mul_comm (1 + I), mul_assoc, re_ofReal_mul]
    refine mul_pos (Real.sqrt_pos.2 (by positivity)) ?_
    have : ((1 + I) * s⁻¹).re = (s.re + s.im) / normSq s := by
      simp only [mul_re, add_re, add_im, one_re, one_im, I_re, I_im, inv_re, inv_im]
      ring
    rw [this]
    positivity

/-- For `s² = u` with `s` in the right half-plane, the square root arising
from the second functional equation at `τ = i / u` is `s⁻¹`. -/
private theorem cpow_one_div_two_neg_I_mul_eq_inv {u s τ : ℂ} (hs2 : s ^ 2 = u)
    (hsre : 0 < s.re) (hτ : τ = I / u) :
    (-I * τ) ^ (1 / 2 : ℂ) = s⁻¹ := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  have hu0 : u ≠ 0 := hs2 ▸ pow_ne_zero 2 hs0
  refine cpow_one_div_two_eq_of_sq ?_ ?_
  · rw [inv_pow, hs2, hτ]
    field_simp
    simp [I_sq]
  · rw [inv_re]
    exact div_pos hsre (normSq_pos.2 hs0)

/-- The second expansion of `θ(τ)` at `τ = i / (Y + iN/2)`: the functional equation, with the
square root `s⁻¹` identified, gives `θ(τ) = s · θ(iY - N/2)`. -/
private theorem jacobiTheta_eq_mul_jacobiTheta_I_mul_sub {N : ℕ} {Y : ℝ} {u s τ : ℂ}
    (hu : u = Y + I * (N / 2)) (hτ : τ = I / u)
    (hsqrtτ : (-I * τ) ^ (1 / 2 : ℂ) = s⁻¹) :
    jacobiTheta τ = s * jacobiTheta (I * Y - N / 2) := by
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation, hsqrtτ,
    jacobiTheta_eq_jacobiTheta₂]
  have : -1 / τ = I * Y - N / 2 := by
    rw [hτ, hu]
    field_simp
    linear_combination (-2 * (Y : ℂ)) * I_sq
  simp [this]

/-- The functional equation `jacobiTheta_I_mul` at `4Y`: `θ(4iY) = θ(i/(4Y)) / (2√Y)`. -/
private theorem jacobiTheta_I_mul_four_mul {Y : ℝ} :
    jacobiTheta (I * (4 * Y)) = jacobiTheta (I / (4 * Y)) / (2 * √Y) := by
  have h4 : √(4 * Y) = 2 * √Y := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := jacobiTheta_I_mul (y := 4 * Y)
  rw [h4] at h
  push_cast at h
  exact h

/-- The point `τ = i / u`, `u = Y + i N / 2` with `Y ≠ 0`, at which the two expansions are compared:
`N² (τ - 2 / N) = -2NY / u`, and the argument `-1 / (N² (τ - 2 / N))` of the residue-class
series is `1 / (2N) + i / (4Y)`. -/
private theorem sq_mul_sub_eq_and_neg_one_div_eq (N : ℕ) [NeZero N] {Y : ℝ} (hY : Y ≠ 0)
    {u τ : ℂ} (hu : u = Y + I * (N / 2)) (hτ : τ = I / u) :
    (N : ℂ) ^ 2 * (τ - 2 / N) = -(2 * N * Y) / u ∧
      -1 / ((N : ℂ) ^ 2 * (τ - 2 / N)) = 1 / (2 * N) + I / (4 * Y) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.2 hY
  have hure : u.re = Y := by simp [hu]
  have hu0 : u ≠ 0 := fun h ↦ hY (by rw [← hure, h, zero_re])
  have hT : (N : ℂ) ^ 2 * (τ - 2 / N) = -(2 * N * Y) / u := by
    rw [hτ, eq_div_iff hu0]
    field_simp
    rw [hu]
    ring
  refine ⟨hT, ?_⟩
  rw [hT, hu]
  field_simp
  ring

/-- The two expansions of `θ(τ)` at `τ = -1 / (iY - N/2)`, equated. The square roots arising
from the two functional equations combine to the constant `(1 + i)√N`. For `N = 0` or `Y ≤ 0`
both sides are `0`. -/
private theorem sum_mul_jacobiTheta₂_eq (N : ℕ) (Y : ℝ) :
    ∑ r : Fin N, cexp (2 * π * I * (r : ℕ) ^ 2 / N) *
        jacobiTheta₂ ((r : ℕ) / N) (1 / (2 * N) + I / (4 * Y)) =
      √N * (1 + I) * (cexp (-π * I * N / 2) * jacobiTheta (I / Y) +
        (1 - cexp (-π * I * N / 2)) / 2 * jacobiTheta (I / (4 * Y))) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have : NeZero N := ⟨hN0⟩
  rcases le_or_gt Y 0 with hY | hY
  · -- For `Y ≤ 0` all theta values are the junk value `0`.
    have him (c : ℝ) (hc : 0 < c) (w : ℝ) : ((w : ℂ) + I / (c * Y)).im ≤ 0 := by
      rw [add_im, ofReal_im, zero_add, ← ofReal_mul, div_ofReal_im, I_im]
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one (mul_nonpos_of_nonneg_of_nonpos hc.le hY)
    obtain ⟨h1, h4, h⟩ : _ ∧ _ ∧ _ :=
      ⟨him 1 one_pos 0, him 4 four_pos 0, him 4 four_pos (1 / (2 * N))⟩
    push_cast at h1 h4 h
    simp only [zero_add, one_mul] at h1 h4
    simp only [jacobiTheta₂_undef _ h, jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_undef _ h1,
      jacobiTheta₂_undef _ h4, mul_zero, Finset.sum_const_zero, add_zero]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  -- With `u = Y + iN/2`, `s = √u` and `τ = i/u`, `jacobiTheta_intCast_div_add` writes `θ(τ)`
  -- through the Gauss sum with the factor `s / ((1 + i)√(NY))`, and the functional equation at
  -- `τ` writes it as `s · θ(iY - N/2)`. Both square roots are identified by squaring.
  set u : ℂ := Y + I * (N / 2) with hu
  have hure : u.re = Y := by simp [hu]
  have huim : u.im = N / 2 := by simp [hu]
  have huslit : u ∈ slitPlane := Or.inl (by rw [hure]; exact hY)
  set s : ℂ := Complex.sqrt u
  have hs2 : s ^ 2 = u := Complex.sq_sqrt u
  have hsre : 0 < s.re := (Complex.sqrt_re_pos_iff u).2 huslit
  have hsim : 0 ≤ s.im := Complex.sqrt_im_nonneg (by rw [huim]; positivity)
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hsre
  -- The point `τ = i / u` has `-1 / τ = iY - N/2`, and `τ - 2/N` scaled by `N²` is `-2NY / u`.
  set τ : ℂ := I / u with hτ
  obtain ⟨hT, hTinv⟩ := sq_mul_sub_eq_and_neg_one_div_eq N hY.ne' hu hτ
  -- The first expansion.
  have hA := jacobiTheta_intCast_div_add 2 N (even_two_mul _) (τ - 2 / N)
  rw [Int.cast_ofNat, add_sub_cancel, hTinv,
    cpow_one_div_two_neg_I_mul_sq_mul_sub hNpos hY hs2 hsre hsim hT] at hA
  -- The second expansion.
  have hF := jacobiTheta_eq_mul_jacobiTheta_I_mul_sub hu hτ
    (cpow_one_div_two_neg_I_mul_eq_inv hs2 hsre hτ)
  have hB := jacobiTheta_sub_natCast_div_two N (τ := I * Y)
  rw [show (4 : ℂ) * (I * Y) = I * (4 * Y) by ring, jacobiTheta_I_mul_four_mul,
    jacobiTheta_I_mul] at hB
  have hI : (1 + I) ≠ 0 := fun h ↦ by simpa using congrArg re h
  have hsN : ((√N : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hNpos).ne'
  have hsY : ((√Y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hY).ne'
  rw [Real.sqrt_mul hNpos.le, ofReal_mul, hF, hB] at hA
  -- What remains is an identity of rational functions in these atoms.
  generalize cexp (-π * I * N / 2) = ω, jacobiTheta (I / Y) = A, jacobiTheta (I / (4 * Y)) = B,
    ∑ r : Fin N, cexp (2 * π * I * (r : ℕ) ^ 2 / N) *
      jacobiTheta₂ ((r : ℕ) / N) (1 / (2 * N) + I / (4 * Y)) = S at hA ⊢
  field_simp at hA
  linear_combination -hA / 2

/-- As `Y → 0⁺`, the point `w + i / (cY)` tends to `i∞`, for `c > 0`. -/
private theorem tendsto_add_I_div_nhdsGT_zero (w : ℂ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun Y : ℝ ↦ w + I / (c * Y)) (𝓝[>] 0) (comap im atTop) := by
  refine tendsto_comap_iff.2 ?_
  have : (fun Y : ℝ ↦ (w + I / (c * Y)).im) = fun Y ↦ w.im + c⁻¹ * Y⁻¹ := by
    ext Y
    rw [add_im, ← ofReal_mul, div_ofReal_im, I_im, one_div, mul_inv]
  rw [Function.comp_def, this]
  exact tendsto_atTop_add_const_left _ _
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.2 hc))

/-- **Gauss's evaluation of the quadratic Gauss sum**: for every natural number `N`,
`∑_{r < N} e^{2πi r²/N} = (1 + i)/2 · (1 + (-i)^N) · √N`. -/
theorem sum_range_cexp_two_pi_I_sq_div (N : ℕ) :
    ∑ r ∈ Finset.range N, cexp (2 * π * I * r ^ 2 / N) = (1 + I) / 2 * (1 + (-I) ^ N) * √N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have : NeZero N := ⟨hN⟩
  set ω : ℂ := cexp (-π * I * N / 2) with hω
  have hω' : ω = (-I) ^ N := by
    rw [hω, ← exp_neg_pi_div_two_mul_I, ← Complex.exp_natCast_mul]
    ring_nf
  -- Let `Y → 0⁺` in the exact identity `sum_mul_jacobiTheta₂_eq`.
  have hθ (c : ℝ) (hc : 0 < c) :
      Tendsto (fun Y : ℝ ↦ jacobiTheta (I / (c * Y))) (𝓝[>] 0) (𝓝 1) :=
    tendsto_jacobiTheta_comap_im_atTop.comp (by
      simpa only [zero_add] using tendsto_add_I_div_nhdsGT_zero 0 hc)
  have hR : Tendsto (fun Y : ℝ ↦ √N * (1 + I) * (ω * jacobiTheta (I / Y) +
      (1 - ω) / 2 * jacobiTheta (I / (4 * Y)))) (𝓝[>] 0)
      (𝓝 (√N * (1 + I) * (ω * 1 + (1 - ω) / 2 * 1))) := by
    have h1 := hθ 1 one_pos
    simp only [ofReal_one, one_mul] at h1
    have h4 := hθ 4 (by norm_num)
    push_cast at h4
    exact ((h1.const_mul ω).add (h4.const_mul _)).const_mul _
  have hL : Tendsto (fun Y : ℝ ↦ ∑ r : Fin N, cexp (2 * π * I * (r : ℕ) ^ 2 / N) *
      jacobiTheta₂ ((r : ℕ) / N) (1 / (2 * N) + I / (4 * Y))) (𝓝[>] 0)
      (𝓝 (∑ r : Fin N, cexp (2 * π * I * (r : ℕ) ^ 2 / N) * 1)) := by
    refine tendsto_finsetSum _ fun r _ ↦ (Tendsto.const_mul _ ?_)
    have h := tendsto_add_I_div_nhdsGT_zero (1 / (2 * N)) (c := 4) (by norm_num)
    push_cast at h
    exact (tendsto_jacobiTheta₂_comap_im_atTop _).comp h
  have heq := tendsto_nhds_unique (hL.congr fun Y ↦ sum_mul_jacobiTheta₂_eq N Y) hR
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ cexp (2 * π * I * r ^ 2 / N))]
  simp only [mul_one] at heq
  rw [heq, ← hω']
  ring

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

/-- `G(-a, N)` as a sum over `Fin N` with the phases `e^{aπi r² / N}` of
`jacobiTheta_intCast_div_add`. -/
theorem thetaGaussSum_neg_eq_sum_fin (a : ℤ) (N : ℕ) :
    thetaGaussSum (-a) N = ∑ r : Fin N, cexp (a * π * I * (r : ℕ) ^ 2 / N) := by
  rw [thetaGaussSum, ← Fin.sum_univ_eq_sum_range (fun k ↦ cexp (-(π * I * k ^ 2 * _ / N)))]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg cexp ?_
  push_cast
  ring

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
  -- finite sum of theta values at `r / N + i / (N² t)`.
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (N : ℂ)⁻¹ * ∑ r : Fin N, cexp (-m * π * I * (r : ℕ) ^ 2 / N) *
      jacobiTheta₂ ((r : ℕ) / N) (I / ((((N : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ))) =
        (√t : ℂ) * jacobiTheta (-m / N + I * t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have hst : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
    have hroot : (-I * ((N : ℂ) ^ 2 * (I * t))) ^ (1 / 2 : ℂ) = N * √t := by
      refine cpow_one_div_two_eq_of_sq ?_ ?_
      · rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le]
        linear_combination ((N : ℂ) ^ 2 * t) * I_sq
      · rw [← ofReal_natCast, ← ofReal_mul, ofReal_re]
        positivity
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
  simpa only [mul_one, zero_add, Function.comp_def] using
    tendsto_finsetSum Finset.univ fun (r : Fin N) _ ↦
      ((tendsto_jacobiTheta₂_comap_im_atTop _).comp
        (tendsto_add_I_div_nhdsGT_zero 0 (pow_pos hNpos 2))).const_mul
          (cexp (-m * π * I * (r : ℕ) ^ 2 / N))

/-- The theta function at `τ = -m/n + it` after the functional equation: `-1/τ` lies near the
cusp `n/m`, and the residue-class splitting there gives, for `t > 0`, a finite sum of theta values
at `r/m + 1/(mn) + i/(n²t)` with a prefactor continuous in `t`. -/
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
    rw [hτ, add_im, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_div, ofReal_im,
      I_mul_im, ofReal_re, zero_add] at him
    exact ht.ne' him
  -- `-1/τ = n/m + δ` with `m²δ = -mnit/τ`.
  set δ : ℂ := -1 / τ - n / m with hδ
  have hnτ : (n : ℂ) * τ = -m + n * I * t := by
    rw [hτ]
    field_simp
  clear_value δ τ
  have hδ' : (m : ℂ) ^ 2 * δ = -((m : ℂ) * n) * I * t / τ := by
    rw [hδ]
    field_simp
    linear_combination -hnτ
  have harg : -1 / ((m : ℂ) ^ 2 * δ) =
      1 / ((m : ℂ) * n) + I / ((((n : ℝ) ^ 2 : ℝ) : ℂ) * (t : ℝ)) := by
    rw [hδ', hτ]
    push_cast
    field_simp
    linear_combination -(m : ℂ) * I_sq
  have hroot : (-I * ((m : ℂ) ^ 2 * δ)) ^ (1 / 2 : ℂ) =
      (√t : ℂ) * (-((m : ℂ) * n) / τ) ^ (1 / 2 : ℂ) := by
    rw [hδ', show -I * (-((m : ℂ) * n) * I * t / τ) = (t : ℂ) * (-((m : ℂ) * n) / τ) by
      linear_combination ((m : ℂ) * n * t / τ) * I_sq, ofReal_mul_cpow ht.le,
      ← ofReal_sqrt_eq_cpow ht.le]
  have hθ := jacobiTheta_intCast_div_add n m (by exact_mod_cast (Nat.mul_comm m n ▸ heven)) δ
  rw [Int.cast_natCast, show (n : ℂ) / m + δ = -1 / τ by rw [hδ]; ring, harg, hroot] at hθ
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation]
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, exp_zero, mul_one]
  rw [← jacobiTheta_eq_jacobiTheta₂, hθ]
  have hs0 : (√t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ht).ne'
  field_simp

/-- The limit of `√t θ(-m/n + it)` as `t → 0⁺` computed through the functional equation: it is
`G(-n, m)` divided by the limits `(im/n)^{1/2}` and `(n²)^{1/2}` of the two principal square roots
of `eventually_sqrt_mul_jacobiTheta_neg_div_add_I_mul_eq`. -/
private theorem tendsto_sqrt_mul_jacobiTheta_neg_div_add_I_mul_inv (m n : ℕ) [NeZero m]
    [NeZero n] (heven : Even (m * n)) :
    Tendsto (fun t : ℝ ↦ (√t : ℂ) * jacobiTheta (-(m : ℂ) / n + I * t)) (𝓝[>] 0)
      (𝓝 (1 / ((-I * (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) * (-((m : ℂ) * n) / (-(m : ℂ) / n)) ^
        (1 / 2 : ℂ)) * thetaGaussSum (-(n : ℤ)) m)) := by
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
  have hv : -((m : ℂ) * n) / (-(m : ℂ) / n) ∈ slitPlane := by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    rw [show -((m : ℂ) * n) / (-(m : ℂ) / n) = ((n : ℝ) ^ 2 : ℝ) by push_cast; field_simp,
      ofReal_re]
    positivity
  have hcoef := tendsto_const_nhds (x := (1 : ℂ)).div
    ((((continuousAt_cpow_const (b := 1 / 2) hu).tendsto.comp (hτ.const_mul (-I)))).mul
      ((continuousAt_cpow_const (b := 1 / 2) hv).tendsto.comp (tendsto_const_nhds.div hτ hτ0)))
    (mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hu)))
      (cpow_ne_zero_iff.2 (Or.inl (slitPlane_ne_zero hv))))
  -- The theta values in the finite sum tend to `1`.
  have hsum := tendsto_finsetSum Finset.univ fun (r : Fin m) _ ↦
    ((tendsto_jacobiTheta₂_comap_im_atTop ((r : ℕ) / m)).comp
      (tendsto_add_I_div_nhdsGT_zero (1 / ((m : ℂ) * n)) (pow_pos hnR 2))).const_mul
        (cexp (n * π * I * (r : ℕ) ^ 2 / m))
  simp only [Function.comp_def, mul_one] at hsum hcoef
  rw [thetaGaussSum_neg_eq_sum_fin, Int.cast_natCast]
  exact (hcoef.mul hsum).congr'
    ((eventually_sqrt_mul_jacobiTheta_neg_div_add_I_mul_eq m n heven).mono fun _ h ↦ h.symm)

/-- **Landsberg–Schaar reciprocity** (DLMF 20.11.2): for positive integers `m, n` with `mn` even,
`n^{-1/2} G(m, n) = e^{-πi/4} m^{-1/2} G(-n, m)`, where `G(-n, m) = ∑_{j < m} e^{πi j² n / m}`.
No coprimality is needed. -/
theorem thetaGaussSum_reciprocity {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Even (m * n)) :
    (n : ℂ) ^ (-(1 / 2) : ℂ) * thetaGaussSum m n =
      cexp (-(π * I / 4)) * (m : ℂ) ^ (-(1 / 2) : ℂ) * thetaGaussSum (-(n : ℤ)) m := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- Both limits of `√t θ(-m/n + it)` as `t → 0⁺`.
  have hleft := tendsto_sqrt_mul_jacobiTheta_neg_intCast_div_add_I_mul m n (by exact_mod_cast hmn)
  rw [Int.cast_natCast] at hleft
  have heq := tendsto_nhds_unique hleft (tendsto_sqrt_mul_jacobiTheta_neg_div_add_I_mul_inv m n hmn)
  -- The square roots in the limit.
  have hA : (-I * (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) = √m / √n * cexp (π * I / 4) := by
    rw [show -I * (-(m : ℂ) / n) = ((m / n : ℝ) : ℂ) * I by push_cast; ring,
      ofReal_mul_I_cpow_one_half, abs_of_pos (by positivity), Real.sign_of_pos (by positivity),
      Real.sqrt_div' _ hnR.le, show (π : ℂ) * ((1 : ℝ) : ℂ) / 4 * I = π * I / 4 by push_cast; ring]
    push_cast
    ring
  have hB : (-((m : ℂ) * n) / (-(m : ℂ) / n)) ^ (1 / 2 : ℂ) = n :=
    cpow_one_div_two_eq_of_sq (by field_simp) (by simpa using hnR)
  have hsqrt (k : ℕ) : (k : ℂ) ^ (-(1 / 2) : ℂ) = (√k : ℂ)⁻¹ := by
    rw [cpow_neg, ← ofReal_natCast, ← ofReal_sqrt_eq_cpow (Nat.cast_nonneg _)]
  rw [hA, hB] at heq
  rw [hsqrt, hsqrt, exp_neg]
  have hsm : (√m : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hmR).ne'
  have hsn : (√n : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hnR).ne'
  field_simp at heq ⊢
  linear_combination heq

end TauCeti
