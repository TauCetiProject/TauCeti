/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Lame.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Zeros of Lamé polynomials and Stieltjes' equations

Let `0 < k < 1` and let `sn^s cn^c dn^d P(sn²)` be a Lamé polynomial (`TauCeti.IsLamePolynomial`).
Its polynomial part `P` satisfies the algebraic form of Lamé's equation

  `4ξ(1 − ξ)(1 − k²ξ) P′′ + 2A(ξ) P′ = R(ξ) P`,
  `A(ξ) = (1 + 2s)(1 − ξ)(1 − k²ξ) − (1 + 2c)ξ(1 − k²ξ) − (1 + 2d)k²ξ(1 − ξ)`,

with `R` of degree at most one. This file proves that the zeros of `P` are simple, real and lie in
`(0, 1) ∪ (1, k⁻²)`, that those in `(0, 1)` are as many as the zeros of the Lamé polynomial in
`(0, K)`, and that they satisfy Stieltjes' equations (DLMF 29.12.13)

  `(s/2 + 1/4)/ξₚ + (c/2 + 1/4)/(ξₚ − 1) + (d/2 + 1/4)/(ξₚ − k⁻²) + Σ_{q ≠ p} 1/(ξₚ − ξ_q) = 0`.

## Main results

* `TauCeti.lamePolynomial_zeros`: the zeros of the polynomial part of a Lamé polynomial.

## Implementation notes

The argument is algebraic, over `ℂ`. At a zero `ζ` of multiplicity `j + 1`, writing
`P = (X − ζ)^{j+1} Q` and cancelling `(X − ζ)^j` in the equation gives
`4ξ(1 − ξ)(1 − k²ξ) j(j + 1) Q(ζ) = 0` at `ζ`, so `j = 0` away from `0, 1, k⁻²`; at those three
points the indicial equation `(j + 1)(4G(ζ) j + 2A(ζ)) Q(ζ) = 0`, with `ξ(1 − ξ)(1 − k²ξ) =
(X − ζ) G`, has no solution since the exponents there are `0` and `1/2 − s`, `1/2 − c`,
`1/2 − d`. At a simple zero, `P′′(ζ)/P′(ζ) = 2 Σ_{η ≠ ζ} 1/(ζ − η)`
(`Polynomial.Splits.eval_derivative_eq_eval_mul_sum`), and the equation at `ζ` becomes Stieltjes'
equation. At a zero `ζ` of largest `|Im ζ|`, `Im ζ` times the imaginary part of the equation is a
sum of nonnegative terms, positive unless `Im ζ = 0`, so all zeros are real (the argument of
Stieltjes and Pólya); the equation at the largest (smallest) real zero has a strict sign unless
that zero is below `k⁻²` (above `0`). The count uses that `z ↦ sn² z` maps `(0, K)` increasingly
onto `(0, 1)` (`TauCeti.Real.strictMonoOn_jacobiSn_sq`), where the type factor is positive
(`TauCeti.lameTypeFactor_pos`).

## References

* E. T. Whittaker, G. N. Watson, *A Course of Modern Analysis*, 4th ed., §§23.43, 23.46,
  pp. 558–562.
* G. Dassios, *Ellipsoidal Harmonics*, Cambridge University Press, 2012, §5.1, Propositions
  5.1–5.3, pp. 89–93.
* NIST *Digital Library of Mathematical Functions*, §§29.12(ii)–29.12(iii), 29.12.9–29.12.13.
-/

public section

noncomputable section

open Polynomial Set
open scoped Real

namespace TauCeti

open TauCeti.Real (jacobiSn legendreK)

/-- The leading coefficient `ξ(1 − ξ)(1 − k²ξ)` of the algebraic form of Lamé's equation, over
`ℂ`. -/
private def lameFc (k : ℝ) : ℂ[X] := X * (1 - X) * (1 - C ((k : ℂ) ^ 2) * X)

/-- The coefficient `A(ξ)` of `2P′` in the algebraic form of Lamé's equation, over `ℂ`. -/
private def lameAc (k : ℝ) (s c d : Bool) : ℂ[X] :=
  C (1 + 2 * (s.toNat : ℂ)) * (1 - X) * (1 - C ((k : ℂ) ^ 2) * X) -
    C (1 + 2 * (c.toNat : ℂ)) * X * (1 - C ((k : ℂ) ^ 2) * X) -
    C ((1 + 2 * (d.toNat : ℂ)) * (k : ℂ) ^ 2) * X * (1 - X)

/-- The polynomial part of a Lamé polynomial satisfies, over `ℂ`, the algebraic form
`4ξ(1 − ξ)(1 − k²ξ) P′′ + 2A(ξ) P′ = R(ξ) P` of Lamé's equation for some polynomial `R`. -/
private theorem IsLamePolynomial.exists_ode {k h : ℝ} (hk : k ^ 2 < 1) {n : ℕ} {s c d : Bool}
    {P : ℝ[X]} (hP : IsLamePolynomial n k h s c d P) :
    ∃ R : ℂ[X], 4 * lameFc k * derivative (derivative (P.map (algebraMap ℝ ℂ))) +
      2 * lameAc k s c d * derivative (P.map (algebraMap ℝ ℂ)) = R * P.map (algebraMap ℝ ℂ) := by
  obtain ⟨-, hv⟩ := (isLamePolynomial_iff hk).1 hP
  have hL := congrArg (Polynomial.map (algebraMap ℝ ℂ)) hv.apply_eq_smul
  rw [lamePolynomialOperator_apply, smul_eq_C_mul] at hL
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat,
    Complex.coe_algebraMap] at hL
  refine ⟨C (((s.toNat : ℝ) * (1 + k ^ 2) + c.toNat + d.toNat * k ^ 2 +
      2 * s.toNat * c.toNat + 2 * s.toNat * d.toNat * k ^ 2 : ℝ) : ℂ) +
    C (((((n : ℝ) * (n + 1) - lameTypeDegree s c d * (lameTypeDegree s c d + 1)) * k ^ 2 : ℝ)
      : ℂ)) * X - C (h : ℂ), ?_⟩
  simp only [lameFc, lameAc, derivative_map]
  push_cast at hL ⊢
  linear_combination -hL

/-- Cancelling `(X − ζ)^j` in the algebraic form of Lamé's equation at a zero `ζ` of multiplicity
`j + 1`: with `P = (X − ζ)^{j+1} Q`, `T = (j + 1)Q + (X − ζ)Q′` and `S = jT + (X − ζ)T′`,
`4F S + 2A (X − ζ) T = R (X − ζ)² Q`. -/
private theorem lame_ode_cancel {k : ℝ} {s c d : Bool} {P R Q : ℂ[X]} {ζ : ℂ} {j : ℕ}
    (hode : 4 * lameFc k * derivative (derivative P) + 2 * lameAc k s c d * derivative P = R * P)
    (hPQ : P = (X - C ζ) ^ (j + 1) * Q) :
    4 * lameFc k * (C (j : ℂ) * (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q) +
        (X - C ζ) * derivative (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q)) +
      2 * lameAc k s c d * (X - C ζ) * (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q) =
        R * (X - C ζ) ^ 2 * Q := by
  set Y := X - C ζ
  set T := C ((j : ℂ) + 1) * Q + Y * derivative Q
  have hY : derivative Y = 1 := by simp [Y]
  have hP1 : derivative P = Y ^ j * T := by
    rw [hPQ, derivative_mul, derivative_pow, hY]
    simp only [T, Nat.add_sub_cancel, mul_one, Nat.cast_add, Nat.cast_one, C_add, C_1]
    ring
  have hP2 : Y * derivative (derivative P) =
      Y ^ j * (C (j : ℂ) * T + Y * derivative T) := by
    rw [hP1, derivative_mul, derivative_pow, hY]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      ring
  refine mul_left_cancel₀ (pow_ne_zero j (X_sub_C_ne_zero ζ)) ?_
  linear_combination -4 * lameFc k * hP2 - 2 * lameAc k s c d * Y * hP1 + Y * hode +
    Y * R * hPQ

/-- The indicial equations at the singular points `0, 1, k⁻²` have no root `j ∈ ℕ`: at a zero `ζ`
of `F = ξ(1 − ξ)(1 − k²ξ)`, `F = (X − ζ) G` with `4 G(ζ) j + 2 A(ζ) ≠ 0`. -/
private theorem lame_indicial {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool) {ζ : ℂ}
    (hF : (lameFc k).eval ζ = 0) (j : ℕ) :
    ∃ G : ℂ[X], lameFc k = (X - C ζ) * G ∧
      4 * G.eval ζ * j + 2 * (lameAc k s c d).eval ζ ≠ 0 := by
  have hF' : ζ * (1 - ζ) * (1 - (k : ℂ) ^ 2 * ζ) = 0 := by simpa [lameFc] using hF
  rcases mul_eq_zero.1 hF' with h | h
  · rcases mul_eq_zero.1 h with h | h
    · subst h
      refine ⟨(1 - X) * (1 - C ((k : ℂ) ^ 2) * X), by simp only [lameFc, C_0, sub_zero]; ring, ?_⟩
      have hv : 4 * ((1 - X) * (1 - C ((k : ℂ) ^ 2) * X)).eval 0 * j +
          2 * (lameAc k s c d).eval 0 = ((4 * j + 2 * (1 + 2 * s.toNat) : ℝ) : ℂ) := by
        simp only [lameAc, eval_sub, eval_mul, eval_C, eval_X, eval_one]
        push_cast
        ring
      exact hv ▸ Complex.ofReal_ne_zero.2 (by positivity)
    · obtain rfl : ζ = 1 := by linear_combination -h
      have h1 : (0 : ℝ) < 1 - k ^ 2 := by linarith
      refine ⟨-(X * (1 - C ((k : ℂ) ^ 2) * X)), by simp only [lameFc, map_one]; ring, ?_⟩
      have hv : 4 * (-(X * (1 - C ((k : ℂ) ^ 2) * X))).eval 1 * j +
          2 * (lameAc k s c d).eval 1 =
            (-((1 - k ^ 2) * (4 * j + 2 * (1 + 2 * c.toNat)) : ℝ) : ℂ) := by
        simp only [lameAc, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_neg]
        push_cast
        ring
      exact hv ▸ neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (mul_pos h1 (by positivity)).ne')
  · have hζk : (k : ℂ) ^ 2 * ζ = 1 := by linear_combination -h
    have hζ1 : ζ - 1 ≠ 0 := fun h1 ↦ by
      have hk2 : ((k ^ 2 : ℝ) : ℂ) = 1 := by push_cast; linear_combination hζk - (k : ℂ) ^ 2 * h1
      linarith [Complex.ofReal_eq_one.1 hk2]
    refine ⟨-(C ((k : ℂ) ^ 2)) * X * (1 - X), ?_, ?_⟩
    · have : C ((k : ℂ) ^ 2) * C ζ = 1 := by rw [← C_mul, hζk, C_1]
      simp only [lameFc]
      linear_combination -(X * (1 - X)) * this
    have hv : 4 * (-(C ((k : ℂ) ^ 2)) * X * (1 - X)).eval ζ * j + 2 * (lameAc k s c d).eval ζ =
        (ζ - 1) * ((4 * j + 2 * (1 + 2 * d.toNat) : ℝ) : ℂ) := by
      simp only [lameAc, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_neg]
      push_cast
      linear_combination (-4 * j * (1 - ζ) - 2 * (1 + 2 * (d.toNat : ℂ)) * (1 - ζ) -
        2 * (1 + 2 * (s.toNat : ℂ)) * (1 - ζ) + 2 * (1 + 2 * (c.toNat : ℂ)) * ζ) * hζk
    exact hv ▸ mul_ne_zero hζ1 (Complex.ofReal_ne_zero.2 (by positivity))

/-- At a zero `ζ` of the polynomial part (over `ℂ`), `ξ(1 − ξ)(1 − k²ξ)` does not vanish and the
zero is simple. -/
private theorem lame_root {k : ℝ} (hk : k ^ 2 < 1) {s c d : Bool} {P R : ℂ[X]}
    (hode : 4 * lameFc k * derivative (derivative P) + 2 * lameAc k s c d * derivative P = R * P)
    (hP : P ≠ 0) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    (lameFc k).eval ζ ≠ 0 ∧ rootMultiplicity ζ P = 1 := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP ζ
  have hm := (rootMultiplicity_pos hP).2 hζ
  obtain ⟨j, hj⟩ : ∃ j, rootMultiplicity ζ P = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hj] at hPQ ⊢
  have hQζ : Q.eval ζ ≠ 0 := by rwa [dvd_iff_isRoot] at hQ
  have key := lame_ode_cancel hode hPQ
  -- the indicial equation at a zero of `F = (X − ζ) G`
  have hind : ∀ G : ℂ[X], lameFc k = (X - C ζ) * G →
      ((j : ℂ) + 1) * Q.eval ζ * (4 * G.eval ζ * j + 2 * (lameAc k s c d).eval ζ) = 0 := by
    intro G hG
    rw [hG] at key
    have key' : 4 * G * (C (j : ℂ) * (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q) +
        (X - C ζ) * derivative (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q)) +
        2 * lameAc k s c d * (C ((j : ℂ) + 1) * Q + (X - C ζ) * derivative Q) =
          R * (X - C ζ) * Q :=
      mul_left_cancel₀ (X_sub_C_ne_zero ζ) (by linear_combination key)
    have := congrArg (eval ζ) key'
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
      add_zero, eval_ofNat] at this
    linear_combination this
  have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hF : (lameFc k).eval ζ ≠ 0 := fun hF ↦ by
    obtain ⟨G, hG, hv⟩ := lame_indicial hk s c d hF j
    exact mul_ne_zero (mul_ne_zero hj1 hQζ) hv (hind G hG)
  refine ⟨hF, ?_⟩
  have := congrArg (eval ζ) key
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, mul_zero,
    add_zero, eval_ofNat, eval_pow, zero_pow two_ne_zero] at this
  have hj0 : (j : ℂ) = 0 := by
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    simpa [h4, hF, hj1, hQζ] using this
  simp only [Nat.cast_eq_zero] at hj0
  rw [hj0]

/-- **Stieltjes' equation over `ℂ`.** At a zero `ζ` of the polynomial part,
`(s/2 + 1/4)/ζ + (c/2 + 1/4)/(ζ − 1) + (d/2 + 1/4)/(ζ − k⁻²) + Σ_{η ≠ ζ} 1/(ζ − η) = 0`. -/
private theorem lame_stieltjes {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P R : ℂ[X]}
    (hode : 4 * lameFc k * derivative (derivative P) + 2 * lameAc k s c d * derivative P = R * P)
    (hP : P ≠ 0) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    (((s.toNat : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) / ζ + (((c.toNat : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) / (ζ - 1) +
      (((d.toNat : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) / (ζ - (((k ^ 2)⁻¹ : ℝ) : ℂ)) +
        ((P.roots.erase ζ).map fun η ↦ 1 / (ζ - η)).sum = 0 := by
  obtain ⟨hF, hm⟩ := lame_root hk hode hP hζ
  obtain ⟨Q, hPQ, hQ⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP ζ
  rw [hm, pow_one] at hPQ
  have hQζ : Q.eval ζ ≠ 0 := by rwa [dvd_iff_isRoot] at hQ
  have hroots : P.roots.erase ζ = Q.roots := by
    rw [hPQ, roots_mul (hPQ ▸ hP), roots_X_sub_C, Multiset.singleton_add,
      Multiset.erase_cons_head]
  have hder := (IsAlgClosed.splits Q).eval_derivative_eq_eval_mul_sum hQζ
  rw [hroots]
  set S := (Q.roots.map fun η ↦ 1 / (ζ - η)).sum
  have hev := congrArg (eval ζ) hode
  rw [hPQ] at hev
  simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
    sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    mul_zero, eval_ofNat, add_zero] at hev
  have hkc : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk0
  have hF' : ζ * (1 - ζ) * (1 - (k : ℂ) ^ 2 * ζ) ≠ 0 := by simpa [lameFc] using hF
  have hζ0 : ζ ≠ 0 := fun h ↦ hF' (by rw [h]; ring)
  have hζ1 : ζ - 1 ≠ 0 := fun h ↦ hF' (by rw [show ζ = 1 by linear_combination h]; ring)
  have h1k : 1 - (k : ℂ) ^ 2 * ζ ≠ 0 := fun h ↦ hF' (by rw [h, mul_zero])
  have hmain : 4 * (ζ * (1 - ζ) * (1 - (k : ℂ) ^ 2 * ζ)) * S +
      eval ζ (lameAc k s c d) = 0 := by
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hQζ) ?_
    simp only [lameFc, eval_mul, eval_sub, eval_X, eval_C, eval_one] at hev
    linear_combination hev - 8 * (ζ * (1 - ζ) * (1 - (k : ℂ) ^ 2 * ζ)) * hder
  simp only [lameAc, eval_sub, eval_mul, eval_X, eval_C, eval_one] at hmain
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  refine (mul_eq_zero.1 (?_ : _ * (4 * (ζ * (1 - ζ) * (1 - (k : ℂ) ^ 2 * ζ))) = 0)).resolve_right
    (mul_ne_zero h4 hF')
  have hd : ζ - (((k ^ 2)⁻¹ : ℝ) : ℂ) = -(1 - (k : ℂ) ^ 2 * ζ) / (k : ℂ) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [← hmain, hd]
  generalize 1 - (k : ℂ) ^ 2 * ζ = w at h1k ⊢
  push_cast
  field_simp
  ring

/-- The imaginary part of Stieltjes' equation at a zero `ζ`, multiplied by `−Im ζ`. -/
private theorem lame_stieltjes_im {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P R : ℂ[X]}
    (hode : 4 * lameFc k * derivative (derivative P) + 2 * lameAc k s c d * derivative P = R * P)
    (hP : P ≠ 0) {ζ : ℂ} (hζ : P.IsRoot ζ) :
    (((s.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq ζ +
        ((c.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq (ζ - 1) +
        ((d.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq (ζ - (((k ^ 2)⁻¹ : ℝ) : ℂ))) * ζ.im ^ 2 +
      ((P.roots.erase ζ).map fun η ↦ ζ.im * (ζ.im - η.im) / Complex.normSq (ζ - η)).sum = 0 := by
  have h := congrArg (fun z : ℂ ↦ -ζ.im * z.im) (lame_stieltjes hk0 hk hode hP hζ)
  have hsum (m : Multiset ℂ) : -ζ.im * (m.map fun η ↦ 1 / (ζ - η)).sum.im =
      (m.map fun η ↦ ζ.im * (ζ.im - η.im) / Complex.normSq (ζ - η)).sum := by
    have e := map_multiset_sum Complex.imAddGroupHom (m.map fun η ↦ 1 / (ζ - η))
    rw [Complex.coe_imAddGroupHom] at e
    rw [e, Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun η _ ↦ ?_)
    simp only [Function.comp_apply, one_div, Complex.inv_im, Complex.sub_im]
    ring
  simp only [Complex.add_im, mul_add, hsum, Complex.div_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, zero_sub, Complex.sub_im, Complex.one_im, sub_zero,
    Complex.zero_im, mul_zero] at h
  linear_combination h

/-- All zeros of the polynomial part are real: at a zero of largest `|Im|`, the imaginary part of
Stieltjes' equation is a sum of nonnegative terms, positive unless that imaginary part is `0`. -/
private theorem lame_roots_im {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P R : ℂ[X]}
    (hode : 4 * lameFc k * derivative (derivative P) + 2 * lameAc k s c d * derivative P = R * P)
    {η : ℂ} (hη : η ∈ P.roots) : η.im = 0 := by
  have hP := ne_zero_of_mem_roots hη
  obtain ⟨ζ, hζ, hmax⟩ := P.roots.toFinset.exists_max_image (fun z ↦ z.im ^ 2)
    ⟨η, Multiset.mem_toFinset.2 hη⟩
  simp only [Multiset.mem_toFinset] at hζ hmax
  have h := lame_stieltjes_im hk0 hk hode hP ((mem_roots hP).1 hζ)
  have h0 : 0 ≤ ((P.roots.erase ζ).map fun η ↦
      ζ.im * (ζ.im - η.im) / Complex.normSq (ζ - η)).sum :=
    Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
      have := hmax y (Multiset.mem_of_mem_erase hy)
      exact div_nonneg (by nlinarith [sq_nonneg (ζ.im - y.im)]) (Complex.normSq_nonneg _)
  have hζ0 : ζ.im = 0 := by
    by_contra hne
    have hN (a : ℝ) : 0 < Complex.normSq (ζ - a) :=
      Complex.normSq_pos.2 fun h' ↦ hne (by simpa using congrArg Complex.im h')
    have h1 := hN 0
    have h2 := hN 1
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one] at h1 h2
    have : 0 < (((s.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq ζ +
        ((c.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq (ζ - 1) +
        ((d.toNat : ℝ) / 2 + 1 / 4) / Complex.normSq (ζ - (((k ^ 2)⁻¹ : ℝ) : ℂ))) * ζ.im ^ 2 :=
      mul_pos (add_pos (add_pos (div_pos (by positivity) h1) (div_pos (by positivity) h2))
        (div_pos (by positivity) (hN _))) (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm)
    linarith
  have := hmax η hη
  rw [hζ0] at this
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa using this) (sq_nonneg _))

/-- The algebraic form of Lamé's equation for the complexification of a real polynomial `P`. -/
private abbrev LameOde (k : ℝ) (s c d : Bool) (P : ℝ[X]) (R : ℂ[X]) : Prop :=
  4 * lameFc k * derivative (derivative (P.map (algebraMap ℝ ℂ))) +
    2 * lameAc k s c d * derivative (P.map (algebraMap ℝ ℂ)) = R * P.map (algebraMap ℝ ℂ)

/-- The complex zeros of the polynomial part are the images of its real zeros. -/
private theorem lame_roots_map {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P : ℝ[X]}
    {R : ℂ[X]} (hode : LameOde k s c d P R) :
    (P.map (algebraMap ℝ ℂ)).roots = P.roots.map (algebraMap ℝ ℂ) := by
  classical
  rw [← filter_roots_map_range_eq_map_roots (algebraMap ℝ ℂ).injective, eq_comm,
    Multiset.filter_eq_self]
  intro η hη
  exact ⟨η.re, Complex.ext (by simp) (by simp [lame_roots_im hk0 hk hode hη])⟩

/-- At a real zero `ξ` of the polynomial part, `ξ(1 − ξ)(1 − k²ξ) ≠ 0` and Stieltjes' equation
holds. -/
private theorem lame_real_root {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P : ℝ[X]}
    {R : ℂ[X]} (hode : LameOde k s c d P R) {ξ : ℝ} (hξ : ξ ∈ P.roots) :
    ξ * (1 - ξ) * (1 - k ^ 2 * ξ) ≠ 0 ∧
      ((s.toNat : ℝ) / 2 + 1 / 4) / ξ + ((c.toNat : ℝ) / 2 + 1 / 4) / (ξ - 1) +
        ((d.toNat : ℝ) / 2 + 1 / 4) / (ξ - (k ^ 2)⁻¹) +
        ((P.roots.erase ξ).map fun η ↦ 1 / (ξ - η)).sum = 0 := by
  have hPc := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 (ne_zero_of_mem_roots hξ)
  have hroots := lame_roots_map hk0 hk hode
  have hζ : (P.map (algebraMap ℝ ℂ)).IsRoot (algebraMap ℝ ℂ ξ) :=
    (mem_roots hPc).1 (hroots ▸ Multiset.mem_map_of_mem _ hξ)
  obtain ⟨hF, -⟩ := lame_root hk hode hPc hζ
  have hst := lame_stieltjes hk0 hk hode hPc hζ
  rw [hroots, ← Multiset.map_erase _ (algebraMap ℝ ℂ).injective, Multiset.map_map] at hst
  have hsum := map_multiset_sum Complex.ofRealHom ((P.roots.erase ξ).map fun η ↦ 1 / (ξ - η))
  rw [Multiset.map_map] at hsum
  simp only [lameFc, eval_mul, eval_sub, eval_X, eval_C, eval_one, Complex.coe_algebraMap] at hF
  simp only [Complex.coe_algebraMap, Function.comp_def] at hst
  simp only [Complex.ofRealHom_eq_coe, Function.comp_def] at hsum
  push_cast at hsum
  constructor
  · exact_mod_cast hF
  · rw [← hsum] at hst
    exact_mod_cast hst

/-- The real zeros of the polynomial part are simple, and there are `deg P` of them. -/
private theorem lame_nodup_roots {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P : ℝ[X]}
    {R : ℂ[X]} (hode : LameOde k s c d P R) :
    P.roots.Nodup ∧ P.roots.card = P.natDegree := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hPc := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 hP
  have hroots := lame_roots_map hk0 hk hode
  refine ⟨Multiset.Nodup.of_map (algebraMap ℝ ℂ) (hroots ▸ ?_), ?_⟩
  · refine Multiset.nodup_iff_count_le_one.2 fun ζ ↦ ?_
    rw [count_roots]
    by_cases hζ : (P.map (algebraMap ℝ ℂ)).IsRoot ζ
    · exact (lame_root hk hode hPc hζ).2.le
    · rw [rootMultiplicity_eq_zero hζ]
      exact zero_le_one
  · rw [← Multiset.card_map (algebraMap ℝ ℂ), ← hroots,
      splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_map]

/-- The real zeros of the polynomial part lie in `(0, 1) ∪ (1, k⁻²)`: Stieltjes' equation has a
strict sign at a largest zero `≥ k⁻²` and at a smallest zero `≤ 0`. -/
private theorem lame_roots_mem {k : ℝ} (hk0 : k ≠ 0) (hk : k ^ 2 < 1) {s c d : Bool} {P : ℝ[X]}
    {R : ℂ[X]} (hode : LameOde k s c d P R) {ξ : ℝ} (hξ : ξ ∈ P.roots) :
    ξ ∈ Ioo 0 1 ∪ Ioo 1 (k ^ 2)⁻¹ := by
  have hne : P.roots.toFinset.Nonempty := ⟨ξ, Multiset.mem_toFinset.2 hξ⟩
  obtain ⟨ξ₁, h₁, hmax⟩ := P.roots.toFinset.exists_max_image id hne
  obtain ⟨ξ₂, h₂, hmin⟩ := P.roots.toFinset.exists_min_image id hne
  simp only [Multiset.mem_toFinset, id] at h₁ h₂ hmax hmin
  have hk2 : 0 < k ^ 2 := by positivity
  have hk1 : 1 < (k ^ 2)⁻¹ := one_lt_inv₀ hk2 |>.2 hk
  have hup : ξ₁ < (k ^ 2)⁻¹ := by
    obtain ⟨hF, h⟩ := lame_real_root hk0 hk hode h₁
    refine lt_of_le_of_ne (not_lt.1 fun hlt ↦ ?_) fun he ↦
      hF (by rw [he, mul_inv_cancel₀ hk2.ne', sub_self, mul_zero])
    have h0 : 0 ≤ ((P.roots.erase ξ₁).map fun η ↦ 1 / (ξ₁ - η)).sum :=
      Multiset.sum_nonneg fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact one_div_nonneg.2 (sub_nonneg.2 (hmax y (Multiset.mem_of_mem_erase hy)))
    have e1 : 0 < ((s.toNat : ℝ) / 2 + 1 / 4) / ξ₁ := div_pos (by positivity) (by linarith)
    have e2 : 0 < ((c.toNat : ℝ) / 2 + 1 / 4) / (ξ₁ - 1) :=
      div_pos (by positivity) (by linarith)
    have e3 : 0 < ((d.toNat : ℝ) / 2 + 1 / 4) / (ξ₁ - (k ^ 2)⁻¹) :=
      div_pos (by positivity) (by linarith)
    linarith
  have hlow : 0 < ξ₂ := by
    obtain ⟨hF, h⟩ := lame_real_root hk0 hk hode h₂
    refine lt_of_le_of_ne (not_lt.1 fun hlt ↦ ?_) fun he ↦ hF (by rw [← he]; ring)
    have h0 : ((P.roots.erase ξ₂).map fun η ↦ 1 / (ξ₂ - η)).sum ≤ 0 :=
      (Multiset.sum_le_card_nsmul _ 0 fun x hx ↦ by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact one_div_nonpos.2 (sub_nonpos.2 (hmin y (Multiset.mem_of_mem_erase hy)))).trans_eq
        (nsmul_zero _)
    have e1 : ((s.toNat : ℝ) / 2 + 1 / 4) / ξ₂ < 0 := div_neg_of_pos_of_neg (by positivity) hlt
    have e2 : ((c.toNat : ℝ) / 2 + 1 / 4) / (ξ₂ - 1) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    have e3 : ((d.toNat : ℝ) / 2 + 1 / 4) / (ξ₂ - (k ^ 2)⁻¹) < 0 :=
      div_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  have h1 : ξ ≠ 1 := fun he ↦ (lame_real_root hk0 hk hode hξ).1 (by rw [he]; ring)
  rcases lt_or_gt_of_ne h1 with h | h
  · exact Or.inl ⟨hlow.trans_le (hmin ξ hξ), h⟩
  · exact Or.inr ⟨h, (hmax ξ hξ).trans_lt hup⟩

/-- If the zeros of `P` are simple and positive, those in `(0, 1)` are as many as the zeros of
`sn^s cn^c dn^d P(sn²)` in `(0, K)`, since `sn²` maps `(0, K)` increasingly onto `(0, 1)`. -/
private theorem card_filter_roots_lt_one {k : ℝ} (hk : k ^ 2 < 1) (s c d : Bool) {P : ℝ[X]}
    (hnd : P.roots.Nodup) (hpos : ∀ ξ ∈ P.roots, 0 < ξ) :
    (P.roots.filter (· < 1)).card =
      {z ∈ Ioo 0 (legendreK k) |
        lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) = 0}.ncard := by
  classical
  have hK := Real.legendreK_pos hk
  -- for `P = 0` both sides are `0`: the set is all of the infinite interval `(0, K)`
  rcases eq_or_ne P 0 with rfl | hP
  · simp only [roots_zero, Multiset.filter_zero, Multiset.card_zero, eval_zero, mul_zero,
      sep_true]
    exact (Ioo_infinite hK).ncard.symm
  have hmono := Real.strictMonoOn_jacobiSn_sq hk
  have himage : (fun z ↦ jacobiSn k z ^ 2) '' {z ∈ Ioo 0 (legendreK k) |
      lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) = 0} =
        ↑(P.roots.toFinset.filter (· < 1)) := by
    ext ξ
    simp only [mem_image, mem_ofPred_eq, Finset.coe_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨z, ⟨hz, hzero⟩, rfl⟩
      refine ⟨(mem_roots hP).2 ((mul_eq_zero.1 hzero).resolve_left
        (lameTypeFactor_pos hk s c d hz).ne'), ?_⟩
      simpa [Real.jacobiSn_legendreK hk] using
        hmono (Ioo_subset_Icc_self hz) (right_mem_Icc.2 hK.le) hz.2
    · rintro ⟨hroot, hlt⟩
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo (f := fun z ↦ jacobiSn k z ^ 2) hK.le
        ((Real.continuous_jacobiSn k).pow 2).continuousOn
        (by simpa [Real.jacobiSn_legendreK hk] using And.intro (hpos ξ hroot) hlt)
      exact ⟨z, ⟨hz, by rw [((mem_roots hP).1 hroot).eq_zero, mul_zero]⟩, rfl⟩
  rw [← (hmono.injOn.mono (sep_subset _ _ |>.trans Ioo_subset_Icc_self)).ncard_image, himage,
    ncard_coe_finset, ← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnd.filter _)]

/-- **The zeros of a Lamé polynomial.** Let `0 < k < 1` and let `sn^s cn^c dn^d P(sn²)` be a Lamé
polynomial. Then `P` has `deg P` simple real zeros, all in `(0, 1) ∪ (1, k⁻²)`; those in `(0, 1)`
are as many as the zeros of the Lamé polynomial in `(0, K)`; and the zeros `ξ` satisfy Stieltjes'
equations (DLMF 29.12.13)
`(s/2 + 1/4)/ξ + (c/2 + 1/4)/(ξ − 1) + (d/2 + 1/4)/(ξ − k⁻²) + Σ_{η ≠ ξ} 1/(ξ − η) = 0`. -/
theorem lamePolynomial_zeros {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) {n : ℕ} {h : ℝ} {s c d : Bool}
    {P : Polynomial ℝ} (hP : IsLamePolynomial n k h s c d P) :
    P.roots.Nodup ∧ P.roots.card = P.natDegree ∧
      (∀ ξ ∈ P.roots, ξ ∈ Ioo 0 1 ∪ Ioo 1 (k ^ 2)⁻¹) ∧
      (P.roots.filter (· < 1)).card =
        {z ∈ Ioo 0 (legendreK k) |
          lameTypeFactor k s c d z * P.eval (jacobiSn k z ^ 2) = 0}.ncard ∧
      ∀ ξ ∈ P.roots,
        ((s.toNat : ℝ) / 2 + 1 / 4) / ξ + ((c.toNat : ℝ) / 2 + 1 / 4) / (ξ - 1) +
            ((d.toNat : ℝ) / 2 + 1 / 4) / (ξ - (k ^ 2)⁻¹) +
            ((P.roots.erase ξ).map fun η => 1 / (ξ - η)).sum = 0 := by
  have hk2 : k ^ 2 < 1 := by nlinarith [hk.1, hk.2]
  obtain ⟨R, hode⟩ := hP.exists_ode hk2
  obtain ⟨hnd, hcard⟩ := lame_nodup_roots hk.1.ne' hk2 hode
  have hmem (ξ) (hξ : ξ ∈ P.roots) := lame_roots_mem hk.1.ne' hk2 hode hξ
  refine ⟨hnd, hcard, hmem, card_filter_roots_lt_one hk2 s c d hnd fun ξ hξ ↦ ?_,
    fun ξ hξ ↦ (lame_real_root hk.1.ne' hk2 hode hξ).2⟩
  rcases hmem ξ hξ with h | h
  exacts [h.1, one_pos.trans h.1]

end TauCeti
