/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.SpecialFunctions.Zonal.DiskPolynomial
import TauCeti.Analysis.SpecialFunctions.Jacobi.Orthogonality
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Orthogonality of the disk polynomials

For `-1 < α` the disk polynomials `R^α_{p,q}` are orthogonal on the unit disc of `ℂ` for the
probability weight `(α + 1)/π (1 - |w|²)^α`:
`(α + 1)/π ∫_{|w|<1} R^α_{p,q}(w) conj (R^α_{p',q'}(w)) (1 - |w|²)^α dA = δ h`, with
`h = (α + 1)/(p + q + α + 1) · p! q!/((α + 1)_p (α + 1)_q)`.

In polar coordinates the Jacobi form
`R^α_{p,q}(w) = (n!/(α + 1)_n) P_n^{(α, |p-q|)}(2|w|² - 1) w^{p-q} (conj w)^{q-p}`, `n = min p q`,
separates the angle from the radius: the angular integral vanishes unless `p - q = p' - q'`, and
the radial integral is the orthogonality relation of the Jacobi polynomials `P_n^{(α, |p-q|)}` in
the variable `t = |w|²`.

## Main results

* `TauCeti.integral_diskPolynomial_mul_conj`: the orthogonality relation, with the squared norms.

## References

* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*,
  Vol. 2, Kluwer, 1993, §11.3.2 (4)–(6), p. 309, and §11.4.5, p. 345.
* A. U. Klimyk and N. Ja. Vilenkin, *Representation of Lie Groups and Special Functions: Recent
  Advances*, Kluwer, 1995, Part II, Chapter 2, §2.8, (34), p. 182.

The statement and the reduction to a radial integral follow B. Braams, `lean-SFVK`
(<https://github.com/bjbraams/lean-SFVK>), file `SFVK/Spheres/DiskPolynomials.lean`
(`integral_diskPolynomial_mul_conj`, `integral_norm_sq_ball`), rewritten for `Polynomial.jacobi`
and its orthogonality relation.
-/

public section

noncomputable section

open Polynomial MeasureTheory Set
open scoped Nat ComplexConjugate Real

namespace TauCeti

/-- The radial integral of the product of two disk polynomials with the same `|p - q| = d`: the
orthogonality relation of the Jacobi polynomials `P_n^{(α, d)}` on `(0, 1)`, with real
normalizing constants `c`, `c'`. -/
private theorem integral_radial_jacobi_mul_jacobi {α : ℝ} (hα : -1 < α) (d n n' : ℕ)
    (c c' : ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, (((α + 1) / π * (1 - t) ^ α *
        (c * (jacobi α (d : ℝ) n).eval (2 * t - 1) *
          (c' * (jacobi α (d : ℝ) n').eval (2 * t - 1))) : ℝ) : ℂ) * (t : ℂ) ^ d =
      (((α + 1) / π * c * c' *
        (if n = n' then jacobiNormSq α d n' / 2 ^ (α + d + 1) else 0) : ℝ) : ℂ) := by
  have h : ∀ t ∈ Ioo (0 : ℝ) 1, (((α + 1) / π * (1 - t) ^ α *
      (c * (jacobi α (d : ℝ) n).eval (2 * t - 1) *
        (c' * (jacobi α (d : ℝ) n').eval (2 * t - 1))) : ℝ) : ℂ) * (t : ℂ) ^ d =
      (((α + 1) / π * c * c' * ((1 - t) ^ α * t ^ (d : ℝ) *
        ((jacobi α (d : ℝ) n).eval (2 * t - 1) * (jacobi α (d : ℝ) n').eval (2 * t - 1))) : ℝ) :
        ℂ) := by
    intro t _
    rw [Real.rpow_natCast]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo h, integral_complex_ofReal, integral_const_mul,
    integral_jacobi_mul_jacobi_two_mul_sub_one hα (by linarith [d.cast_nonneg (α := ℝ)])]

/-- The squared norm of the disk polynomial `R^α_{n+d,n}`, in terms of the Jacobi norm
`h_n^{(α, d)}`, for `α + 1` not a nonpositive integer. -/
private theorem diskPolynomial_normSq_aux {α : ℝ} (hα : ∀ m : ℕ, α + 1 ≠ -m) (d n : ℕ) :
    (α + 1) / π * ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) *
        ((n ! : ℝ) / (ascPochhammer ℝ n).eval (α + 1)) *
        (jacobiNormSq α d n / 2 ^ (α + d + 1)) * π =
      (α + 1) / (2 * n + d + α + 1) * (((n + d)! : ℝ) * n !) /
        ((ascPochhammer ℝ (n + d)).eval (α + 1) * (ascPochhammer ℝ n).eval (α + 1)) := by
  have hn := ascPochhammer_eval_ne_zero hα n
  have hnd := ascPochhammer_eval_ne_zero hα (n + d)
  have h0 : 2 * (n : ℝ) + d + α + 1 ≠ 0 := fun h ↦ hα (2 * n + d) (by push_cast; linarith)
  have h2 : (2 : ℝ) ^ (α + d + 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [jacobiNormSq_natCast_right hα,
    show 2 * (n : ℝ) + α + d + 1 = 2 * n + d + α + 1 by ring]
  field_simp

/-- **Orthogonality of the disk polynomials on the disc.** For `-1 < α`,
`(α + 1)/π ∫_{|w|<1} R^α_{p,q}(w) conj (R^α_{p',q'}(w)) (1 - |w|²)^α dA` is
`(α + 1)/(p + q + α + 1) · p! q!/((α + 1)_p (α + 1)_q)` if `(p, q) = (p', q')` and `0` otherwise. -/
theorem integral_diskPolynomial_mul_conj {α : ℝ} (hα : -1 < α) (p q p' q' : ℕ) :
    ∫ w in Metric.ball (0 : ℂ) 1, (((α + 1) / π * (1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) *
        diskPolynomial α p q w * conj (diskPolynomial α p' q' w) =
      if p = p' ∧ q = q' then
        (((α + 1) / (p + q + α + 1) * (p ! * q !) /
          ((ascPochhammer ℝ p).eval (α + 1) * (ascPochhammer ℝ q).eval (α + 1)) : ℝ) : ℂ)
      else 0 := by
  have hpoch (n : ℕ) : (ascPochhammer ℝ n).eval (α + 1) ≠ 0 :=
    (ascPochhammer_pos n (α + 1) (by linarith)).ne'
  -- The integrand is a function of `|w|²` times a monomial in `w` and `conj w`.
  have hform (w : ℂ) : (((α + 1) / π * (1 - ‖w‖ ^ 2) ^ α : ℝ) : ℂ) *
      diskPolynomial α p q w * conj (diskPolynomial α p' q' w) =
      (((α + 1) / π * (1 - ‖w‖ ^ 2) ^ α *
        (((min p q)! : ℝ) / (ascPochhammer ℝ (min p q)).eval (α + 1) *
          (jacobi α ((Nat.dist p q : ℕ) : ℝ) (min p q)).eval (2 * ‖w‖ ^ 2 - 1) *
        (((min p' q')! : ℝ) / (ascPochhammer ℝ (min p' q')).eval (α + 1) *
          (jacobi α ((Nat.dist p' q' : ℕ) : ℝ) (min p' q')).eval (2 * ‖w‖ ^ 2 - 1))) : ℝ) : ℂ) *
        w ^ (p - q + (q' - p')) * conj w ^ (q - p + (p' - q')) := by
    rw [diskPolynomial_eq_jacobi_mul_pow_mul_conj_pow (hpoch _),
      diskPolynomial_eq_jacobi_mul_pow_mul_conj_pow (p := p') (hpoch _), map_mul, map_mul,
      Complex.conj_ofReal, map_pow, map_pow, Complex.conj_conj]
    push_cast
    ring
  simp only [hform]
  rw [setIntegral_ball_fun_sq_norm_mul_pow_mul_conj_pow
    (fun t : ℝ ↦ (((α + 1) / π * (1 - t) ^ α *
      (((min p q)! : ℝ) / (ascPochhammer ℝ (min p q)).eval (α + 1) *
        (jacobi α ((Nat.dist p q : ℕ) : ℝ) (min p q)).eval (2 * t - 1) *
      (((min p' q')! : ℝ) / (ascPochhammer ℝ (min p' q')).eval (α + 1) *
        (jacobi α ((Nat.dist p' q' : ℕ) : ℝ) (min p' q')).eval (2 * t - 1))) : ℝ) : ℂ))
    _ _ zero_le_one, one_pow]
  by_cases hAB : p - q + (q' - p') = q - p + (p' - q')
  · -- Equal angular frequencies: `|p - q| = |p' - q'|`, and the radial integral is a Jacobi one.
    have hd : Nat.dist p' q' = Nat.dist p q := by unfold Nat.dist; lia
    have hA : p - q + (q' - p') = Nat.dist p q := by unfold Nat.dist; lia
    rw [ite_eq_left hAB, hd, hA, integral_radial_jacobi_mul_jacobi hα]
    by_cases hn : min p q = min p' q'
    · obtain ⟨rfl, rfl⟩ : p = p' ∧ q = q' := by lia
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, ← Complex.ofReal_mul, mul_comm (π : ℝ),
        diskPolynomial_normSq_aux fun m h ↦ by linarith [m.cast_nonneg (α := ℝ)]]
      rcases le_total q p with h | h
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [min_eq_right h, Nat.dist_eq_sub_of_le_right h, Nat.add_sub_cancel_left]
        push_cast
        ring_nf
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [min_eq_left h, Nat.dist_eq_sub_of_le h, Nat.add_sub_cancel_left]
        push_cast
        ring_nf
    · rw [ite_eq_right hn, ite_eq_right (fun h ↦ hn (by rw [h.1, h.2])), mul_zero,
        Complex.ofReal_zero, mul_zero]
  · rw [ite_eq_right hAB, ite_eq_right (fun h ↦ hAB (by rw [h.1, h.2]; lia))]

end TauCeti
