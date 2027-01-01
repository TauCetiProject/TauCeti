/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Generalized Eisenstein–Kronecker series

Let `Λ ⊆ ℂ^ι` be a full lattice, `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ` a positive definite diagonal
Hermitian form, and `ν : ι → ℕ` a multi-index. The generalized Eisenstein–Kronecker series is
`K^ν(z, w, s) = ∑_{λ ∈ Λ, λ ≠ -z} conj(z + λ)^ν · exp(2πi Im H(λ, w)) / H(z + λ, z + λ)^s`.
It converges absolutely for `Re s > d + |ν| / 2`, where `d` is the cardinality of `ι` and `|ν|`
the total degree of `ν`. At torsion points `z`, `w` of a CM abelian variety `ℂ^ι / Λ` its
values, after meromorphic continuation, express critical values of Hecke L-functions; the
continuation and the functional equation exchanging `Λ` with its dual for `Im H` (and `z` with
`w`) come from the theta transformation formula and are not treated in this file. This file
develops the series in its half-plane of absolute convergence.

The real power `H(z + λ, z + λ)^s` is written `exp(s log H(z + λ, z + λ))` using the real
logarithm, and the singular term `λ = -z` is omitted by an explicit branch.

## Main definitions

* `TauCeti.EisensteinKronecker.hermitianPairing h`: the diagonal Hermitian form
  `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ`, linear in `z` and conjugate-linear in `w`.
* `TauCeti.EisensteinKronecker.kroneckerTerm`: a single summand of the series.
* `TauCeti.EisensteinKronecker.kroneckerSeries`: the sum of the summands over `Λ`.

## Main results

* `TauCeti.EisensteinKronecker.summable_norm_kroneckerTerm`: absolute convergence in the
  half-plane `Re s > d + |ν| / 2`.
* `TauCeti.EisensteinKronecker.differentiableOn_kroneckerSeries`: the series is holomorphic in
  `s` on that half-plane.
* `TauCeti.EisensteinKronecker.kroneckerTerm_mul`: multiplying `z`, `w` and `l` by `c`
  coordinatewise is the change of coefficients `hᵢ ↦ ‖cᵢ‖² hᵢ`, up to the factor `conj(c)^ν`.
* `TauCeti.EisensteinKronecker.kroneckerSeries_add_left`: translating `z` by a lattice vector `a`
  multiplies the series by `exp(-2πi Im H(a, w))`.
* `TauCeti.EisensteinKronecker.kroneckerSeries_add_right`: translating `w` by a vector of the
  dual lattice of `Λ` for `Im H` leaves the series unchanged.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, Definition 3.11 and Remark 3.12.
* A. Weil, *Elliptic functions according to Eisenstein and Kronecker*.
-/

public section

noncomputable section

open Complex ComplexConjugate Finset

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι]

/-! ### The diagonal Hermitian form -/

section HermitianPairing

variable [DecidableEq ι]

/-- The diagonal Hermitian form `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ` on `ℂ^ι` with real coefficients
`h`. It is linear in its first argument and conjugate-linear in its second, so it is the flip
of the sesquilinear form of the diagonal matrix with entries `h` in Mathlib's convention
(conjugate-linear in the first argument). Its imaginary part is the alternating pairing whose
dual lattice appears in the functional equation of the Eisenstein–Kronecker series. -/
def hermitianPairing (h : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ⋆[ℂ] ℂ :=
  (Matrix.toLinearMapₛₗ₂' ℂ (starRingEnd ℂ) (RingHom.id ℂ)
    (Matrix.diagonal fun i ↦ (h i : ℂ))).flip

variable (h : ι → ℝ)

/-- The defining formula `H(z, w) = ∑ᵢ hᵢ zᵢ conj wᵢ`. -/
@[simp]
theorem hermitianPairing_apply (z w : ι → ℂ) :
    hermitianPairing h z w = ∑ i, (h i : ℂ) * z i * conj (w i) := by
  rw [hermitianPairing, LinearMap.flip_apply, Matrix.toLinearMapₛₗ₂'_diagonal_apply]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The diagonal Hermitian form is conjugate symmetric. -/
theorem conj_hermitianPairing (z w : ι → ℂ) :
    conj (hermitianPairing h z w) = hermitianPairing h w z := by
  simp only [hermitianPairing_apply, map_sum, map_mul, conj_ofReal, conj_conj]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- **Coordinatewise scaling of the diagonal Hermitian form.** Multiplying both arguments by `c`
multiplies the `i`-th coefficient by `‖cᵢ‖²`: `H_{|c|² h}(z, w) = H_h(c z, c w)`. -/
theorem hermitianPairing_norm_sq_mul (c z w : ι → ℂ) :
    hermitianPairing (fun i ↦ ‖c i‖ ^ 2 * h i) z w = hermitianPairing h (c * z) (c * w) := by
  simp only [hermitianPairing_apply, Pi.mul_apply, map_mul, ofReal_mul, ofReal_pow, ← mul_conj']
  exact sum_congr rfl fun _ _ ↦ by ring

/-- The imaginary part of the diagonal Hermitian form is alternating. -/
theorem im_hermitianPairing_swap (z w : ι → ℂ) :
    (hermitianPairing h w z).im = -(hermitianPairing h z w).im := by
  rw [← conj_hermitianPairing, conj_im]

/-- The phases `e(Im H(w, z))` and `e(Im H(z, w))` are inverse to each other. -/
theorem exp_mul_exp_im_hermitianPairing (z w : ι → ℂ) :
    exp (2 * Real.pi * I * (hermitianPairing h w z).im) *
      exp (2 * Real.pi * I * (hermitianPairing h z w).im) = 1 := by
  rw [← exp_add, im_hermitianPairing_swap, ofReal_neg]
  simp

/-- On the diagonal, the Hermitian form is the real number `∑ᵢ hᵢ ‖zᵢ‖²`. -/
theorem hermitianPairing_self (z : ι → ℂ) :
    hermitianPairing h z z = ((∑ i, h i * ‖z i‖ ^ 2 : ℝ) : ℂ) := by
  simp [mul_assoc, mul_conj, normSq_eq_norm_sq]

/-- The real part of `H(z, z)` is `∑ᵢ hᵢ ‖zᵢ‖²`. -/
theorem re_hermitianPairing_self (z : ι → ℂ) :
    (hermitianPairing h z z).re = ∑ i, h i * ‖z i‖ ^ 2 := by
  rw [hermitianPairing_self, ofReal_re]

/-- `H(z, z)` is real. -/
theorem im_hermitianPairing_self (z : ι → ℂ) : (hermitianPairing h z z).im = 0 := by
  rw [hermitianPairing_self, ofReal_im]

variable {h}

/-- For nonnegative coefficients, `H(z, z)` has nonnegative real part. -/
theorem re_hermitianPairing_self_nonneg (hh : ∀ i, 0 ≤ h i) (z : ι → ℂ) :
    0 ≤ (hermitianPairing h z z).re := by
  rw [re_hermitianPairing_self]
  exact sum_nonneg fun i _ ↦ mul_nonneg (hh i) (by positivity)

/-- A positive definite diagonal Hermitian form dominates a positive multiple of the square of
the sup norm. -/
theorem exists_pos_mul_norm_sq_le_re_hermitianPairing_self (hh : ∀ i, 0 < h i) :
    ∃ c > 0, ∀ z : ι → ℂ, c * ‖z‖ ^ 2 ≤ (hermitianPairing h z z).re := by
  set c : ℝ := (1 + ∑ i, (h i)⁻¹)⁻¹
  have hsum : 0 ≤ ∑ i, (h i)⁻¹ := sum_nonneg fun i _ ↦ (inv_pos.2 (hh i)).le
  have hc : 0 < c := inv_pos.2 (by linarith)
  have hci (i : ι) : c ≤ h i := by
    refine inv_le_of_inv_le₀ (hh i) ?_
    have := single_le_sum (fun j _ ↦ (inv_pos.2 (hh j)).le) (mem_univ i)
    linarith
  refine ⟨c, hc, fun z ↦ ?_⟩
  set N := (hermitianPairing h z z).re with hN_def
  have hN : 0 ≤ N := re_hermitianPairing_self_nonneg (fun i ↦ (hh i).le) z
  have hzi (i : ι) : ‖z i‖ ≤ √(N / c) := by
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).2 ?_)
    calc c * ‖z i‖ ^ 2 ≤ h i * ‖z i‖ ^ 2 := by gcongr; exact hci i
      _ ≤ N := by
        rw [hN_def, re_hermitianPairing_self]
        exact single_le_sum (f := fun j ↦ h j * ‖z j‖ ^ 2)
          (fun j _ ↦ mul_nonneg (hh j).le (by positivity)) (mem_univ i)
  have hz : ‖z‖ ≤ √(N / c) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 hzi
  have := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [Real.sq_sqrt (div_nonneg hN hc.le)] at this
  rwa [le_div_iff₀' hc] at this

/-- A diagonal Hermitian form with positive coefficients is positive definite. -/
theorem re_hermitianPairing_self_pos (hh : ∀ i, 0 < h i) {z : ι → ℂ} (hz : z ≠ 0) :
    0 < (hermitianPairing h z z).re := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_sq_le_re_hermitianPairing_self hh
  exact (mul_pos hc (pow_pos (norm_pos_iff.2 hz) 2)).trans_le (hle z)

/-- For positive coefficients, `H(z, z)` vanishes only at `z = 0`. -/
theorem hermitianPairing_self_eq_zero_iff (hh : ∀ i, 0 < h i) {z : ι → ℂ} :
    hermitianPairing h z z = 0 ↔ z = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hz ↦ by simp [hz]⟩
  by_contra hz
  have := re_hermitianPairing_self_pos hh hz
  simp [h0] at this

end HermitianPairing

/-! ### The summands -/

section Term

variable [DecidableEq ι]

/-- The summand of the generalized Eisenstein–Kronecker series at `l`:
`conj(z + l)^ν · exp(2πi Im H(l, w)) / exp(s log H(z + l, z + l))`, and `0` at the singular
point `l = -z`. The power of the squared norm is taken through its real logarithm. -/
def kroneckerTerm (h : ι → ℝ) (ν : ι → ℕ) (z w : ι → ℂ) (s : ℂ) (l : ι → ℂ) : ℂ :=
  if l = -z then 0 else
    (∏ i, conj (z i + l i) ^ ν i) *
      exp (2 * Real.pi * I * (hermitianPairing h l w).im) /
      exp (s * (Real.log (hermitianPairing h (z + l) (z + l)).re : ℂ))

variable (h : ι → ℝ) (ν : ι → ℕ) (z w : ι → ℂ) (s : ℂ)

/-- The summand at the singular point `l = -z` is omitted. -/
@[simp]
theorem kroneckerTerm_neg_self : kroneckerTerm h ν z w s (-z) = 0 := by
  simp [kroneckerTerm]

/-- Away from the singular point `l = -z`, a summand is given by its defining formula. -/
theorem kroneckerTerm_of_ne {l : ι → ℂ} (hl : l ≠ -z) :
    kroneckerTerm h ν z w s l =
      (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) /
        exp (s * (Real.log (hermitianPairing h (z + l) (z + l)).re : ℂ)) := by
  simp [kroneckerTerm, hl]

/-- For `w = 0` the character is trivial, and a summand depends only on `z + l`. -/
theorem kroneckerTerm_zero_right (l : ι → ℂ) :
    kroneckerTerm h ν z 0 s l = kroneckerTerm h ν 0 0 s (z + l) := by
  simp only [kroneckerTerm, map_zero, zero_add, Pi.zero_apply, neg_zero, Pi.add_apply,
    eq_neg_iff_add_eq_zero, add_comm l z]

/-- **Coordinatewise scaling of a summand.** Let every `cᵢ` be nonzero. Multiplying `z`, `w` and
`l` by `c` multiplies the summand for the form with coefficients `‖cᵢ‖² hᵢ` by `conj(c)^ν`, and
replaces that form by the one with coefficients `hᵢ`. -/
theorem kroneckerTerm_mul {c : ι → ℂ} (hc : ∀ i, c i ≠ 0) (l : ι → ℂ) :
    kroneckerTerm h ν (c * z) (c * w) s (c * l) =
      (∏ i, conj (c i) ^ ν i) * kroneckerTerm (fun i ↦ ‖c i‖ ^ 2 * h i) ν z w s l := by
  have hiff : c * l = -(c * z) ↔ l = -z := by
    rw [← mul_neg, funext_iff, funext_iff]
    exact forall_congr' fun i ↦ mul_right_inj' (hc i)
  have hprod : ∏ i, conj ((c * z) i + (c * l) i) ^ ν i =
      (∏ i, conj (c i) ^ ν i) * ∏ i, conj (z i + l i) ^ ν i := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, ← mul_add, map_mul, mul_pow]
  unfold kroneckerTerm
  simp only [hiff, hprod, hermitianPairing_norm_sq_mul, mul_add]
  split_ifs
  · rw [mul_zero]
  · ring

/-- Relabelling the coordinates does not change a summand. -/
theorem kroneckerTerm_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (l : ι → ℂ) :
    kroneckerTerm (h ∘ e) (ν ∘ e) (z ∘ e) (w ∘ e) s (l ∘ e) = kroneckerTerm h ν z w s l := by
  have hiff : l ∘ e = -(z ∘ e) ↔ l = -z := by
    rw [← Pi.neg_comp, e.surjective.injective_comp_right.eq_iff]
  have hH (u v : ι → ℂ) : hermitianPairing (h ∘ e) (u ∘ e) (v ∘ e) = hermitianPairing h u v := by
    simp only [hermitianPairing_apply, Function.comp_apply]
    exact e.sum_comp fun i ↦ (h i : ℂ) * u i * conj (v i)
  have hprod : ∏ i, conj ((z ∘ e) i + (l ∘ e) i) ^ (ν ∘ e) i = ∏ i, conj (z i + l i) ^ ν i :=
    e.prod_comp fun i ↦ conj (z i + l i) ^ ν i
  unfold kroneckerTerm
  rw [hprod, ← Pi.add_comp, hH, hH]
  simp only [hiff]

/-- Away from the singular point, a summand of the series is
`conj(z + l)^ν · exp(2πi Im H(l, w)) / H(z + l, z + l)^s` with the complex power, provided the
Hermitian form is positive definite. -/
theorem kroneckerTerm_eq_cpow {h : ι → ℝ} (hh : ∀ i, 0 < h i) {l : ι → ℂ} (hl : l ≠ -z) :
    kroneckerTerm h ν z w s l =
      (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) /
        hermitianPairing h (z + l) (z + l) ^ s := by
  have hzl : z + l ≠ 0 := add_eq_zero_iff_eq_neg'.not.2 hl
  have hpos := re_hermitianPairing_self_pos hh hzl
  have hreal : hermitianPairing h (z + l) (z + l) =
      ((hermitianPairing h (z + l) (z + l)).re : ℂ) := by
    rw [hermitianPairing_self, ofReal_re]
  rw [kroneckerTerm_of_ne _ _ _ _ _ hl, hreal, cpow_def_of_ne_zero (ofReal_ne_zero.2 hpos.ne'),
    ← ofReal_log hpos.le, mul_comm _ s, ofReal_re]

/-- The numerator `conj(z + l)^ν · exp(2πi Im H(l, w))` of a summand has norm
`∏ᵢ ‖zᵢ + lᵢ‖^νᵢ`. -/
theorem norm_prod_conj_pow_mul_exp_im (l : ι → ℂ) :
    ‖(∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im)‖ =
      ∏ i, ‖z i + l i‖ ^ ν i := by
  rw [norm_mul, norm_exp, norm_prod]
  simp only [norm_pow, Complex.norm_conj]
  simp [mul_re]

/-- The norm of a summand depends on `s` only through `Re s`. -/
theorem norm_kroneckerTerm (l : ι → ℂ) :
    ‖kroneckerTerm h ν z w s l‖ = if l = -z then 0 else
      (∏ i, ‖z i + l i‖ ^ ν i) /
        Real.exp (s.re * Real.log (hermitianPairing h (z + l) (z + l)).re) := by
  unfold kroneckerTerm
  split_ifs
  · simp
  · rw [norm_div, norm_prod_conj_pow_mul_exp_im, norm_exp]
    simp

/-- For a positive definite form, a summand of the series is
`conj(z + l)^ν · exp(2πi Im H(l, w)) / (Re H(z + l, z + l))^s` for every `l`, including the
singular point `l = -z`, where both sides vanish, provided `s ≠ 0`. -/
theorem kroneckerTerm_eq_div_cpow_re {h : ι → ℝ} (hh : ∀ i, 0 < h i) {s : ℂ} (hs : s ≠ 0)
    (l : ι → ℂ) :
    kroneckerTerm h ν z w s l =
      (∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im) /
        ((hermitianPairing h (z + l) (z + l)).re : ℂ) ^ s := by
  by_cases hl : l = -z
  · subst hl
    simp [zero_cpow hs]
  · rw [kroneckerTerm_eq_cpow _ _ _ _ hh hl, hermitianPairing_self, ofReal_re]

/-- The norm of a summand of the series is
`‖conj(z + l)^ν · exp(2πi Im H(l, w))‖ / (Re H(z + l, z + l))^(Re s)` when `Re s ≠ 0`. -/
theorem norm_kroneckerTerm_eq_div_rpow {h : ι → ℝ} (hh : ∀ i, 0 < h i) {s : ℂ} (hs : s.re ≠ 0)
    (l : ι → ℂ) :
    ‖kroneckerTerm h ν z w s l‖ =
      ‖(∏ i, conj (z i + l i) ^ ν i) * exp (2 * Real.pi * I * (hermitianPairing h l w).im)‖ /
        (hermitianPairing h (z + l) (z + l)).re ^ s.re := by
  rw [kroneckerTerm_eq_div_cpow_re ν z w hh (fun h0 ↦ hs (by simp [h0])) l, norm_div,
    norm_cpow_eq_rpow_re_of_nonneg (re_hermitianPairing_self_nonneg (fun i ↦ (hh i).le) _) hs]

/-- Each summand is an entire function of `s`. -/
theorem differentiable_kroneckerTerm (l : ι → ℂ) :
    Differentiable ℂ fun s ↦ kroneckerTerm h ν z w s l := by
  unfold kroneckerTerm
  split_ifs
  · exact differentiable_const 0
  · exact (differentiable_const _).div (differentiable_exp.comp (differentiable_id.mul_const _))
      fun _ ↦ exp_ne_zero _

/-- A summand of the series is bounded by `C ‖z + l‖ ^ (|ν| - 2 Re s)` for `Re s ≥ 0`, where `C`
depends only on `h` and `Re s`. -/
private theorem exists_norm_kroneckerTerm_le {h : ι → ℝ} (hh : ∀ i, 0 < h i) {s : ℂ}
    (hs : 0 ≤ s.re) : ∃ C : ℝ, ∀ l : ι → ℂ,
      ‖kroneckerTerm h ν z w s l‖ ≤ C * ‖z + l‖ ^ ((∑ i, ν i : ℕ) - 2 * s.re) := by
  obtain ⟨c, hc, hle⟩ := exists_pos_mul_norm_sq_le_re_hermitianPairing_self hh
  refine ⟨c ^ (-s.re), fun l ↦ ?_⟩
  rw [norm_kroneckerTerm]
  split_ifs with hl
  · positivity
  have hzl : z + l ≠ 0 := add_eq_zero_iff_eq_neg'.not.2 hl
  have hx : 0 < ‖z + l‖ := norm_pos_iff.2 hzl
  set N := (hermitianPairing h (z + l) (z + l)).re
  have hN : c * ‖z + l‖ ^ 2 ≤ N := hle _
  have hcx : 0 < c * ‖z + l‖ ^ 2 := by positivity
  have hprod : ∏ i, ‖z i + l i‖ ^ ν i ≤ ‖z + l‖ ^ (∑ i, ν i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (z + l) i) _
  have hexp : (Real.exp (s.re * Real.log N))⁻¹ ≤ c ^ (-s.re) * ‖z + l‖ ^ (-(2 * s.re)) := by
    rw [← Real.exp_neg, ← neg_mul, mul_comm, ← Real.rpow_def_of_pos (hcx.trans_le hN)]
    calc N ^ (-s.re) ≤ (c * ‖z + l‖ ^ 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos hcx hN (by linarith)
      _ = c ^ (-s.re) * ‖z + l‖ ^ (-(2 * s.re)) := by
        rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        congr 2
        push_cast
        ring
  rw [div_eq_mul_inv, Real.rpow_sub hx, Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hx.le]
  calc (∏ i, ‖z i + l i‖ ^ ν i) * (Real.exp (s.re * Real.log N))⁻¹
      ≤ ‖z + l‖ ^ (∑ i, ν i) * (c ^ (-s.re) * ‖z + l‖ ^ (-(2 * s.re))) :=
        mul_le_mul hprod hexp (by positivity) (by positivity)
    _ = c ^ (-s.re) * (‖z + l‖ ^ (∑ i, ν i) * ‖z + l‖ ^ (-(2 * s.re))) := by ring

end Term

/-! ### The series -/

section Series

variable [DecidableEq ι]

/-- The generalized Eisenstein–Kronecker series
`K^ν(z, w, s) = ∑_{l ∈ Λ, l ≠ -z} conj(z + l)^ν · exp(2πi Im H(l, w)) / H(z + l, z + l)^s`
of the lattice `Λ`, for the diagonal Hermitian form with coefficients `h`. It is the sum of the
summands `kroneckerTerm` over `Λ`; it converges absolutely for `Re s > d + |ν| / 2`
(`hasSum_kroneckerSeries`), and outside that half-plane this total sum is not the analytic
continuation of the series. -/
def kroneckerSeries (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ)
    (s : ℂ) : ℂ :=
  ∑' l : Λ, kroneckerTerm h ν z w s l

/-- `kroneckerSeries` is the total sum of the summands over `Λ` at every `s`; it is their sum in
the sense of `HasSum` only in the half-plane of convergence (`hasSum_kroneckerSeries`). -/
theorem kroneckerSeries_eq_tsum (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ)
    (z w : ι → ℂ) (s : ℂ) :
    kroneckerSeries h Λ ν z w s = ∑' l : Λ, kroneckerTerm h ν z w s l :=
  (rfl)

variable {h : ι → ℝ} (Λ : Submodule ℤ (ι → ℂ)) (ν : ι → ℕ) (z w : ι → ℂ)

/-- On `ℂ⁰` the only lattice vector is the singular point `-z`, so the Eisenstein–Kronecker series
vanishes. -/
@[simp]
theorem kroneckerSeries_of_isEmpty [IsEmpty ι] : kroneckerSeries h Λ ν z w = 0 := by
  funext s
  have hl (l : Λ) : kroneckerTerm h ν z w s l = 0 := by
    rw [Subsingleton.elim (l : ι → ℂ) (-z), kroneckerTerm_neg_self]
  simp [kroneckerSeries_eq_tsum, hl]

/-- The generalized Eisenstein–Kronecker series converges absolutely for
`Re s > d + |ν| / 2`. -/
theorem summable_norm_kroneckerTerm [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hh : ∀ i, 0 < h i)
    {s : ℂ} (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    Summable fun l : Λ ↦ ‖kroneckerTerm h ν z w s l‖ := by
  have hre : 0 ≤ s.re := by
    have : 0 ≤ (∑ i, (ν i : ℝ)) / 2 := by positivity
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  obtain ⟨C, hC⟩ := exists_norm_kroneckerTerm_le ν z w hh hre
  have hrank : (Module.finrank ℤ Λ : ℝ) = 2 * Fintype.card ι := by
    rw [ZLattice.rank ℝ Λ, Module.finrank_pi_fintype]
    simp [mul_comm, Complex.finrank_real_complex]
  have hsum := ZLattice.summable_norm_sub_rpow Λ ((∑ i, ν i : ℕ) - 2 * s.re)
    (by push_cast; rw [hrank]; linarith) (-z)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) (hsum.mul_left C)
  simpa [add_comm] using hC l

/-- In the half-plane `Re s > d + |ν| / 2` the summands sum to `kroneckerSeries`. -/
theorem hasSum_kroneckerSeries [DiscreteTopology Λ] [IsZLattice ℝ Λ] (hh : ∀ i, 0 < h i) {s : ℂ}
    (hs : (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re) :
    HasSum (fun l : Λ ↦ kroneckerTerm h ν z w s l) (kroneckerSeries h Λ ν z w s) :=
  (summable_norm_kroneckerTerm Λ ν z w hh hs).of_norm.hasSum

/-- The norm of a summand at `s` is at most the sum of its norms at real parts `σ₀ ≤ Re s ≤ σ₁`,
since `t ↦ exp(-t log N)` is monotone. -/
private theorem norm_kroneckerTerm_le_add {s : ℂ} {σ₀ σ₁ : ℝ} (h₀ : σ₀ ≤ s.re)
    (h₁ : s.re ≤ σ₁) (l : ι → ℂ) :
    ‖kroneckerTerm h ν z w s l‖ ≤
      ‖kroneckerTerm h ν z w σ₀ l‖ + ‖kroneckerTerm h ν z w σ₁ l‖ := by
  simp only [norm_kroneckerTerm, ofReal_re]
  split_ifs
  · simp
  set L := Real.log (hermitianPairing h (z + l) (z + l)).re
  set P := ∏ i, ‖z i + l i‖ ^ ν i
  have hP : 0 ≤ P := by positivity
  simp only [div_eq_mul_inv, ← Real.exp_neg, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hP
  rcases le_total 0 L with hL | hL
  · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.2 (by nlinarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- The generalized Eisenstein–Kronecker series is holomorphic in `s` on the half-plane
`Re s > d + |ν| / 2` of absolute convergence. -/
theorem differentiableOn_kroneckerSeries [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hh : ∀ i, 0 < h i) :
    DifferentiableOn ℂ (fun s ↦ kroneckerSeries h Λ ν z w s)
      {s | (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2 < s.re} := by
  intro s₀ hs₀
  set σ := (Fintype.card ι : ℝ) + (∑ i, (ν i : ℝ)) / 2
  have hs₀' : σ < s₀.re := hs₀
  obtain ⟨σ₀, hσσ₀, hσ₀s₀⟩ := exists_between hs₀'
  set U := {s : ℂ | σ₀ < s.re} ∩ {s : ℂ | s.re < s₀.re + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hs₀U : s₀ ∈ U := ⟨hσ₀s₀, by simp⟩
  have hσ₀ : σ < (σ₀ : ℂ).re := by rwa [ofReal_re]
  have hσ₁ : σ < ((s₀.re + 1 : ℝ) : ℂ).re := by rw [ofReal_re]; linarith
  have hdiff := differentiableOn_tsum_of_summable_norm
    ((summable_norm_kroneckerTerm Λ ν z w hh hσ₀).add
      (summable_norm_kroneckerTerm Λ ν z w hh hσ₁))
    (fun l ↦ (differentiable_kroneckerTerm h ν z w l).differentiableOn) hU
    (fun l s hs ↦ norm_kroneckerTerm_le_add ν z w hs.1.le hs.2.le l)
  exact (hdiff.differentiableAt (hU.mem_nhds hs₀U)).differentiableWithinAt

/-- Translating `z` by a lattice vector `a` multiplies the generalized Eisenstein–Kronecker
series by `exp(-2πi Im H(a, w))`. This holds for the total sum at every `s`. -/
theorem kroneckerSeries_add_left (s : ℂ) {a : ι → ℂ} (ha : a ∈ Λ) :
    kroneckerSeries h Λ ν (z + a) w s =
      exp (-(2 * Real.pi * I * (hermitianPairing h a w).im)) * kroneckerSeries h Λ ν z w s := by
  have hterm (l : ι → ℂ) : kroneckerTerm h ν (z + a) w s l =
      exp (-(2 * Real.pi * I * (hermitianPairing h a w).im)) *
        kroneckerTerm h ν z w s (l + a) := by
    unfold kroneckerTerm
    have hiff : l = -(z + a) ↔ l + a = -z := by
      rw [eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero, add_assoc, add_comm z a]
    have hzl : z + a + l = z + (l + a) := by abel
    simp only [hiff, hzl]
    split_ifs
    · simp
    have hprod : ∏ i, conj ((z + a) i + l i) ^ ν i = ∏ i, conj (z i + (l + a) i) ^ ν i := by
      simp only [Pi.add_apply, add_assoc, add_comm (a _)]
    rw [hprod, map_add (hermitianPairing h) l a, LinearMap.add_apply, add_im, ofReal_add, mul_add,
      exp_add, exp_neg]
    field_simp
  simp only [kroneckerSeries_eq_tsum, hterm, tsum_mul_left]
  congr 1
  exact (Equiv.addRight (⟨a, ha⟩ : Λ)).tsum_eq fun l : Λ ↦ kroneckerTerm h ν z w s l

/-- Translating `w` by a vector `b` of the dual lattice of `Λ` for the alternating pairing
`Im H` leaves the generalized Eisenstein–Kronecker series unchanged. -/
theorem kroneckerSeries_add_right (s : ℂ) {b : ι → ℂ}
    (hb : ∀ m ∈ Λ, ∃ n : ℤ, (hermitianPairing h b m).im = n) :
    kroneckerSeries h Λ ν z (w + b) s = kroneckerSeries h Λ ν z w s := by
  rw [kroneckerSeries_eq_tsum, kroneckerSeries_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  obtain ⟨n, hn⟩ := hb l l.property
  unfold kroneckerTerm
  split_ifs
  · rfl
  rw [map_add, add_im, im_hermitianPairing_swap h b l, hn, ofReal_add, mul_add, exp_add]
  have : exp (2 * Real.pi * I * ((-(n : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [← exp_int_mul_two_pi_mul_I (-n)]
    congr 1
    push_cast
    ring
  rw [this, mul_one]

end Series

end TauCeti.EisensteinKronecker
