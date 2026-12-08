/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.Matrix.JacobiSOR.ConsistentlyOrdered
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Young's formula for the spectral radius of successive over-relaxation

Let `A` be a consistently ordered complex matrix of order at least one with nonzero diagonal
entries, whose Jacobi matrix has real spectrum, and let `β` be the spectral radius of the Jacobi
matrix. Young's formula gives the spectral radius of the SOR matrix `L_ω` for a real relaxation
parameter `0 ≤ ω < 2`: with `ω_opt = 2 / (1 + √(1 - β ^ 2))`,

* `ρ(L_ω) = 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4)` if `ω ≤ ω_opt`,
* `ρ(L_ω) = ω - 1` if `ω_opt < ω`.

If moreover `β < 1` and `0 < ω`, then `ρ(L_ω) < 1`, so the SOR iteration converges.

The proof starts from Young's relation
(`Matrix.IsConsistentlyOrdered.mem_spectrum_sorMatrix_iff`): `λ` is an eigenvalue of `L_ω` exactly
when `(λ + ω - 1) ^ 2 = λ * ω ^ 2 * μ ^ 2` for an eigenvalue `μ` of the Jacobi matrix. The
eigenvalues `μ` are real with `μ ^ 2 ≤ β ^ 2`, and `β` itself is an eigenvalue, because the
spectrum of the Jacobi matrix is symmetric about `0`. Put `d = ω * β / 2` and
`c = 1 - ω + d ^ 2`. The quadratic equation `(λ + ω - 1) ^ 2 = λ * k` with a real coefficient
`0 ≤ k ≤ 4 * d ^ 2` has real coefficients, and its nonreal solutions have modulus `|ω - 1|`.

* If `0 ≤ c`, which for `0 ≤ ω < 2` means `ω ≤ ω_opt`, write `c = a ^ 2`. A real solution
  `x ≥ 0` satisfies `(√x - d) ^ 2 ≤ a ^ 2`, so `x ≤ (a + d) ^ 2`, and the other solutions have
  modulus `|ω - 1| = |d ^ 2 - a ^ 2| ≤ (a + d) ^ 2`. The value `(a + d) ^ 2`, which is Young's
  expression, solves the equation for `μ = β`.
* If `c < 0`, every solution has modulus `ω - 1`.

For `1 ≤ β` the expression `√(1 - β ^ 2)` is `0`, so `ω_opt = 2` and the first case applies to
every `0 ≤ ω < 2`.

## Main results

* `Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_eq_ofReal`: Young's formula for
  `0 ≤ ω < 2`, without a bound on the spectral radius of the Jacobi matrix.
* `Matrix.IsConsistentlyOrdered.spectralRadius_sorMatrix_eq`: Young's formula together with
  `ρ(L_ω) < 1`, for `0 < ω < 2` and a Jacobi matrix of spectral radius less than one.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Springer, 2016: Theorem 4.27 and (4.28a)–(4.28b), p. 81.
* R. S. Varga, *Matrix Iterative Analysis*, second edition, Springer Series in Computational
  Mathematics 27, 2000: (4.30), p. 123, and Theorem 4.7, p. 125.
* D. M. Young, *Iterative methods for solving partial difference equations of elliptic type*,
  Trans. Amer. Math. Soc. 76 (1954), 92–111.
-/

public section

open scoped ENNReal

namespace Matrix

/-- A nonreal solution `λ` of `(λ + e) ^ 2 = λ * k` with real `e` and `k` has modulus `|e|`. -/
private theorem norm_eq_abs_of_im_ne_zero {lam : ℂ} {e k : ℝ} (h : (lam + e) ^ 2 = lam * k)
    (him : lam.im ≠ 0) : ‖lam‖ = |e| := by
  have hre := congrArg Complex.re h
  have him' := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero, mul_zero, sub_zero] at hre him'
  have hk : k = 2 * (lam.re + e) := by
    have h0 : lam.im * (k - 2 * (lam.re + e)) = 0 := by linear_combination -him'
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact absurd h1 him
    · linarith
  have hsq : ‖lam‖ ^ 2 = |e| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]
    rw [hk] at hre
    linear_combination -hre
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 hsq

/-- A nonnegative real `x` with `(x + (d ^ 2 - a ^ 2)) ^ 2 ≤ 4 * d ^ 2 * x` is at most
`(a + d) ^ 2`. -/
private theorem le_add_sq_of_sq_le {x a d : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x)
    (h : (x + (d ^ 2 - a ^ 2)) ^ 2 ≤ 4 * d ^ 2 * x) : x ≤ (|a| + d) ^ 2 := by
  have hy : √x ^ 2 = x := Real.sq_sqrt hx
  have hy0 : 0 ≤ √x := Real.sqrt_nonneg x
  have h1 : |√x ^ 2 + (d ^ 2 - a ^ 2)| ≤ 2 * d * √x :=
    abs_le_of_sq_le_sq (by rw [mul_pow, mul_pow, hy]; linarith [h]) (by positivity)
  have h2 : |√x - d| ≤ |a| :=
    abs_le_of_sq_le_sq (by rw [sq_abs]; linarith [(abs_le.1 h1).2]) (abs_nonneg a)
  calc x = √x ^ 2 := hy.symm
    _ ≤ (|a| + d) ^ 2 := pow_le_pow_left₀ hy0 (by linarith [(abs_le.1 h2).2]) 2

/-- The real case of Young's bound: every solution `λ` of `(λ + (d ^ 2 - a ^ 2)) ^ 2 = λ * k`
with `0 ≤ k ≤ 4 * d ^ 2` has modulus at most `(a + d) ^ 2`. -/
private theorem norm_le_add_sq {lam : ℂ} {a d k : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hk0 : 0 ≤ k)
    (hk : k ≤ 4 * d ^ 2) (h : (lam + ((d ^ 2 - a ^ 2 : ℝ) : ℂ)) ^ 2 = lam * k) :
    ‖lam‖ ≤ (a + d) ^ 2 := by
  have he : |d ^ 2 - a ^ 2| ≤ (a + d) ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  by_cases him : lam.im = 0
  · lift lam to ℝ using him with x
    have hx : (x + (d ^ 2 - a ^ 2)) ^ 2 = x * k := by exact_mod_cast h
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0, ← abs_of_nonneg ha]
      exact le_add_sq_of_sq_le hd hx0 (by nlinarith [mul_le_mul_of_nonneg_left hk hx0])
    · have h1 : x * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0.le hk0
      have h2 : x + (d ^ 2 - a ^ 2) = 0 :=
        pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hx ▸ h1) (sq_nonneg _))
      rw [show x = -(d ^ 2 - a ^ 2) by linarith, abs_neg]
      exact he
  · rw [norm_eq_abs_of_im_ne_zero h him]
    exact he

/-- Beyond the optimal parameter: if `d ^ 2 < e`, every solution `λ` of `(λ + e) ^ 2 = λ * k`
with `0 ≤ k ≤ 4 * d ^ 2` has modulus `e`. -/
private theorem norm_eq_of_sq_lt {lam : ℂ} {d e k : ℝ} (he : d ^ 2 < e) (hk0 : 0 ≤ k)
    (hk : k ≤ 4 * d ^ 2) (h : (lam + e) ^ 2 = lam * k) : ‖lam‖ = e := by
  have he0 : 0 < e := (sq_nonneg d).trans_lt he
  by_cases him : lam.im = 0
  · lift lam to ℝ using him with x
    have hx : (x + e) ^ 2 = x * k := by exact_mod_cast h
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases le_or_gt x 0 with hx0 | hx0
    · have h1 : x * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 hk0
      have h2 : x + e = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (hx ▸ h1) (sq_nonneg _))
      rw [show x = -e by linarith, abs_neg, abs_of_pos he0]
    · exfalso
      nlinarith [sq_nonneg (x - e), mul_pos hx0 (sub_pos.2 he), mul_le_mul_of_nonneg_left hk hx0.le]
  · rw [norm_eq_abs_of_im_ne_zero h him, abs_of_pos he0]

/-- For `0 ≤ ω < 2`, the discriminant `1 - ω + ω ^ 2 * β ^ 2 / 4` is nonnegative exactly up to
the optimal parameter `2 / (1 + √(1 - β ^ 2))`. -/
private theorem nonneg_iff_le_omegaOpt {ω β : ℝ} (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    0 ≤ 1 - ω + ω ^ 2 * β ^ 2 / 4 ↔ ω ≤ 2 / (1 + √(1 - β ^ 2)) := by
  have hs0 : 0 ≤ √(1 - β ^ 2) := Real.sqrt_nonneg _
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt (β ^ 2) 1 with hβ | hβ
  · have hs2 : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt (sub_nonneg.2 hβ)
    have hfac : 1 - ω + ω ^ 2 * β ^ 2 / 4 =
        (1 - ω * (1 + √(1 - β ^ 2)) / 2) * (1 - ω * (1 - √(1 - β ^ 2)) / 2) := by
      linear_combination (ω ^ 2 / 4) * hs2
    have hpos : 0 < 1 - ω * (1 - √(1 - β ^ 2)) / 2 := by nlinarith
    rw [hfac, mul_nonneg_iff_of_pos_right hpos]
    constructor <;> intro h <;> linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
    exact ⟨fun _ ↦ by linarith, fun _ ↦ by nlinarith [sq_nonneg (1 - ω / 2), sq_nonneg ω]⟩

/-- Young's value of the spectral radius is less than one for `0 < ω` and `β < 1`. -/
private theorem young_formula_lt_one {ω β : ℝ} (hω0 : 0 < ω) (hω2 : ω < 2) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hc : 0 ≤ 1 - ω + ω ^ 2 * β ^ 2 / 4) :
    1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) < 1 := by
  have ha0 := Real.sqrt_nonneg (1 - ω + ω ^ 2 * β ^ 2 / 4)
  have ha2 := Real.sq_sqrt hc
  have hd : 0 ≤ ω * β / 2 := by positivity
  have hlt : √(1 - ω + ω ^ 2 * β ^ 2 / 4) < 1 - ω * β / 2 := by
    have hωβ : ω * β ≤ ω * 1 := mul_le_mul_of_nonneg_left hβ1.le hω0.le
    refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
    nlinarith [mul_lt_mul_of_pos_left hβ1 hω0]
  nlinarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Matrix ι ι ℂ}

/-- The spectral radius of a complex matrix of order at least one whose spectrum is real and
symmetric about `0` is an eigenvalue, and bounds the eigenvalues. -/
private theorem toReal_spectralRadius_mem_spectrum [Nonempty ι] {B : Matrix ι ι ℂ}
    (hreal : ∀ μ ∈ spectrum ℂ B, μ.im = 0) (hsymm : ∀ μ ∈ spectrum ℂ B, -μ ∈ spectrum ℂ B) :
    (((spectralRadius ℂ B).toReal : ℝ) : ℂ) ∈ spectrum ℂ B ∧
      ∀ μ ∈ spectrum ℂ B, μ.re ^ 2 ≤ (spectralRadius ℂ B).toReal ^ 2 := by
  obtain ⟨μ₀, hμ₀, hmax⟩ := Set.exists_max_image _ (fun μ : ℂ ↦ ‖μ‖) B.finite_spectrum
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ B)
  have hρ : spectralRadius ℂ B = ENNReal.ofReal ‖μ₀‖ := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm (iSup₂_le fun μ hμ ↦ ?_) (le_trans (by rw [ofReal_norm]) (le_iSup₂ μ₀ hμ₀))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hmax μ hμ)
  rw [hρ, ENNReal.toReal_ofReal (norm_nonneg _)]
  have hre (μ : ℂ) (hμ : μ ∈ spectrum ℂ B) : ‖μ‖ = |μ.re| := by
    lift μ to ℝ using hreal μ hμ with x
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  refine ⟨?_, fun μ hμ ↦ ?_⟩
  · lift μ₀ to ℝ using hreal μ₀ hμ₀ with x
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rwa [h]
    · rw [h, Complex.ofReal_neg]
      exact hsymm _ hμ₀
  · rw [← sq_abs μ.re, ← hre μ hμ]
    exact pow_le_pow_left₀ (norm_nonneg _) (hmax μ hμ) 2

/-- Young's relation with a real coefficient: an eigenvalue `λ` of the SOR matrix of a
consistently ordered matrix whose Jacobi matrix has real eigenvalues `μ` with `μ ^ 2 ≤ β ^ 2`
satisfies `(λ + (ω - 1)) ^ 2 = λ * k` for a real `k` with `0 ≤ k ≤ ω ^ 2 * β ^ 2`. -/
private theorem exists_sq_eq_mul_of_mem_spectrum (hA : A.IsConsistentlyOrdered)
    (hD : ∀ i, A i i ≠ 0) (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0) {β : ℝ}
    (hβ : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.re ^ 2 ≤ β ^ 2) {ω : ℝ} {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ (sorMatrix A (ω : ℂ))) :
    ∃ k : ℝ, 0 ≤ k ∧ k ≤ 4 * (ω * β / 2) ^ 2 ∧ (lam + ((ω - 1 : ℝ) : ℂ)) ^ 2 = lam * k := by
  obtain ⟨μ, hμ, h⟩ := (hA.mem_spectrum_sorMatrix_iff hD (ω : ℂ) lam).1 hlam
  have hμβ := hβ μ hμ
  lift μ to ℝ using hreal μ hμ with x
  rw [Complex.ofReal_re] at hμβ
  refine ⟨ω ^ 2 * x ^ 2, by positivity, by nlinarith [sq_nonneg ω], ?_⟩
  push_cast
  linear_combination h

/-- **Young's formula.** Let `A` be a consistently ordered complex matrix of order at least one
with nonzero diagonal entries whose Jacobi matrix has real spectrum, let `β` be the spectral
radius of the Jacobi matrix and `ω_opt = 2 / (1 + √(1 - β ^ 2))`. For `0 ≤ ω < 2` the SOR matrix
has spectral radius `1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4)` if
`ω ≤ ω_opt` and `ω - 1` otherwise. No bound on `β` is assumed; for `1 ≤ β` the square root
`√(1 - β ^ 2)` is `0` and `ω_opt = 2`. -/
theorem IsConsistentlyOrdered.spectralRadius_sorMatrix_eq_ofReal [Nonempty ι]
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0)
    (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0) {ω : ℝ} (h0 : 0 ≤ ω) (h2 : ω < 2) :
    let β := (spectralRadius ℂ (jacobiMatrix A)).toReal
    let ωopt := 2 / (1 + √(1 - β ^ 2))
    spectralRadius ℂ (sorMatrix A (ω : ℂ)) =
      ENNReal.ofReal (if ω ≤ ωopt then
        1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) else ω - 1) := by
  intro β ωopt
  obtain ⟨hβmem, hβle⟩ := toReal_spectralRadius_mem_spectrum hreal
    fun μ hμ ↦ hA.neg_mem_spectrum_jacobiMatrix hD hμ
  have hd0 : 0 ≤ ω * β / 2 := by positivity
  obtain ⟨lam₀, hlam₀⟩ :=
    spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (sorMatrix A (ω : ℂ))
  rw [spectralRadius_eq_of_unital]
  by_cases hc : 0 ≤ 1 - ω + ω ^ 2 * β ^ 2 / 4
  · rw [ite_eq_left ((nonneg_iff_le_omegaOpt h0 h2).1 hc)]
    have ha2 : √(1 - ω + ω ^ 2 * β ^ 2 / 4) ^ 2 = 1 - ω + (ω * β / 2) ^ 2 := by
      rw [Real.sq_sqrt hc]
      ring
    have hR : 1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) =
        (√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) ^ 2 := by
      rw [add_sq, ha2]
      ring
    have he : ω - 1 = (ω * β / 2) ^ 2 - √(1 - ω + ω ^ 2 * β ^ 2 / 4) ^ 2 := by linarith
    rw [hR]
    refine le_antisymm (iSup₂_le fun lam hlam ↦ ?_) ?_
    · obtain ⟨k, hk0, hk, h⟩ := exists_sq_eq_mul_of_mem_spectrum hA hD hreal hβle hlam
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_le_add_sq (Real.sqrt_nonneg _) hd0 hk0 hk (he ▸ h))
    · have hid : ((√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) ^ 2 + ω - 1) ^ 2 =
          (√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) ^ 2 * ω ^ 2 * β ^ 2 := by
        rw [show (√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) ^ 2 + ω - 1 =
          2 * (ω * β / 2) * (√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) by linear_combination he]
        ring
      have hmem : (((√(1 - ω + ω ^ 2 * β ^ 2 / 4) + ω * β / 2) ^ 2 : ℝ) : ℂ) ∈
          spectrum ℂ (sorMatrix A (ω : ℂ)) :=
        (hA.mem_spectrum_sorMatrix_iff hD (ω : ℂ) _).2 ⟨β, hβmem, by exact_mod_cast hid⟩
      refine le_trans ?_ (le_iSup₂ _ hmem)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  · rw [ite_eq_right (mt (nonneg_iff_le_omegaOpt h0 h2).2 hc)]
    have he : (ω * β / 2) ^ 2 < ω - 1 := by
      rw [not_le] at hc
      linarith
    have hall : ∀ lam ∈ spectrum ℂ (sorMatrix A (ω : ℂ)), ‖lam‖ = ω - 1 := fun lam hlam ↦ by
      obtain ⟨k, hk0, hk, h⟩ := exists_sq_eq_mul_of_mem_spectrum hA hD hreal hβle hlam
      exact norm_eq_of_sq_lt he hk0 hk h
    refine le_antisymm (iSup₂_le fun lam hlam ↦ ?_) (le_trans ?_ (le_iSup₂ lam₀ hlam₀))
    · rw [← ofReal_norm, hall lam hlam]
    · rw [← ofReal_norm, hall lam₀ hlam₀]

/-- **Young's formula, with convergence.** Let `A` be a consistently ordered complex matrix of
order at least one with nonzero diagonal entries, whose Jacobi matrix has real spectrum and
spectral radius `β < 1`, and let `ω_opt = 2 / (1 + √(1 - β ^ 2))`. For `0 < ω < 2` the SOR matrix
has spectral radius `1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4)` if
`ω ≤ ω_opt` and `ω - 1` otherwise, and this is less than one. -/
theorem IsConsistentlyOrdered.spectralRadius_sorMatrix_eq [Nonempty ι]
    (hA : A.IsConsistentlyOrdered) (hD : ∀ i, A i i ≠ 0)
    (hreal : ∀ μ ∈ spectrum ℂ (jacobiMatrix A), μ.im = 0)
    (hβ : spectralRadius ℂ (jacobiMatrix A) < 1) {ω : ℝ} (h0 : 0 < ω) (h2 : ω < 2) :
    let β := (spectralRadius ℂ (jacobiMatrix A)).toReal
    let ωopt := 2 / (1 + √(1 - β ^ 2))
    spectralRadius ℂ (sorMatrix A (ω : ℂ)) =
        ENNReal.ofReal (if ω ≤ ωopt then
          1 - ω + ω ^ 2 * β ^ 2 / 2 + ω * β * √(1 - ω + ω ^ 2 * β ^ 2 / 4) else ω - 1) ∧
      spectralRadius ℂ (sorMatrix A (ω : ℂ)) < 1 := by
  intro β ωopt
  have heq := hA.spectralRadius_sorMatrix_eq_ofReal hD hreal h0.le h2
  refine ⟨heq, ?_⟩
  have hβ1 : β < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hβ)
  rw [heq, ENNReal.ofReal_lt_one]
  split_ifs with hω
  · exact young_formula_lt_one h0 h2 ENNReal.toReal_nonneg hβ1
      ((nonneg_iff_le_omegaOpt h0.le h2).2 hω)
  · linarith

end Matrix
