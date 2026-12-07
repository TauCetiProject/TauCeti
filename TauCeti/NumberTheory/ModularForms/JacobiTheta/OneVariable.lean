/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Transformation identities and estimates for the one-variable Jacobi theta function

Transformation identities, holomorphy of `z ↦ jacobiTheta (2 * z)` on `ℍ`, a positivity
statement and two estimates for Mathlib's `jacobiTheta`, `θ(τ) = ∑_n e^{πi n² τ}`, complementing
the transformation laws in `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`.

## Main results

* `TauCeti.jacobiTheta_intCast_div_add`: splitting `θ(a/N + δ)` into residue classes modulo `N`
  for `aN` even, followed by the functional equation on each class.
* `TauCeti.jacobiTheta_sub_natCast_div_two`: splitting `n` by parity,
  `θ(τ - N/2) = e^{-πiN/2} θ(τ) + (1 - e^{-πiN/2}) θ(4τ)` for every natural number `N`.
* `TauCeti.jacobiTheta_I_mul`: the functional equation on the imaginary axis,
  `θ(iy) = θ(i/y) / √y` (both sides are `0` for `y ≤ 0`).
* `TauCeti.jacobiTheta_one_add_I_mul`: the functional equation on the line `re τ = 1`,
  `θ(1 + iy) = ∑_n e^{-π (n - 1/2)² / y} / √y` (both sides are `0` for `y ≤ 0`).
* `TauCeti.jacobiTheta_one_add_I_mul_pos`: hence `θ(1 + iy)` is a positive real number, although
  its terms `(-1)^n e^{-π n² y}` alternate in sign.
* `TauCeti.norm_jacobiTheta₂_sub_one_le`: for real `z`, `‖θ₂(z, τ) - 1‖ ≤ ‖θ(i im τ) - 1‖`.
* `TauCeti.tendsto_jacobiTheta_comap_im_atTop`: `θ(τ) → 1` as `im τ → ∞`.
* `TauCeti.mdifferentiable_jacobiTheta_two_mul`: `z ↦ jacobiTheta (2 * z)` is holomorphic on `ℍ`.

The rational-cusp splitting is adapted from B. Braams, `lean-DLMF`,
`DLMF/Theta/GaussReciprocity.lean` (`jacobiTheta_rational_add`).
-/

public section

open Complex Filter Topology
open scoped Manifold Real ComplexOrder UpperHalfPlane

namespace TauCeti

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
    simp [Complex.div_im]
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
      ← (Complex.exp_periodic.int_mul (-(b * q ^ 2 + a * q * (r : ℕ)))) _]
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

/-- Splitting `θ(τ - N/2)` by the parity of `n`: the shift multiplies the even terms by `1` and
the odd terms by `e^{-πiN/2}`, and the even terms alone form `θ(4τ)`. -/
theorem jacobiTheta_sub_natCast_div_two (N : ℕ) {τ : ℂ} :
    jacobiTheta (τ - N / 2) = cexp (-π * I * N / 2) * jacobiTheta τ +
      (1 - cexp (-π * I * N / 2)) * jacobiTheta (4 * τ) := by
  by_cases hτ : τ.im ≤ 0
  · -- all three series are not summable, so all three values are `0`
    have h0 (σ : ℂ) (hσ : σ.im ≤ 0) : jacobiTheta σ = 0 := by
      rw [jacobiTheta_eq_jacobiTheta₂]
      exact jacobiTheta₂_undef 0 hσ
    rw [h0 τ hτ, h0 (4 * τ) (by simpa using (by linarith : 4 * τ.im ≤ 0)),
      h0 (τ - N / 2) (by simpa [← ofReal_natCast, ← ofReal_ofNat, ← ofReal_div] using hτ)]
    ring
  rw [not_le] at hτ
  -- Adding an integer multiple of `2πi` does not change `cexp`.
  have hper (x : ℂ) (k : ℤ) : cexp (x + k * (2 * π * I)) = cexp x := by
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hτ' : 0 < (τ - N / 2).im := by
    rw [sub_im, ← ofReal_natCast, ← ofReal_ofNat, ← ofReal_div, ofReal_im, sub_zero]
    exact hτ
  have hsplit (σ : ℂ) (hσ : 0 < σ.im) : jacobiTheta σ =
      ∑' q : ℤ, jacobiTheta₂_term (2 * q) 0 σ + ∑' q : ℤ, jacobiTheta₂_term (2 * q + 1) 0 σ := by
    rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂,
      tsum_int_eq_sum_fin_tsum ((summable_jacobiTheta₂_term_iff _ _).2 hσ) 2, Fin.sum_univ_two]
    simp [mul_comm]
  -- Even terms see the shift by `-N/2` as a multiple of `2πi`, odd terms as `-πiN/2`.
  have heven (q : ℤ) : jacobiTheta₂_term (2 * q) 0 (τ - N / 2) = jacobiTheta₂_term q 0 (4 * τ) := by
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← hper _ (q ^ 2 * N)]
    congr 1
    push_cast
    ring
  have hodd (q : ℤ) : jacobiTheta₂_term (2 * q + 1) 0 (τ - N / 2) =
      cexp (-π * I * N / 2) * jacobiTheta₂_term (2 * q + 1) 0 τ := by
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add,
      ← hper _ ((q ^ 2 + q) * N)]
    congr 1
    push_cast
    ring
  have h4 : ∑' q : ℤ, jacobiTheta₂_term q 0 (4 * τ) = ∑' q : ℤ, jacobiTheta₂_term (2 * q) 0 τ := by
    refine tsum_congr fun q ↦ ?_
    rw [jacobiTheta₂_term, jacobiTheta₂_term]
    congr 1
    push_cast
    ring
  rw [hsplit _ hτ', hsplit _ hτ, tsum_congr heven, tsum_congr hodd, tsum_mul_left, h4,
    jacobiTheta_eq_jacobiTheta₂ (4 * τ), jacobiTheta₂, h4]
  ring

/-- The functional equation on the imaginary axis: `θ(iy) = θ(i/y) / √y`. For `y ≤ 0` both sides
vanish, since `jacobiTheta` is `0` off the upper half-plane. -/
theorem jacobiTheta_I_mul {y : ℝ} :
    jacobiTheta (I * y) = jacobiTheta (I / y) / √y := by
  rcases le_or_gt y 0 with hy | hy
  · -- the right-hand side vanishes since `√y = 0`, the left-hand side since `im (I * y) = y ≤ 0`
    rw [Real.sqrt_eq_zero_of_nonpos hy, ofReal_zero, div_zero, jacobiTheta_eq_jacobiTheta₂]
    exact jacobiTheta₂_undef 0 (by simpa using hy)
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_functional_equation, jacobiTheta_eq_jacobiTheta₂]
  have h1 : -I * (I * y) = y := by rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have h2 : -1 / (I * y) = I / y := by field_simp; rw [I_sq]
  have h3 : (y : ℂ) ^ (1 / 2 : ℂ) = (√y : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hy.le]
    norm_num
  rw [h1, h2, h3]
  simp [div_eq_inv_mul]

/-- The series `∑_n e^{-π (n - 1/2)² / y}` is the Gaussian lattice sum `Z(1/2, s)` of width
`s = √(y / (2π))`. -/
private theorem tsum_exp_sub_half_sq_eq_gaussianLatticeSum {y : ℝ} (hy : 0 < y) :
    ∑' n : ℤ, Real.exp (-π * (n - 1 / 2) ^ 2 / y) =
      Real.gaussianLatticeSum (1 / 2) √(y / (2 * π)) := by
  rw [Real.gaussianLatticeSum_def, Real.sq_sqrt (by positivity)]
  refine tsum_congr fun n ↦ ?_
  congr 1
  field_simp

/-- The functional equation on the line `re τ = 1`: `θ(1 + iy) = ∑_n e^{-π (n - 1/2)² / y} / √y`
for `y > 0`, and both sides vanish for `y ≤ 0`. The shift by `1` multiplies the `n`-th term of
`θ(iy)` by `(-1)^n`, and the series `√y ∑_n (-1)^n e^{-π n² y}` is the Fourier expansion of the
Gaussian lattice sum `∑_n e^{-π (n - 1/2)² / y}` (`Real.gaussianLatticeSum_eq_fourier`). -/
theorem jacobiTheta_one_add_I_mul {y : ℝ} :
    jacobiTheta (1 + I * y) = ((∑' n : ℤ, Real.exp (-π * (n - 1 / 2) ^ 2 / y)) / √y : ℝ) := by
  rcases le_or_gt y 0 with hy | hy
  · -- the right-hand side vanishes since `√y = 0`, the left-hand side since `im (1 + I * y) ≤ 0`
    rw [Real.sqrt_eq_zero_of_nonpos hy, div_zero, jacobiTheta_eq_jacobiTheta₂]
    simpa using jacobiTheta₂_undef 0 (by simpa using hy)
  have hroot : √(2 * π) * |√(y / (2 * π))| = √y := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  rw [tsum_exp_sub_half_sq_eq_gaussianLatticeSum hy, Real.gaussianLatticeSum_eq_fourier, hroot,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hy), Real.sq_sqrt (by positivity), ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  -- Since `n² ≡ n (mod 2)`, the `n`-th term of `θ(1 + iy)` is `(-1)^n e^{-π n² y}`.
  obtain ⟨m, hm⟩ := Int.even_mul_pred_self n
  have hm' : (n : ℂ) * (n - 1) = m + m := by exact_mod_cast hm
  have hcos : Real.cos (2 * π * n * (1 / 2)) = (-1) ^ n := by
    rw [← Real.cos_int_mul_pi]
    ring_nf
  have harg : -2 * π ^ 2 * (y / (2 * π)) * (n : ℝ) ^ 2 = -π * n ^ 2 * y := by
    field_simp
  rw [hcos, harg, show π * I * (n : ℂ) ^ 2 * (1 + I * y) =
      n * (π * I) + m * (2 * π * I) + ((-π * n ^ 2 * y : ℝ) : ℂ) by
        push_cast
        linear_combination (π * I) * hm' + π * n ^ 2 * y * I_sq,
    Complex.exp_add, Complex.exp_add, Complex.exp_intCast_mul, exp_pi_mul_I,
    exp_int_mul_two_pi_mul_I]
  push_cast
  ring

/-- **`θ(1 + iy)` is a positive real number** for `y > 0`, although its terms
`(-1)^n e^{-π n² y}` alternate in sign: by the functional equation
`jacobiTheta_one_add_I_mul` it is a Gaussian lattice sum divided by `√y`. -/
theorem jacobiTheta_one_add_I_mul_pos {y : ℝ} (hy : 0 < y) : 0 < jacobiTheta (1 + I * y) := by
  rw [jacobiTheta_one_add_I_mul, zero_lt_real, tsum_exp_sub_half_sq_eq_gaussianLatticeSum hy]
  exact div_pos (Real.gaussianLatticeSum_pos _ (by positivity)) (Real.sqrt_pos.mpr hy)

/-- For real `z`, the two-variable theta function `θ₂(z, τ)` is at least as close to `1` as
`θ(i im τ)`: its terms have the absolute values `e^{-π n² im τ}` of the terms of `θ(i im τ)`. -/
theorem norm_jacobiTheta₂_sub_one_le {z τ : ℂ} (hz : z.im = 0) :
    ‖jacobiTheta₂ z τ - 1‖ ≤ ‖jacobiTheta (I * τ.im) - 1‖ := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · -- both theta values vanish
    rw [jacobiTheta₂_undef z hτ, jacobiTheta_eq_jacobiTheta₂,
      jacobiTheta₂_undef 0 (by simpa using hτ)]
  -- The common absolute values of the terms, kept opaque so that `simp` does not unfold them.
  obtain ⟨b, hb⟩ : ∃ b : ℤ → ℝ, b = fun n : ℤ ↦ Real.exp (-π * (n : ℝ) ^ 2 * τ.im) := ⟨_, rfl⟩
  have hterm (n : ℤ) : jacobiTheta₂_term n 0 (I * τ.im) = b n := by
    rw [hb, jacobiTheta₂_term, ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hnorm (n : ℤ) : ‖jacobiTheta₂_term n z τ‖ = b n := by
    rw [norm_jacobiTheta₂_term, hz, hb]
    ring_nf
  have hsa := (summable_jacobiTheta₂_term_iff z τ).2 hτ
  have hsb : Summable b := by simpa only [hnorm] using hsa.norm
  have hb0 (n : ℤ) : 0 ≤ if n = 0 then 0 else b n := by
    split_ifs
    · exact le_rfl
    · rw [hb]
      exact (Real.exp_pos _).le
  have ha : jacobiTheta₂ z τ - 1 = ∑' n, if n = 0 then 0 else jacobiTheta₂_term n z τ := by
    rw [jacobiTheta₂, hsa.tsum_eq_add_tsum_ite 0, jacobiTheta₂_term]
    simp
  have hb' : jacobiTheta (I * τ.im) - 1 = ((∑' n, if n = 0 then 0 else b n : ℝ) : ℂ) := by
    rw [jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂]
    simp_rw [hterm]
    rw [← ofReal_tsum, hsb.tsum_eq_add_tsum_ite 0, ofReal_add]
    simp [hb]
  have hupd (n : ℤ) :
      ‖if n = 0 then 0 else jacobiTheta₂_term n z τ‖ = if n = 0 then 0 else b n := by
    split_ifs
    · exact norm_zero
    · exact hnorm n
  rw [ha, hb', norm_real, Real.norm_of_nonneg (tsum_nonneg hb0)]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq (tsum_congr hupd)
  simp only [hupd]
  exact (hasSum_ite_sub_hasSum hsb.hasSum 0).summable

/-- The theta function tends to `1` as `im τ → ∞`. -/
theorem tendsto_jacobiTheta_comap_im_atTop :
    Tendsto jacobiTheta (comap im atTop) (𝓝 1) := by
  have hθ : jacobiTheta = jacobiTheta₂ 0 := funext jacobiTheta_eq_jacobiTheta₂
  rw [hθ]
  exact tendsto_jacobiTheta₂_comap_im_atTop 0

/-- `z ↦ jacobiTheta (2 * z)` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_jacobiTheta_two_mul :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ ↦ jacobiTheta (2 * (z : ℂ))) := fun z ↦
  have h : DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta (2 * w)) (z : ℂ) :=
    (differentiableAt_jacobiTheta (by simpa using mul_pos two_pos z.im_pos)).comp (z : ℂ)
      (differentiableAt_id.const_mul 2)
  h.mdifferentiableAt.comp z z.mdifferentiable_coe

end TauCeti
