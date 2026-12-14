/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Analysis.MvPolynomial.L1Norm
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Data.Matrix.Mul

/-!
# Rapid decay on vertical strips

A function `ν` on `ℂⁿ = ι → ℂ` decays rapidly on vertical strips
(`TauCeti.HasRapidVerticalDecay`) if on every strip `‖Re z‖ ≤ M`, for the sup norm of the real
parts, `(1 + ‖z‖) ^ r * ‖ν z‖` is bounded for every `r : ℕ`. Entire functions with this decay and
prescribed zeros are used to construct the spectral symbols from which Schwartz multipliers on real
reductive groups are built.

The damping factor `exp (∑ i, z i ^ (2 * m))` with `m` odd has exponent of real part at most
`-‖z‖ ^ (2 * m) + O((1 + ‖z‖) ^ (2 * m - 1))` on each vertical strip, because
`(i y) ^ (2 * m) = -y ^ (2 * m)`; since `‖exp w‖ = exp (Re w)`, the factor has norm at most
`exp (-‖z‖ ^ (2 * m) + O((1 + ‖z‖) ^ (2 * m - 1)))` there. It therefore beats every bound
`exp (C * (1 + ‖z‖) ^ D)` with `D < 2 * m` there (`TauCeti.hasRapidVerticalDecay_mul_cexp_sum_pow`),
and it has no zeros. Its use to interpolate polynomial zero fibres is in
`TauCeti.Analysis.Complex.VerticalStrip.RapidDecay.Interpolation`.

The condition is stated in coordinates, but it does not depend on them: the complexification of an
invertible real-linear change of coordinates, given by a real matrix, preserves it
(`TauCeti.hasRapidVerticalDecay_comp_mulVec_iff`). So on the complexification of a
finite-dimensional real space it does not depend on the choice of real basis.

## Main definitions

* `TauCeti.HasRapidVerticalDecay`: rapid decay on vertical strips.

## Main results

* `TauCeti.HasRapidVerticalDecay.mul_of_norm_le`: rapid decay survives multiplication by a
  function of polynomial growth on vertical strips, in particular by a polynomial
  (`TauCeti.HasRapidVerticalDecay.mul_eval`).
* `TauCeti.hasRapidVerticalDecay_mul_cexp_sum_pow`: the damping factor turns a bound
  `exp (C * (1 + ‖z‖) ^ D)` into rapid vertical decay.
* `TauCeti.HasRapidVerticalDecay.comp_mulVec`, `TauCeti.hasRapidVerticalDecay_comp_mulVec_iff`:
  rapid decay pulls back along the complexification of an injective real matrix, and is invariant
  under an invertible one.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Proposition 2.4
  and Remark 2.7.
-/

public section

open Complex Finset MvPolynomial

open scoped Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- A function on `ι → ℂ` *decays rapidly on vertical strips* if on each strip `‖Re z‖ ≤ M`,
for the sup norm of the real parts, `(1 + ‖z‖) ^ r * ‖ν z‖` is bounded for every `r : ℕ`. -/
def HasRapidVerticalDecay (ν : (ι → ℂ) → ℂ) : Prop :=
  ∀ M : ℝ, ∀ r : ℕ, ∃ C : ℝ, ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → (1 + ‖z‖) ^ r * ‖ν z‖ ≤ C

variable {μ ν : (ι → ℂ) → ℂ}

/-- The defining property of `HasRapidVerticalDecay`. -/
theorem hasRapidVerticalDecay_def : HasRapidVerticalDecay ν ↔ ∀ M : ℝ, ∀ r : ℕ, ∃ C : ℝ,
    ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → (1 + ‖z‖) ^ r * ‖ν z‖ ≤ C :=
  Iff.rfl

/-- The zero function decays rapidly on vertical strips. -/
@[simp]
theorem hasRapidVerticalDecay_zero : HasRapidVerticalDecay fun _ : ι → ℂ ↦ (0 : ℂ) :=
  fun _ _ ↦ ⟨0, fun _ _ ↦ by simp⟩

namespace HasRapidVerticalDecay

/-- A function dominated by a rapidly vertically decreasing function decays rapidly. -/
theorem mono (hν : HasRapidVerticalDecay ν) (h : ∀ z, ‖μ z‖ ≤ ‖ν z‖) :
    HasRapidVerticalDecay μ := by
  intro M r
  obtain ⟨C, hC⟩ := hν M r
  exact ⟨C, fun z hz ↦ (mul_le_mul_of_nonneg_left (h z) (by positivity)).trans (hC z hz)⟩

/-- Rapid vertical decay is closed under addition. -/
theorem add (hμ : HasRapidVerticalDecay μ) (hν : HasRapidVerticalDecay ν) :
    HasRapidVerticalDecay (μ + ν) := by
  intro M r
  obtain ⟨C, hC⟩ := hμ M r
  obtain ⟨C', hC'⟩ := hν M r
  refine ⟨C + C', fun z hz ↦ ?_⟩
  calc
    _ ≤ (1 + ‖z‖) ^ r * (‖μ z‖ + ‖ν z‖) := by gcongr; exact norm_add_le _ _
    _ = (1 + ‖z‖) ^ r * ‖μ z‖ + (1 + ‖z‖) ^ r * ‖ν z‖ := mul_add _ _ _
    _ ≤ C + C' := add_le_add (hC z hz) (hC' z hz)

/-- Rapid vertical decay survives multiplication by a function `μ` of polynomial growth on
vertical strips: on each strip `‖Re z‖ ≤ M`, `‖μ z‖ ≤ C * (1 + ‖z‖) ^ k` for some `C` and `k`. -/
theorem mul_of_norm_le (hν : HasRapidVerticalDecay ν)
    (hμ : ∀ M : ℝ, ∃ C : ℝ, ∃ k : ℕ, ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M →
      ‖μ z‖ ≤ C * (1 + ‖z‖) ^ k) :
    HasRapidVerticalDecay (μ * ν) := by
  intro M r
  obtain ⟨C, k, hC⟩ := hμ M
  obtain ⟨C', hC'⟩ := hν M (r + k)
  refine ⟨max C 0 * C', fun z hz ↦ ?_⟩
  have hμz : ‖μ z‖ ≤ max C 0 * (1 + ‖z‖) ^ k :=
    (hC z hz).trans (by gcongr; exact le_max_left _ _)
  calc
    (1 + ‖z‖) ^ r * ‖(μ * ν) z‖ ≤ (1 + ‖z‖) ^ r * (max C 0 * (1 + ‖z‖) ^ k * ‖ν z‖) := by
      rw [Pi.mul_apply, norm_mul]
      gcongr
    _ = max C 0 * ((1 + ‖z‖) ^ (r + k) * ‖ν z‖) := by ring
    _ ≤ max C 0 * C' := mul_le_mul_of_nonneg_left (hC' z hz) (le_max_right C 0)

/-- Rapid vertical decay is preserved by scalar multiples. -/
theorem const_mul (hν : HasRapidVerticalDecay ν) (c : ℂ) :
    HasRapidVerticalDecay fun z ↦ c * ν z :=
  hν.mul_of_norm_le (μ := fun _ ↦ c) fun _ ↦ ⟨‖c‖, 0, fun _ _ ↦ by simp⟩

/-- Rapid vertical decay survives multiplication by a polynomial, which grows at most like
`(1 + ‖z‖) ^ deg p`. -/
theorem mul_eval (hν : HasRapidVerticalDecay ν) (p : MvPolynomial ι ℂ) :
    HasRapidVerticalDecay fun z ↦ eval z p * ν z :=
  hν.mul_of_norm_le (μ := fun z ↦ eval z p) fun _ ↦
    ⟨p.l1Norm, p.totalDegree, fun z _ ↦ p.norm_eval_le_l1Norm_mul_one_add_norm_pow z⟩

end HasRapidVerticalDecay

/-! ### The damping factor -/

/-- On a vertical strip `|Re w| ≤ M`, the real part of `w ^ (2 * m)` for odd `m` is at most
`-‖w‖ ^ (2 * m) + 2 (2 m) M ‖w‖ ^ (2 * m - 1)`, since `(i y) ^ (2 * m) = -y ^ (2 * m)`. -/
private theorem re_pow_le {m : ℕ} (hm : Odd m) {M : ℝ} {w : ℂ} (hw : |w.re| ≤ M) :
    (w ^ (2 * m)).re ≤ -‖w‖ ^ (2 * m) + 2 * (2 * m) * M * ‖w‖ ^ (2 * m - 1) := by
  have hy : ‖I * w.im‖ ≤ ‖w‖ := by simpa using abs_im_le_norm w
  -- The imaginary part alone contributes `-|Im w| ^ (2 * m)`.
  have hI2m : I ^ (2 * m) = -1 := by rw [pow_mul, I_sq, hm.neg_one_pow]
  have hI : ((I * w.im) ^ (2 * m)).re = -|w.im| ^ (2 * m) := by
    rw [mul_pow, hI2m]
    simp [← ofReal_pow, (even_two_mul m).pow_abs]
  -- Replacing `I * Im w` by `w` changes the power by at most `|Re w| (2 m) ‖w‖ ^ (2 m - 1)`.
  have hdiff : ‖w ^ (2 * m) - (I * w.im) ^ (2 * m)‖ ≤ M * (2 * m) * ‖w‖ ^ (2 * m - 1) := by
    have hsub : w - I * w.im = w.re := by apply Complex.ext <;> simp
    calc
      _ ≤ (2 * m : ℕ) * ‖w‖ ^ (2 * m - 1) * ‖w - I * w.im‖ :=
        norm_pow_sub_pow_le le_rfl hy _
      _ = |w.re| * (2 * m) * ‖w‖ ^ (2 * m - 1) := by
        rw [hsub, norm_real, Real.norm_eq_abs]
        push_cast
        ring
      _ ≤ _ := by gcongr
  have hnorm : ‖w‖ ^ (2 * m) - |w.im| ^ (2 * m) ≤ M * (2 * m) * ‖w‖ ^ (2 * m - 1) := by
    have hre : ‖w‖ - |w.im| ≤ M := by linarith [norm_le_abs_re_add_abs_im w]
    -- Bernoulli's inequality at `‖w‖`, shifted by `|Im w| - ‖w‖`.
    have h := pow_add_mul_le_add_pow (a := ‖w‖) (b := |w.im| - ‖w‖) (norm_nonneg _)
      (by linarith [abs_nonneg w.im, norm_nonneg w]) (2 * m)
    rw [add_sub_cancel] at h
    have : ((2 * m : ℕ) : ℝ) * ‖w‖ ^ (2 * m - 1) * (‖w‖ - |w.im|) ≤
        ((2 * m : ℕ) : ℝ) * ‖w‖ ^ (2 * m - 1) * M := by
      gcongr
    push_cast at h this ⊢
    linarith
  have hre := re_le_norm (w ^ (2 * m) - (I * w.im) ^ (2 * m))
  rw [sub_re, hI] at hre
  linarith

/-- On a vertical strip `‖Re z‖ ≤ M`, the real part of `∑ i, z i ^ (2 * m)` for odd `m` is at
most `-‖z‖ ^ (2 * m) + K ‖z‖ ^ (2 * m - 1)` with `K = 2 (2 m) M |ι|`. -/
private theorem re_sum_pow_le {m : ℕ} (hm : Odd m) {M : ℝ} {z : ι → ℂ}
    (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    (∑ i, z i ^ (2 * m)).re ≤
      -‖z‖ ^ (2 * m) + 2 * (2 * m) * M * Fintype.card ι * ‖z‖ ^ (2 * m - 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have hzi : ∀ i, |(z i).re| ≤ M := fun i ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun i ↦ (z i).re) i).trans hz
  -- The sup norm is one of the coordinate norms, so its power is at most the sum of powers.
  have hsup : ‖z‖ ^ (2 * m) ≤ ∑ i, ‖z i‖ ^ (2 * m) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Subsingleton.elim z 0, hm.pos.ne']
    · obtain ⟨⟨i, hi⟩, -⟩ := IsGreatest.pi_norm z
      rw [← hi]
      exact single_le_sum (f := fun i ↦ ‖z i‖ ^ (2 * m)) (fun _ _ ↦ by positivity) (mem_univ i)
  have hsum : ∑ i, ‖z i‖ ^ (2 * m - 1) ≤ Fintype.card ι * ‖z‖ ^ (2 * m - 1) := by
    simpa using sum_le_card_nsmul univ (fun i ↦ ‖z i‖ ^ (2 * m - 1)) _
      fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
  rw [re_sum]
  calc
    _ ≤ ∑ i, (-‖z i‖ ^ (2 * m) + 2 * (2 * m) * M * ‖z i‖ ^ (2 * m - 1)) :=
      sum_le_sum fun i _ ↦ re_pow_le hm (hzi i)
    _ = -∑ i, ‖z i‖ ^ (2 * m) + 2 * (2 * m) * M * ∑ i, ‖z i‖ ^ (2 * m - 1) := by
      rw [sum_add_distrib, sum_neg_distrib, mul_sum]
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (2 * m) * M)
      nlinarith

/-- For `B, t ≥ 0`, `B (1 + t) ^ n - t ^ (n + 1) ≤ (B + n + 1) ^ (n + 1)`: replacing `t` by
`u = 1 + t` costs at most `(n + 1) u ^ n`, and `B' u ^ n - u ^ (n + 1)` is negative once
`u ≥ B'`. -/
private theorem mul_one_add_pow_sub_pow_succ_le {B t : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (n : ℕ) :
    B * (1 + t) ^ n - t ^ (n + 1) ≤ (B + (n + 1)) ^ (n + 1) := by
  -- Replacing `t` by `1 + t` costs at most `(n + 1) (1 + t) ^ n`, by Bernoulli's inequality.
  have hstep : (1 + t) ^ (n + 1) - t ^ (n + 1) ≤ (n + 1) * (1 + t) ^ n := by
    have h := pow_add_mul_le_add_pow (a := 1 + t) (b := t - (1 + t)) (by positivity)
      (by linarith) (n + 1)
    rw [add_sub_cancel] at h
    push_cast at h
    linarith
  set u := 1 + t
  have hu : 0 ≤ u := by positivity
  set B' := B + (n + 1)
  have hB' : 0 ≤ B' := by positivity
  have hpoly : B' * u ^ n - u ^ (n + 1) ≤ B' ^ (n + 1) := by
    rcases le_total u B' with huB | huB
    · have : B' * u ^ n ≤ B' * B' ^ n := by gcongr
      rw [pow_succ' B']
      nlinarith [pow_nonneg hu (n + 1)]
    · have : B' * u ^ n ≤ u * u ^ n := by gcongr
      rw [pow_succ' u]
      nlinarith [pow_nonneg hB' (n + 1)]
  simp only [B'] at hpoly
  nlinarith

/-- **Vertical damping.** If `‖Φ z‖ ≤ exp (C * (1 + ‖z‖) ^ D)` everywhere and `m` is odd with
`D < 2 * m`, then `Φ z * exp (∑ i, z i ^ (2 * m))` decays rapidly on vertical strips. -/
theorem hasRapidVerticalDecay_mul_cexp_sum_pow {Φ : (ι → ℂ) → ℂ} {C : ℝ} {D m : ℕ}
    (hm : Odd m) (hD : D < 2 * m) (hΦ : ∀ z, ‖Φ z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ D)) :
    HasRapidVerticalDecay fun z ↦ Φ z * cexp (∑ i, z i ^ (2 * m)) := by
  intro M r
  obtain ⟨n, hn⟩ : ∃ n, 2 * m = n + 1 := ⟨2 * m - 1, by have := hm.pos; omega⟩
  have hn1 : 2 * m - 1 = n := by omega
  have hD' : D ≤ n := by omega
  have hn0 : n ≠ 0 := by have := hm.pos; omega
  set M' := max M 0
  set K : ℝ := 2 * (2 * m) * M' * Fintype.card ι
  set B : ℝ := r + |C| + K
  have hB : 0 ≤ B := by positivity
  refine ⟨Real.exp ((B + (n + 1)) ^ (n + 1)), fun z hz ↦ ?_⟩
  set t := ‖z‖
  set u := 1 + t
  have ht : 0 ≤ t := norm_nonneg z
  have hu : 1 ≤ u := le_add_of_nonneg_right ht
  have hre : (∑ i, z i ^ (2 * m)).re ≤ -t ^ (n + 1) + K * t ^ n := by
    simpa [hn, hn1, K] using re_sum_pow_le hm (hz.trans (le_max_left M 0))
  -- Each term of the exponent is at most a multiple of `u ^ n`.
  have hr : (1 + t) ^ r ≤ Real.exp (r * u ^ n) :=
    calc
      (1 + t) ^ r ≤ Real.exp t ^ r := by gcongr; linarith [Real.add_one_le_exp t]
      _ = Real.exp (r * t) := (Real.exp_natCast_mul ..).symm
      _ ≤ _ := by
        gcongr
        exact (by linarith : t ≤ u).trans (le_self_pow₀ hu hn0)
  have hC : C * u ^ D ≤ |C| * u ^ n :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hD') (abs_nonneg C))
  have hKt : K * t ^ n ≤ K * u ^ n := by gcongr; linarith
  rw [norm_mul, norm_exp]
  calc
    (1 + t) ^ r * (‖Φ z‖ * Real.exp (∑ i, z i ^ (2 * m)).re) ≤
        Real.exp (r * u ^ n) * (Real.exp (C * u ^ D) * Real.exp (-t ^ (n + 1) + K * t ^ n)) := by
      gcongr
      exact hΦ z
    _ = Real.exp (r * u ^ n + C * u ^ D + (-t ^ (n + 1) + K * t ^ n)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ Real.exp (B * (1 + t) ^ n - t ^ (n + 1)) := by
      gcongr
      simp only [B]
      linarith
    _ ≤ _ := Real.exp_le_exp.mpr (mul_one_add_pow_sub_pow_succ_le hB ht n)

section linftyOp

attribute [local instance] Matrix.linftyOpNormedAddCommGroup

/-- The complexification `z ↦ A *ᵥ z` of a real matrix `A` sends the vertical strip of width `M`
into the vertical strip of width `‖A‖ M`, for the `L∞` operator norm of `A`: the real part of
`A *ᵥ z` is `A` applied to the real part of `z`. -/
theorem norm_re_map_ofReal_mulVec_le {κ : Type*} [Fintype κ] (A : Matrix κ ι ℝ) {z : ι → ℂ}
    {M : ℝ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) : ‖fun k ↦ (A.map (↑) *ᵥ z) k |>.re‖ ≤ ‖A‖ * M := by
  have hre : (fun k ↦ (A.map (↑) *ᵥ z) k |>.re) = A *ᵥ fun i ↦ (z i).re := by
    ext k
    simp [Matrix.mulVec, dotProduct, Complex.re_sum]
  rw [hre]
  exact (Matrix.linfty_opNorm_mulVec A _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))

end linftyOp

/-- **Pullback along a real change of coordinates.** Let `A` be a real matrix whose linear map
`(ι → ℝ) → (κ → ℝ)` is injective. If `ν` decays rapidly on vertical strips of `κ → ℂ`, so does
`ν` composed with the complexification `z ↦ A *ᵥ z` of that map. -/
theorem HasRapidVerticalDecay.comp_mulVec {κ : Type*} [Fintype κ] {ν : (κ → ℂ) → ℂ}
    (hν : HasRapidVerticalDecay ν) {A : Matrix κ ι ℝ} (hA : Function.Injective A.mulVec) :
    HasRapidVerticalDecay fun z ↦ ν (A.map (↑) *ᵥ z) := by
  classical
  let := Matrix.linftyOpNormedAddCommGroup (m := κ) (n := ι) (α := ℝ)
  let := Matrix.linftyOpNormedAddCommGroup (m := ι) (n := κ) (α := ℂ)
  -- A left inverse `B` of `A`, which stays a left inverse after complexification.
  obtain ⟨g, hg⟩ := A.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  set B := LinearMap.toMatrix' g
  have hBA : B * A = 1 := by
    have := LinearMap.toMatrix'_comp g A.mulVecLin
    rwa [hg, LinearMap.toMatrix'_id, Matrix.toMatrix'_mulVecLin, eq_comm] at this
  have hz (z : ι → ℂ) : B.map (↑) *ᵥ (A.map (↑) *ᵥ z) = z := by
    simpa only [← funext Complex.ofRealHom_eq_coe] using
      Matrix.map_mulVec_map_mulVec_of_mul_eq_one Complex.ofRealHom hBA z
  -- `B` bounds `‖z‖` by a multiple of `‖A *ᵥ z‖`, and `A` sends vertical strips into vertical
  -- strips (`TauCeti.norm_re_map_ofReal_mulVec_le`).
  intro M r
  obtain ⟨C, hC⟩ := hν (‖A‖ * M) r
  refine ⟨(1 + ‖B.map ((↑) : ℝ → ℂ)‖) ^ r * max C 0, fun z hz' ↦ ?_⟩
  have hw : 1 + ‖z‖ ≤ (1 + ‖B.map ((↑) : ℝ → ℂ)‖) * (1 + ‖A.map (↑) *ᵥ z‖) := by
    have h := Matrix.linfty_opNorm_mulVec (B.map ((↑) : ℝ → ℂ)) (A.map (↑) *ᵥ z)
    rw [hz] at h
    nlinarith [norm_nonneg (B.map ((↑) : ℝ → ℂ)), norm_nonneg (A.map (↑) *ᵥ z)]
  calc
    (1 + ‖z‖) ^ r * ‖ν (A.map (↑) *ᵥ z)‖ ≤
        ((1 + ‖B.map ((↑) : ℝ → ℂ)‖) * (1 + ‖A.map (↑) *ᵥ z‖)) ^ r * ‖ν (A.map (↑) *ᵥ z)‖ := by
      gcongr
    _ = (1 + ‖B.map ((↑) : ℝ → ℂ)‖) ^ r *
        ((1 + ‖A.map (↑) *ᵥ z‖) ^ r * ‖ν (A.map (↑) *ᵥ z)‖) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by
      gcongr
      exact (hC _ (norm_re_map_ofReal_mulVec_le A hz')).trans (le_max_left C 0)

/-- **Invariance under an invertible real change of coordinates.** For an invertible real
matrix `A`, a function `ν` decays rapidly on vertical strips if and only if `ν` composed with the
complexification `z ↦ A *ᵥ z` does. -/
theorem hasRapidVerticalDecay_comp_mulVec_iff [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    HasRapidVerticalDecay (fun z ↦ ν (A.map (↑) *ᵥ z)) ↔ HasRapidVerticalDecay ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_mulVec (Matrix.mulVec_injective_iff_isUnit.2 hA)⟩
  have hAinv : IsUnit A⁻¹ := (Matrix.isUnit_nonsing_inv_iff).2 hA
  convert h.comp_mulVec (Matrix.mulVec_injective_iff_isUnit.2 hAinv) using 2 with z
  rw [← funext Complex.ofRealHom_eq_coe, Matrix.map_mulVec_map_mulVec_of_mul_eq_one _
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hA))]

/-- The Gaussian `exp (∑ i, z i ^ 2)` decays rapidly on vertical strips: there its norm is
`exp (∑ i, (Re z i) ^ 2 - (Im z i) ^ 2)`. -/
theorem hasRapidVerticalDecay_cexp_sum_sq :
    HasRapidVerticalDecay fun z : ι → ℂ ↦ cexp (∑ i, z i ^ 2) := by
  simpa using hasRapidVerticalDecay_mul_cexp_sum_pow (ι := ι) (Φ := fun _ ↦ 1) (C := 0) (D := 0)
    odd_one (by norm_num) fun _ ↦ by simp

end TauCeti

/-! ### Examples -/

/-- The Gaussian `exp (-z ^ 2)` grows like `exp (t ^ 2)` along the imaginary axis `z = t i`, so it
does not decay rapidly on vertical strips. -/
example : ¬ TauCeti.HasRapidVerticalDecay fun z : Fin 1 → ℂ ↦ Complex.exp (-∑ i, z i ^ 2) := by
  intro h
  obtain ⟨C, hC⟩ := h 0 0
  have := hC (fun _ ↦ C * Complex.I) (by simp)
  simp only [pow_zero, one_mul, Complex.norm_exp] at this
  have hre : (-∑ i : Fin 1, ((C : ℂ) * Complex.I) ^ 2).re = C ^ 2 := by
    simp [mul_pow, ← ofReal_pow]
  rw [hre] at this
  nlinarith [Real.add_one_le_exp (C ^ 2)]
