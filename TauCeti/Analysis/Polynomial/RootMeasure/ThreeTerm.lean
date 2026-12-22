/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.Analysis.Polynomial.RootMeasure
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.Analysis.Matrix.SpectralMeasure.CharpolyRootMeasure
import TauCeti.Analysis.Matrix.SpectralMeasure.Scaling
import TauCeti.Analysis.Matrix.SpectralMeasure.WeakConvergence
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Zeros
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# The zeros of recurrence polynomials with convergent coefficients

Let `p_n = Polynomial.monicThreeTerm α β n` be the monic polynomials of the three-term recurrence
`p_{n+2} = (X - α_{n+1}) p_{n+1} - β_{n+1} p_n` with `β_k ≥ 0`. If `α_k → a` and `β_k → b²` with
`b ≥ 0`, then the zeros of `p_n` are distributed in the limit by the arcsine law of
`[a - 2b, a + 2b]`, the image of the arcsine law `π⁻¹ • Polynomial.Chebyshev.measureT` of
`[-1, 1]` under `x ↦ a + 2 b x` (the Dirac mass at `a` when `b = 0`).

## Main results

* `Polynomial.tendsto_integral_rootMeasure_monicThreeTerm`: for every continuous `f`, the average
  of `f` over the zeros of `p_n` tends to `π⁻¹ ∫ f (a + 2 b x) dmeasureT`.

## Proof

The polynomial `p_n` is the characteristic polynomial of the symmetric Jacobi matrix `J_n` with
diagonal `α_k` and off-diagonal entries `√β_k`
(`TauCeti.charpoly_jacobiMatrix_sqrt`), so the root-counting measure of `p_n` is the empirical
spectral measure of `J_n`. The same construction with `α = 0`, `β₁ = 1/2` and `β_k = 1/4` for
`k ≥ 2` gives a matrix `C_n` whose characteristic polynomial is `2^{1-n} T_n`
(`Polynomial.C_two_pow_mul_monicThreeTerm_eq_chebyshev_T`), whose spectral measures therefore
converge to the arcsine law of `[-1, 1]` by `Polynomial.Chebyshev.tendsto_integral_rootMeasure_T`.
The spectral measure of `K_n = 2 b C_n + a` is its image under `x ↦ 2 b x + a`. The entries of
`J_n - K_n` tend to zero along the diagonals, so by Cesàro's lemma its squared Frobenius norm is
`o(n)`, and `J_n` has the same spectral limit as `K_n`
(`Matrix.tendsto_spectralMeasure_iff_of_frobenius_norm_sub_div_sqrt_card_tendsto_zero`). Finally
Gershgorin's theorem keeps every zero of every `p_n` in one compact interval, on which a
continuous `f` agrees with a bounded continuous function.

This route avoids comparing the normalized traces `tr (J_nᵏ) / n` with the moments of the limit
law: the limit is identified through the exact Chebyshev–Gauss quadrature at the zeros of `T_n`.

## References

* P. G. Nevai, *Orthogonal Polynomials*, Mem. Amer. Math. Soc. 213 (1979), §5, Theorem 3.
* W. Van Assche, *Asymptotics for Orthogonal Polynomials*, Lecture Notes in Math. 1265,
  Springer (1987), Theorem 2.1.
-/

public section

open Finset MeasureTheory Filter Topology Real TauCeti
open scoped BoundedContinuousFunction

namespace Polynomial

/-- The difference of a Jacobi matrix and an affine image `x • J' + y • 1` of another one is a
Jacobi matrix. -/
private lemma jacobiMatrix_sub_smul_add_smul_one (a b c a' b' c' : ℕ → ℝ) (x y : ℝ) (n : ℕ) :
    jacobiMatrix a b c n - (x • jacobiMatrix a' b' c' n + y • 1) =
      jacobiMatrix (fun k ↦ a k - x * a' k) (fun k ↦ b k - x * b' k - y)
        (fun k ↦ c k - x * c' k) n := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    jacobiMatrix_apply, smul_eq_mul]
  rcases eq_or_ne i j with rfl | h
  · simp only [ite_true]
    ring
  · have h' : (j : ℕ) ≠ i := fun h'' ↦ h (Fin.ext h''.symm)
    simp only [h, h', ite_false]
    split_ifs <;> ring

/-- The recurrence coefficients `β₁ = 1/2` and `β_k = 1/4` for `k ≠ 1` of the monic Chebyshev
polynomials of the first kind, in the form of
`Polynomial.C_two_pow_mul_monicThreeTerm_eq_chebyshev_T`. -/
private noncomputable def chebyshevBeta (k : ℕ) : ℝ := if k = 1 then 2 * (1 / 4) else 1 / 4

/-- The symmetric Jacobi matrix of the monic Chebyshev polynomials of the first kind. -/
private noncomputable def chebyshevJacobiMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  jacobiMatrix (fun k ↦ √(chebyshevBeta (k + 1))) 0 (fun k ↦ √(chebyshevBeta k)) n

private lemma isHermitian_chebyshevJacobiMatrix (n : ℕ) : (chebyshevJacobiMatrix n).IsHermitian :=
  isHermitian_jacobiMatrix_sqrt 0 chebyshevBeta n

/-- The spectral measures of `K_n = 2 b C_n + a`, with `C_n` the Jacobi matrix of the monic
Chebyshev polynomials, converge to the image of the arcsine law under `x ↦ 2 b x + a`: the
characteristic polynomial of `C_n` is `2^{1-n} T_n`, whose zeros are distributed by the arcsine
law by Chebyshev–Gauss quadrature. -/
private lemma tendsto_spectralMeasure_smul_chebyshevJacobiMatrix_add (a b : ℝ) :
    Tendsto (fun n ↦ ((2 * b) • chebyshevJacobiMatrix (n + 1) + a • 1).spectralMeasure
      (((isHermitian_chebyshevJacobiMatrix _).smul (IsSelfAdjoint.all _)).add
        (Matrix.isHermitian_one.smul (IsSelfAdjoint.all a)))) atTop
      (𝓝 (((ENNReal.ofReal π)⁻¹ • Chebyshev.measureT).toProbabilityMeasure.map
        fun x ↦ 2 * b * x + a)) := by
  have hpC (n : ℕ) : (Chebyshev.T ℝ (n + 1)).rootMeasure =
      ((chebyshevJacobiMatrix (n + 1)).spectralMeasure (isHermitian_chebyshevJacobiMatrix _) :
        Measure ℝ) := by
    have hβ (k : ℕ) : 0 ≤ chebyshevBeta k := by
      simp only [chebyshevBeta]
      split_ifs <;> norm_num
    rw [← (isHermitian_chebyshevJacobiMatrix _).rootMeasure_charpoly, chebyshevJacobiMatrix,
      charpoly_jacobiMatrix_sqrt 0 _ fun k _ _ ↦ hβ k]
    unfold chebyshevBeta
    rw [← C_two_pow_mul_monicThreeTerm_eq_chebyshev_T (b := (1 / 4 : ℝ)) (by norm_num) n,
      rootMeasure_C_mul _ (by positivity)]
  have hC : Tendsto (fun n ↦ (chebyshevJacobiMatrix (n + 1)).spectralMeasure
      (isHermitian_chebyshevJacobiMatrix _)) atTop
      (𝓝 ((ENNReal.ofReal π)⁻¹ • Chebyshev.measureT).toProbabilityMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    have := (tendsto_add_atTop_iff_nat 1).2
      (Chebyshev.tendsto_integral_rootMeasure_T (f := g) g.continuous.continuousOn)
    simp only [Nat.cast_add, Nat.cast_one, hpC] at this
    simpa only [Measure.coe_toProbabilityMeasure, Chebyshev.integral_inv_smul_measureT] using this
  exact (((ProbabilityMeasure.continuous_map (f := fun x : ℝ ↦ 2 * b * x + a)
    (by fun_prop)).tendsto _).comp hC).congr fun n ↦ Matrix.map_spectralMeasure_mul_add _ _ _ _

open scoped Matrix.Norms.Frobenius in
/-- If `α_k → a` and `√β_k → b`, the symmetric Jacobi matrix `J_n` of `monicThreeTerm α β n` is
close to `K_n = 2 b C_n + a` in normalized Frobenius norm: `‖J_n - K_n‖ / √n → 0`. The entries of
`J_n - K_n` tend to zero along the three diagonals, and Cesàro's lemma averages them. -/
private lemma tendsto_frobenius_norm_jacobiMatrix_sqrt_sub_div {α β : ℕ → ℝ} {a b : ℝ}
    (hα : Tendsto α atTop (𝓝 a)) (hs : Tendsto (fun k ↦ √(β k)) atTop (𝓝 b)) :
    Tendsto (fun n ↦ ‖jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k)) (n + 1) -
      ((2 * b) • chebyshevJacobiMatrix (n + 1) + a • 1)‖ / √(Fintype.card (Fin (n + 1)))) atTop
      (𝓝 0) := by
  -- The squared entries of `J_n - K_n` along row `k` sum to at most `d k`, and `d k → 0`.
  let d (k : ℕ) : ℝ := (α k - a) ^ 2 + (√(β (k + 1)) - 2 * b * √(chebyshevBeta (k + 1))) ^ 2 +
    (√(β k) - 2 * b * √(chebyshevBeta k)) ^ 2
  have hγb (k : ℕ) (hk : 2 ≤ k) : 2 * b * √(chebyshevBeta k) = b := by
    simp only [chebyshevBeta, show k ≠ 1 by omega, ite_false]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hd : Tendsto d atTop (𝓝 0) := by
    have : Tendsto (fun k ↦ (α k - a) ^ 2 + (√(β (k + 1)) - b) ^ 2 + (√(β k) - b) ^ 2) atTop
        (𝓝 0) := by
      simpa using (((hα.sub_const a).pow 2).add
        (((tendsto_add_atTop_iff_nat 1).2 hs).sub_const b |>.pow 2)).add
        ((hs.sub_const b).pow 2)
    refine this.congr' (eventually_atTop.2 ⟨2, fun k hk ↦ ?_⟩)
    simp only [d, hγb k hk, hγb (k + 1) (by omega)]
  have hces : Tendsto (fun n : ℕ ↦ √(((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ range (n + 1), d i)) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_sqrt.tendsto 0).comp ((tendsto_add_atTop_iff_nat 1).2 hd.cesaro)
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hces
  have hfrob (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ‖M‖ = √(∑ i, ∑ j, M i j ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg M), Matrix.frobenius_norm_sq_eq_sum_norm_sq]
    simp_rw [Real.norm_eq_abs, sq_abs]
  rw [Fintype.card_fin, hfrob, chebyshevJacobiMatrix, jacobiMatrix_sub_smul_add_smul_one,
    ← Real.sqrt_div' _ (by positivity), div_eq_inv_mul, ← Fin.sum_univ_eq_sum_range d]
  gcongr with i
  simpa [d] using sum_comp_jacobiMatrix_apply_le (· ^ 2) (by norm_num) sq_nonneg i

/-- The spectral measures of the symmetric Jacobi matrices `J_n` with diagonal `α_k` and
off-diagonal entries `√β_k` converge to the image of the arcsine law under `x ↦ 2 b x + a`,
tested against bounded continuous functions, when `α_k → a` and `√β_k → b`: they have the same
limit as those of `K_n = 2 b C_n + a`. -/
private lemma tendsto_integral_spectralMeasure_jacobiMatrix_sqrt {α β : ℕ → ℝ} {a b : ℝ}
    (hα : Tendsto α atTop (𝓝 a)) (hs : Tendsto (fun k ↦ √(β k)) atTop (𝓝 b)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ x, g x ∂((jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k))
      (n + 1)).spectralMeasure (isHermitian_jacobiMatrix_sqrt α β (n + 1)) : Measure ℝ)) atTop
      (𝓝 (π⁻¹ * ∫ x, g (2 * b * x + a) ∂Chebyshev.measureT)) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    ((Matrix.tendsto_spectralMeasure_iff_of_frobenius_norm_sub_div_sqrt_card_tendsto_zero _ _
      (fun n ↦ isHermitian_jacobiMatrix_sqrt α β (n + 1)) _
      (tendsto_frobenius_norm_jacobiMatrix_sqrt_sub_div hα hs)).2
      (tendsto_spectralMeasure_smul_chebyshevJacobiMatrix_add a b)) g
  simp only [ProbabilityMeasure.toMeasure_map] at h
  rwa [integral_map (by fun_prop) (by fun_prop), Measure.coe_toProbabilityMeasure,
    Chebyshev.integral_inv_smul_measureT] at h

/-- **The arcsine law for recurrences with convergent coefficients** (Nevai, §5, Theorem 3).
If `β_k ≥ 0` for `k ≥ 1`, `α_k → a` and `β_k → b²`, then for every continuous `f` the average of
`f` over the zeros of `p_n = monicThreeTerm α β n` tends to the integral of `f (a + 2 b x)`
against the arcsine law `π⁻¹ • measureT` of `[-1, 1]`, that is, to the integral of `f` against
the arcsine law of the interval with endpoints `a ± 2 b` (the Dirac mass at `a` when `b = 0`).
The sign of `b` does not matter, since the arcsine law is symmetric. -/
theorem tendsto_integral_rootMeasure_monicThreeTerm {α β : ℕ → ℝ} {a b : ℝ}
    (hβ : ∀ k, 0 ≤ β (k + 1)) (hα : Tendsto α atTop (𝓝 a)) (hβb : Tendsto β atTop (𝓝 (b ^ 2)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(monicThreeTerm α β n).rootMeasure) atTop
      (𝓝 (π⁻¹ * ∫ x, f (a + 2 * b * x) ∂Chebyshev.measureT)) := by
  wlog hb : 0 ≤ b generalizing b with H
  · convert H (b := -b) (by simpa using hβb) (by linarith) using 3
    rw [← Chebyshev.integral_comp_neg_measureT]
    ring_nf
  have hβ₀ (k : ℕ) (hk : 0 < k) : 0 ≤ β k := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
    simpa using hβ k
  have hs : Tendsto (fun k ↦ √(β k)) atTop (𝓝 b) := by
    simpa [Real.sqrt_sq hb] using hβb.sqrt
  -- All zeros of all `p_n` lie in `[-R, R]`, and so does the support of the limit law.
  obtain ⟨A, hA⟩ := hα.abs.bddAbove_range
  obtain ⟨B, hB⟩ := hs.bddAbove_range
  have hA' (k : ℕ) : |α k| ≤ A := hA ⟨k, rfl⟩
  have hB' (k : ℕ) : √(β k) ≤ B := hB ⟨k, rfl⟩
  have haA : |a| ≤ A := le_of_tendsto' hα.abs hA'
  have hbB : b ≤ B := le_of_tendsto' hs hB'
  set R := A + 2 * B
  have hR₀ : 0 ≤ R := by linarith [abs_nonneg a]
  -- Replace `f` by a bounded continuous function `g` that agrees with it on `[-R, R]`.
  let g : ℝ →ᵇ ℝ :=
    (BoundedContinuousFunction.mkOfCompact ⟨Set.domRestrict (Set.Icc (-R) R) f,
      hf.continuousOn.domRestrict⟩).compContinuous
        ⟨Set.projIcc (-R) R (by linarith), continuous_projIcc⟩
  have hgf (x : ℝ) (hx : x ∈ Set.Icc (-R) R) : g x = f x := by
    simp [g, Set.projIcc_of_mem _ hx]
  have hleft (n : ℕ) : ∫ x, g x ∂((jacobiMatrix (fun k ↦ √(β (k + 1))) α (fun k ↦ √(β k))
      (n + 1)).spectralMeasure (isHermitian_jacobiMatrix_sqrt α β (n + 1)) : Measure ℝ) =
      ∫ x, f x ∂(monicThreeTerm α β (n + 1)).rootMeasure := by
    rw [← (isHermitian_jacobiMatrix_sqrt α β (n + 1)).rootMeasure_charpoly,
      charpoly_jacobiMatrix_sqrt α β fun k hk _ ↦ hβ₀ k hk, integral_rootMeasure,
      integral_rootMeasure, Multiset.map_congr rfl fun x hx ↦ hgf x (abs_le.1
        (abs_le_of_mem_roots_monicThreeTerm (fun k hk _ ↦ hβ₀ k hk) hA' hB' hx))]
  have hright : ∫ x, g (2 * b * x + a) ∂Chebyshev.measureT =
      ∫ x, f (a + 2 * b * x) ∂Chebyshev.measureT := by
    refine integral_congr_ae (TauCeti.ae_mem_Icc_measureT.mono fun x hx ↦ ?_)
    dsimp only
    rw [add_comm a]
    refine hgf _ ⟨?_, ?_⟩ <;>
      nlinarith [hx.1, hx.2, abs_le.1 haA, mul_le_mul_of_nonneg_left hx.2 hb,
        mul_le_mul_of_nonneg_left hx.1 hb]
  rw [← tendsto_add_atTop_iff_nat 1, ← hright]
  simpa only [hleft] using tendsto_integral_spectralMeasure_jacobiMatrix_sqrt hα hs g

end Polynomial
