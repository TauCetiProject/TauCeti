/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.ArithmeticFunction.TruncatedMoebius
public import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.Twist

/-!
# The smoothed Dirichlet series of a Möbius-mollified L-function

Multiply the Dirichlet L-function by the finite Dirichlet polynomial with coefficients
`μ(n) χ(n)` at `1 ≤ n ≤ X`. The resulting series has coefficients `χ(n)` times the truncated
Möbius divisor sum. Up to the cutoff only the unit coefficient survives, so exponential
smoothing isolates it from the tail. The Mellin representation of this tail is the starting
integral for Montgomery's zero detector.

## References

* E. Bombieri, *Le grand crible dans la théorie analytique des nombres*, Astérisque 18 (1987),
  §10, proof of Théorème 20, pp. 77–78.
-/

public section

open ArithmeticFunction Complex Finset
open scoped ArithmeticFunction.Moebius LSeries.notation

namespace DirichletCharacter

/-- The finite Dirichlet polynomial with coefficients `χ(n) μ(n)` up to and including `X`. -/
noncomputable def moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (μ n : ℂ) / (n : ℂ) ^ s

/-- The finite-sum formula for the Möbius mollifier. -/
theorem moebiusMollifier_def {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) (s : ℂ) :
    χ.moebiusMollifier X s = ∑ n ∈ Ioc 0 X, χ (n : ZMod N) * (μ n : ℂ) / (n : ℂ) ^ s := (rfl)

/-- The mollifier of length zero is the empty sum. -/
@[simp]
theorem moebiusMollifier_zero {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ.moebiusMollifier 0 s = 0 := by
  simp [moebiusMollifier_def]

/-- The mollifier of length one consists only of the unit term. -/
@[simp]
theorem moebiusMollifier_one {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) :
    χ.moebiusMollifier 1 s = 1 := by
  rw [moebiusMollifier_def, Nat.Ioc_succ_singleton]
  simp

/-- The Möbius mollifier is entire. -/
@[fun_prop]
theorem differentiable_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) :
    Differentiable ℂ (χ.moebiusMollifier X) := by
  rw [funext (χ.moebiusMollifier_def X)]
  refine Differentiable.fun_sum fun n hn ↦ ?_
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast (Finset.mem_Ioc.mp hn).1.ne'
  let : NeZero (n : ℂ) := ⟨hn₀⟩
  exact (differentiable_const _).div (differentiable_const_cpow_of_neZero _) fun _ ↦
    cpow_ne_zero_iff.mpr (Or.inl hn₀)

private theorem LSeriesHasSum_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N)
    (X : ℕ) (s : ℂ) :
    LSeriesHasSum (fun n ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) s
      (χ.moebiusMollifier X s) := by
  unfold LSeriesHasSum
  rw [moebiusMollifier_def]
  let a (n : ℕ) : ℂ := if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0
  have h : HasSum (LSeries.term a s) (∑ n ∈ Ioc 0 X, LSeries.term a s n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn₀
      · simp
      · have hnx : ¬ n ≤ X := fun h ↦ hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn₀, h⟩)
        simp [a, hnx, hn₀]
  convert h using 1
  refine sum_congr rfl fun n hn ↦ ?_
  rw [LSeries.term_of_ne_zero (Nat.ne_of_gt (mem_Ioc.mp hn).1)]
  simp [a, (mem_Ioc.mp hn).2]

private theorem convolution_moebiusMollifier {N : ℕ} (χ : DirichletCharacter ℂ N) (X : ℕ) :
    (fun n : ℕ ↦ χ (n : ZMod N)) ⍟
        (fun n ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) =
      fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ) := by
  let m (n : ℕ) : ℂ := if n ≤ X then (μ n : ℂ) else 0
  let c (n : ℕ) : ℂ := χ (n : ZMod N)
  have hm : (fun n : ℕ ↦ if n ≤ X then χ (n : ZMod N) * (μ n : ℂ) else 0) = c * m := by
    ext n
    by_cases hn : n ≤ X <;> simp [m, c, hn]
  have hc : (fun n : ℕ ↦ χ (n : ZMod N)) = c * 1 := (mul_one c).symm
  calc
    _ = c * 1 ⍟ (c * m) := congrArg₂ LSeries.convolution hc hm
    _ = c * (1 ⍟ m) := mul_convolution_distrib χ 1 m
    _ = _ := by
      ext n
      simp only [Pi.mul_apply, LSeries.convolution_def, Pi.one_apply, one_mul,
        truncatedMoebiusDivisorSum_apply, Int.cast_sum, sum_filter]
      rw [Nat.sum_divisorsAntidiagonal' (fun _ d ↦ m d)]
      simp only [c, m, Int.cast_ite, Int.cast_zero]

/-- In the half-plane of absolute convergence, the product of `L(s, χ)` and the finite Möbius
mollifier has coefficients `χ(n) ∑_{d ∣ n, d ≤ X} μ(d)`. -/
theorem LSeriesHasSum_mul_moebiusMollifier {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ)) s
      (χ.LFunction s * χ.moebiusMollifier X s) := by
  rw [← convolution_moebiusMollifier, χ.LFunction_eq_LSeries hs]
  exact (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum.convolution
    (LSeriesHasSum_moebiusMollifier χ X s)

/-- Mellin inversion for the Möbius-mollified Dirichlet L-function, evaluated at the
shift `z`. The vertical integration line is to the right of both the gamma pole and
`Re (z + s) = 1`. -/
theorem hasSum_mul_moebiusMollifier_exp {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (X : ℕ) (z : ℂ) {σ x : ℝ} (hσ : 0 < σ) (hline : 1 < σ + z.re) (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ) *
      (n : ℂ) ^ (-z) * (Real.exp (-(n : ℝ) * x) : ℂ))
      (mellinInv σ (fun s ↦ Gamma s * (χ.LFunction (s + z) * χ.moebiusMollifier X (s + z))) x) := by
  let f (n : ℕ) : ℂ := χ (n : ZMod N) * (truncatedMoebiusDivisorSum X n : ℂ)
  have hsum : LSeriesSummable f (↑σ + z) :=
    (χ.LSeriesHasSum_mul_moebiusMollifier X (by simpa using hline)).summable
  have htwist := (TauCeti.LSeries.LSeriesSummable_mul_natCast_cpow_neg_iff f z σ).mpr hsum
  have h := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries
    (f := fun n ↦ f n * (n : ℂ) ^ (-z)) (by simp [f]) hσ htwist hx
  convert h using 1
  simp only [mellinInv]
  apply congrArg (fun u : ℂ ↦ (1 / (2 * Real.pi)) • u)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
  have hst : 1 < ((σ : ℂ) + t * I + z).re := by simpa using hline
  rw [(χ.LSeriesHasSum_mul_moebiusMollifier X hst).LSeries_eq]

/-- For `X ≥ 1`, the exponentially smoothed tail of the mollified L-series is the
Mellin inverse with its unit term `exp (-x)` removed. This starts to the right of both
poles; detecting zeros uses a subsequent shift of this line. -/
theorem hasSum_mul_moebiusMollifier_exp_tail {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℕ} (hX : 1 ≤ X) (z : ℂ) {σ x : ℝ} (hσ : 0 < σ) (hline : 1 < σ + z.re)
    (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ if X < n then χ (n : ZMod N) *
      (truncatedMoebiusDivisorSum X n : ℂ) * (n : ℂ) ^ (-z) * (Real.exp (-(n : ℝ) * x) : ℂ)
      else 0)
      (mellinInv σ (fun s ↦ Gamma s * (χ.LFunction (s + z) * χ.moebiusMollifier X (s + z))) x -
        Real.exp (-x)) := by
  refine ((χ.hasSum_mul_moebiusMollifier_exp X z hσ hline hx).sub
    (hasSum_ite_eq 1 (Real.exp (-x) : ℂ))).congr_fun fun n ↦ ?_
  rcases lt_or_ge X n with hn | hn
  · have hne : n ≠ 1 := fun h ↦ (hn.not_ge (h ▸ hX))
    simp [hn, hne]
  · rw [ite_eq_right hn.not_gt, truncatedMoebiusDivisorSum_apply_of_le hn]
    rcases eq_or_ne n 1 with rfl | hne
    · simp
    · simp [hne, ArithmeticFunction.one_apply_ne]

end DirichletCharacter
