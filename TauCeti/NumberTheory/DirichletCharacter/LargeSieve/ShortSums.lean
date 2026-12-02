/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LargeSieve.WindowEnergy
public import TauCeti.NumberTheory.DirichletCharacter.LargeSieve.Basic

/-!
# Short-sum energy for primitive Dirichlet characters

The single-modulus Gauss-sum comparison passes to integrals in the logarithmic window centre.
The resulting bound uses the short interval length, rather than the length of the original
coefficient sequence. This is the character estimate to combine with Gallagher's Fourier
smoothing in the hybrid large sieve. Separation is stated for the family of reduced fractions
itself, so the estimate applies to any selected set of moduli.
-/

public section

open MeasureTheory

namespace Finset

open scoped Classical in
/-- The integrated short-sum energy for primitive Dirichlet characters, with each modulus
weighted by `q / φ(q)`. If the reduced fractions of the selected moduli are `δ`-separated on
the circle, the sieve constant uses the logarithmic window length
`⌈N (1 - exp (-4πr))⌉` and the separation term `2/δ`. -/
theorem integral_sum_norm_sq_primitive_multiplicative_short_sums_le
    {ι : Type*} (P : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (S : Finset ℕ) {N : ℕ} (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (a : ℕ → ℂ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ) :
    let x (u : Σ i, (ZMod (q i))ˣ) : ℝ := ((u.2 : ZMod (q u.1)).val : ℝ) / q u.1
    let U := P.sigma fun i ↦ (univ : Finset (ZMod (q i))ˣ)
    (∀ i ∈ U, ∀ j ∈ U, i ≠ j → δ ≤ ‖((x i - x j : ℝ) : UnitAddCircle)‖) →
    (∫ y : ℝ, ∑ i ∈ P, (q i : ℝ) / (q i).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q i))).filter (·.IsPrimitive),
        ‖∑ n ∈ S.filter (fun n : ℕ ↦ Real.log n / (2 * Real.pi) ∈ Set.Ico (y - r) (y + r)),
          a n * χ (n : ZMod (q i))‖ ^ 2) ≤
      (2 * r * ((⌈N * (1 - Real.exp (- (4 * Real.pi * r)))⌉₊ : ℝ) + 2 / δ)) *
        ∑ n ∈ S, ‖a n‖ ^ 2 := by
  intro x U hsep
  let f (n : ℕ) := Real.log n / (2 * Real.pi)
  let A (y : ℝ) := S.filter fun n ↦ f n ∈ Set.Ico (y - r) (y + r)
  have hL : Integrable fun y : ℝ ↦ ∑ i ∈ P, (q i : ℝ) / (q i).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q i))).filter (·.IsPrimitive),
        ‖∑ n ∈ A y, a n * χ (n : ZMod (q i))‖ ^ 2 :=
    integrable_finsetSum P fun i _ ↦ Integrable.const_mul
      (integrable_finsetSum _ fun χ _ ↦
        (S.memLp_sum_filter_mem_Ico (fun n ↦ a n * χ (n : ZMod (q i))) f r 2).integrable_norm_pow
          (by decide : 2 ≠ 0)) _
  have hR : Integrable fun y : ℝ ↦ ∑ u ∈ U, ‖∑ n ∈ A y,
      a n * (Real.fourierChar ((n : ℝ) * x u) : ℂ)‖ ^ 2 :=
    integrable_finsetSum U fun u _ ↦ by
      let b (n : ℕ) := a n * (Real.fourierChar ((n : ℝ) * x u) : ℂ)
      exact (S.memLp_sum_filter_mem_Ico b f r 2).integrable_norm_pow (by decide : 2 ≠ 0)
  have hs := U.integral_sum_norm_sq_multiplicative_short_sums_le S hS a x hr hδ hsep
  refine le_trans (integral_mono hL hR fun y ↦ ?_) hs
  simp only [U, sum_sigma]
  refine sum_le_sum fun i _ ↦ ?_
  simpa only [Int.cast_natCast] using
    (DirichletCharacter.div_totient_mul_sum_isPrimitive_norm_sum_sq_le (q := q i)
      (A y) a (fun n ↦ (n : ℤ)))

end Finset
