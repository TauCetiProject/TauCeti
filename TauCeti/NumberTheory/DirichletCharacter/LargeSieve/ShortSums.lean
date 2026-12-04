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

/-- The integrated short-sum energy for primitive Dirichlet characters, with each modulus
weighted by `q / φ(q)`. If the reduced fractions of the selected moduli are `δ`-separated on
the circle, the sieve constant uses the logarithmic window length
`⌈N (1 - exp (-4πr))⌉` and the separation term `2/δ`. -/
theorem integral_sum_div_totient_mul_sum_isPrimitive_norm_sum_logWindow_sq_le
    {ι : Type*} (P : Finset ι) (q : ι → ℕ) [∀ i, NeZero (q i)]
    [∀ i, DecidablePred fun χ : DirichletCharacter ℂ (q i) ↦ χ.IsPrimitive]
    (S : Finset ℕ) {N : ℕ} (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) (a : ℕ → ℂ)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsep : ∀ u ∈ P.sigma (fun i ↦ (univ : Finset (ZMod (q i))ˣ)),
      ∀ v ∈ P.sigma (fun i ↦ (univ : Finset (ZMod (q i))ˣ)), u ≠ v →
        δ ≤ ‖((((u.2 : ZMod (q u.1)).val : ℝ) / q u.1 -
          ((v.2 : ZMod (q v.1)).val : ℝ) / q v.1 : ℝ) : UnitAddCircle)‖) :
    (∫ y : ℝ, ∑ i ∈ P, (q i : ℝ) / (q i).totient *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ (q i))).filter (·.IsPrimitive),
        ‖∑ n ∈ S.filter (fun n : ℕ ↦ Real.log n / (2 * Real.pi) ∈ Set.Ico (y - r) (y + r)),
          a n * χ (n : ZMod (q i))‖ ^ 2) ≤
      (2 * r * ((⌈N * (1 - Real.exp (- (4 * Real.pi * r)))⌉₊ : ℝ) + 2 / δ)) *
        ∑ n ∈ S, ‖a n‖ ^ 2 := by
  let x (u : Σ i, (ZMod (q i))ˣ) : ℝ := ((u.2 : ZMod (q u.1)).val : ℝ) / q u.1
  let U := P.sigma fun i ↦ (univ : Finset (ZMod (q i))ˣ)
  let T := P.sigma fun i ↦ (univ : Finset (DirichletCharacter ℂ (q i))).filter (·.IsPrimitive)
  have h (y : ℝ) := U.sum_norm_sum_logWindow_fourierChar_sq_le S hS a x y r hδ hsep
  simpa only [T, sum_sigma, ← mul_sum] using
    T.integral_sum_mul_norm_sum_filter_mem_Ico_sq_le S
      (fun u ↦ (q u.1 : ℝ) / (q u.1).totient)
      (fun u n ↦ a n * u.2 (n : ZMod (q u.1))) (fun n ↦ ‖a n‖ ^ 2)
      (fun n : ℕ ↦ Real.log n / (2 * Real.pi)) hr fun y ↦ by
        refine le_trans ?_ (h y)
        simp only [T, U, sum_sigma, ← mul_sum]
        refine sum_le_sum fun i _ ↦ ?_
        simpa only [x, Int.cast_natCast] using
          DirichletCharacter.div_totient_mul_sum_isPrimitive_norm_sum_sq_le (q := q i)
            (S.filter fun n : ℕ ↦ Real.log n / (2 * Real.pi) ∈ Set.Ico (y - r) (y + r))
            a (fun n ↦ (n : ℤ))

end Finset
