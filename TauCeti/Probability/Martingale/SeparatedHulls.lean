/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh
public import TauCeti.Probability.Process.BlockAverage.Dyadic
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Defs

/-!
# Binary martingales from separated convex hulls

Successively bisect a block of `2 ^ N` vectors and average the vectors in each block.
The resulting binary martingale stays in the convex hull of the vectors. If the initial
and tail convex hulls of the sequence have separation `δ`, each of the first `N` jumps
has norm at least `δ / 2`, at every point of the probability space.

`exists_martingale_norm_le_and_jump_ge_of_separated_hulls` constructs these witnesses at
every finite depth on any space carrying independent fair bits. Such bounded martingales
with uniformly large jumps are the geometric obstruction used in reflexivity arguments.
The construction uses real convex combinations, also for complex Banach spaces regarded
as real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, the block-average martingale in the proof of reflexivity.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform separation of initial and tail convex hulls separates the two child means. -/
theorem le_norm_dyadicBlockMean_sub {x : ℕ → E} {δ : ℝ}
    (hsep : ∀ k, ∀ u ∈ convexHull ℝ (x '' Iic k),
      ∀ v ∈ convexHull ℝ (x '' Ioi k), δ ≤ ‖u - v‖) (n k : ℕ) :
    δ ≤ ‖dyadicBlockMean x n (2 * k) - dyadicBlockMean x n (2 * k + 1)‖ := by
  let c := (2 * k + 1) * 2 ^ n
  have hc : 0 < c := by dsimp [c]; positivity
  refine hsep (c - 1) _ (convexHull_mono (image_mono ?_)
    (dyadicBlockMean_mem_convexHull x n (2 * k))) _
    (convexHull_mono (image_mono ?_) (dyadicBlockMean_mem_convexHull x n (2 * k + 1)))
  · intro i hi
    simp only [mem_Ico, mem_Iic] at hi ⊢
    omega
  · intro i hi
    simp only [mem_Ico, mem_Ioi] at hi ⊢
    omega

private def blockAddress {n : ℕ} (e : Fin n → Bool) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (e i).toNat).reverse

private theorem blockAddress_snoc {n : ℕ} (e : Fin n → Bool) (b : Bool) :
    blockAddress (Fin.snoc e b) = 2 * blockAddress e + b.toNat := by
  rw [blockAddress, List.ofFn_succ']
  simp [blockAddress, Nat.ofDigits, add_comm]

private def blockAmplitude (x : ℕ → E) (N n : ℕ) (e : Fin n → Bool) : E :=
  if n < N then (2 : ℝ)⁻¹ •
    (dyadicBlockMean x (N - (n + 1)) (2 * blockAddress e + 1) -
      dyadicBlockMean x (N - (n + 1)) (2 * blockAddress e)) else 0

private theorem blockProcess_eq {Ω : Type*} (r : ℕ → Ω → Bool) (x : ℕ → E)
    (N n : ℕ) (hn : n ≤ N) (ω : Ω) :
    paleyWalshProcess r (dyadicBlockMean x N 0) (blockAmplitude x N) n ω =
      dyadicBlockMean x (N - n) (blockAddress (bitPrefix r n ω)) := by
  induction n with
  | zero => simp [blockAddress]
  | succ n ih =>
    have hn' : n < N := by omega
    have hN : N - n = N - (n + 1) + 1 := by omega
    rw [show (↑(n + 1) : ℤ) = (n : ℤ) + 1 by omega,
      paleyWalshProcess_natCast_add_one, ih (by omega), hN, dyadicBlockMean_succ,
      bitPrefix_succ, blockAddress_snoc]
    simp only [blockAmplitude, hn', ↓reduceIte]
    cases r n ω <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true, add_zero, midpoint_eq_smul_add, invOf_eq_inv]
    <;> module

/-- A sequence in the ball of radius `C` with initial/tail hull separation `δ` gives, at
every depth `N`, a binary martingale bounded by `C` whose first `N` jumps all have norm
at least `δ / 2`. The bounds hold everywhere, and the same separation works at every depth. -/
theorem exists_martingale_norm_le_and_jump_ge_of_separated_hulls
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {r : ℕ → Ω → Bool}
    [CompleteSpace E] (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) {x : ℕ → E} {C δ : ℝ}
    (hx : ∀ i, ‖x i‖ ≤ C)
    (hsep : ∀ k, ∀ u ∈ convexHull ℝ (x '' Iic k),
      ∀ v ∈ convexHull ℝ (x '' Ioi k), δ ≤ ‖u - v‖) (N : ℕ) :
    ∃ f : ℤ → Ω → E, Martingale f (binaryFiltration hr) μ ∧
      (∀ n ≤ N, ∀ ω, ‖f n ω‖ ≤ C) ∧
      (∀ n < N, ∀ ω, δ / 2 ≤ ‖f (n + 1) ω - f n ω‖) := by
  refine ⟨paleyWalshProcess r (dyadicBlockMean x N 0) (blockAmplitude x N),
    martingale_paleyWalshProcess hr hind hfair _ _, ?_, ?_⟩
  · intro n hn ω
    rw [blockProcess_eq r x N n hn ω]
    exact norm_dyadicBlockMean_le hx _ _
  · intro n hn ω
    rw [paleyWalshProcess_natCast_add_one, add_sub_cancel_left]
    simp only [blockAmplitude, hn, ↓reduceIte]
    have h := le_norm_dyadicBlockMean_sub hsep (N - (n + 1))
      (blockAddress (bitPrefix r n ω))
    cases r n ω <;> simp only [Bool.false_eq_true, ↓reduceIte, norm_neg,
      norm_smul, norm_inv, Real.norm_ofNat]
      <;> rw [norm_sub_rev] <;> linarith

end TauCeti
