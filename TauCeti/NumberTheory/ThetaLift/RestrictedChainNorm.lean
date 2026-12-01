/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Normed.Operator.SumKernelChain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The archimedean size of a restricted theta chain

After evaluation at class representatives, each translation contributes a finite chain of
kernels. The class counts and the sum of the norms of the translation coefficients cost part
of the logarithmic error. Restricting the last lift saves a multiple of `log N` at the level
prime `N`. The bound below combines these costs with the saving from the long rows.

The budgets are those of `New.Data.weylNormSq_restrictedChain_le` in
[lsernau/grh-lean, `New/UpperBound/Size/ArchimedeanSize.lean` at `72fead1`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Finset Real

namespace TauCeti.ThetaLift

/-- The polynomial overhead, the shortfall in the level saving, and the linear logarithmic
row error fit in half of the cubic logarithmic error allowance. -/
private theorem restrictedChain_overhead_le {x b f g l : ℝ} {m : ℕ}
    (hb : x ^ 89 ≤ b) (hb' : 13 ≤ log b) (hf : 1 ≤ f)
    (hm : (m : ℝ) ≤ x) (hg : g ≤ x ^ 41) (hl : 0 ≤ l) (hl' : l ≤ 30 * m * log b) :
    2 * m * (x ^ 30 + x ^ 50) + 2 * x ^ 60 + x ^ 70 + f * m * g * l +
      32 * (f * (x * b)) * log b ≤ f * (x * b) * log b ^ 3 / 2 := by
  have hx : 0 ≤ x := (Nat.cast_nonneg m).trans hm
  have hb₀ : 0 ≤ b := (pow_nonneg hx _).trans hb
  have hbpos : 0 < b := hb₀.lt_of_ne (by rintro rfl; norm_num at hb')
  have hlog₀ : 0 ≤ log b := by linarith only [hb']
  have hb₁ : 1 ≤ b := (log_nonneg_iff hbpos).mp hlog₀
  have hpow (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 90) : x ^ i ≤ x * b := by
    rcases le_total x 1 with h | h
    · calc
        x ^ i ≤ x ^ 1 := pow_le_pow_of_le_one hx h hi
        _ = x := pow_one x
        _ ≤ x * b := le_mul_of_one_le_right hx hb₁
    · calc
        _ ≤ x ^ 90 := pow_le_pow_right₀ h hi'
        _ = x * x ^ 89 := by ring
        _ ≤ x * b := mul_le_mul_of_nonneg_left hb hx
  have hsteps : 2 * m * (x ^ 30 + x ^ 50) ≤ 4 * (x * b) := by
    calc
      _ ≤ 2 * x * (x ^ 30 + x ^ 50) := by gcongr
      _ = 2 * x ^ 31 + 2 * x ^ 51 := by ring
      _ ≤ _ := by linarith only [hpow 31 (by decide) (by decide), hpow 51 (by decide) (by decide)]
  have hlevel : f * m * g * l ≤ 30 * (f * (x * b)) * log b := by
    calc
      _ ≤ f * m * x ^ 41 * l := by gcongr
      _ ≤ f * x * x ^ 41 * (30 * x * log b) := by
        gcongr
        exact hl'.trans (by gcongr)
      _ = 30 * (f * x ^ 43) * log b := by ring
      _ ≤ _ := by
        gcongr
        exact hpow 43 (by decide) (by decide)
  have hbudget : x * b ≤ f * (x * b) := le_mul_of_one_le_left (by positivity) hf
  have hscale : 0 ≤ f * (x * b) := by positivity
  have hlogBudget : 7 + 62 * log b ≤ log b ^ 3 / 2 := by
    have hsq : (13 : ℝ) ^ 2 ≤ log b ^ 2 := by gcongr
    nlinarith only [hb', mul_le_mul_of_nonneg_right hsq hlog₀]
  nlinarith only [hsteps, hlevel, hbudget, hpow 60 (by decide) (by decide),
    hpow 70 (by decide) (by decide), mul_le_mul_of_nonneg_left hlogBudget hscale]

/-- Bound the squared norm after restriction of a weighted sum indexed by `t`, with `m`
steps in each finite kernel chain.
Here `rs j` is the row cost of step `j`, `A` the number of long places, `f` the number of all
places, `g` the half-gap, and `l = log N` the logarithmic level. The restriction saves `S * l`,
where `S ≥ A * (x * b) - f * m * g`. The row estimate after the full long-place saving has
leading cost `H`; the output has leading cost `B + H` plus one error unit.

To use the estimate at a complex field automorphism, use the transformed kernels, coefficient
vectors, translation coefficients, and restriction map. Verify `hR` for that map at the
chosen automorphism; no invariance of complex norms is required. -/
theorem norm_sq_restricted_chain_le {𝕜 T F : Type*} [SeminormedRing 𝕜] [Norm F]
    {I V : ℕ → Type*} [∀ j, Fintype (I j)]
    [∀ j, SeminormedAddCommGroup (V j)] [∀ j, Module 𝕜 (V j)]
    {m : ℕ} [IsBoundedSMul 𝕜 (V m)] (K : T → ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1))
    (R : V m → F) (t : Finset T) (c : T → 𝕜) {v : I 0 → V 0}
    {x b f g l A S B H : ℝ} {rs : ℕ → ℝ}
    (hb : x ^ 89 ≤ b) (hb' : 13 ≤ log b) (hf : 1 ≤ f)
    (hm : (m : ℝ) ≤ x) (hg : g ≤ x ^ 41) (hl : 0 ≤ l) (hl' : l ≤ 30 * m * log b)
    (hS : A * (x * b) - f * m * g ≤ S)
    (hrow : (∑ j ∈ range m, rs j) - A * (x * b) * l ≤
      H + f * (x * b) * log b ^ 3 / 2 + 32 * (f * (x * b)) * log b)
    (hv : ∀ a, ‖v a‖ ^ 2 ≤ exp B) (hI : ∀ j < m, (Fintype.card (I j) : ℝ) ≤ exp (x ^ 30))
    (hK : ∀ y ∈ t, ∀ j < m, ∀ a b u, ‖K y j a b u‖ ≤ exp (x ^ 50 + rs j / 2) * ‖u‖)
    (hc : ∑ y ∈ t, ‖c y‖ ≤ exp (x ^ 60))
    (hR : ∀ u, ‖R u‖ ^ 2 ≤ exp (x ^ 70 - S * l) * ‖u‖ ^ 2) (z : I m) :
    ‖R (∑ y ∈ t, c y • sumKernelChain (K y) v m z)‖ ^ 2 ≤
      exp (B + H + f * (x * b) * log b ^ 3) := by
  let L := B / 2 + (m : ℝ) * (x ^ 30 + x ^ 50) + (∑ j ∈ range m, rs j) / 2
  have hv' (a : I 0) : ‖v a‖ ≤ exp (B / 2) := by
    rw [exp_half]
    exact Real.le_sqrt_of_sq_le (hv a)
  have hsum (y : T) (hy : y ∈ t) : ‖sumKernelChain (K y) v m z‖ ≤ exp L := by
    have h := norm_sumKernelChain_le_exp (K y) hv' hI (hK y hy) z
    have hL : B / 2 + (∑ j ∈ range m, (x ^ 30 + (x ^ 50 + rs j / 2))) = L := by
      calc
        _ = B / 2 + ((∑ _j ∈ range m, (x ^ 30 + x ^ 50)) + (∑ j ∈ range m, rs j) / 2) := by
          simp_rw [← add_assoc (x ^ 30), sum_add_distrib, Finset.sum_div]
        _ = L := by
          simp only [L, sum_const, card_range, nsmul_eq_mul]
          ring
    exact h.trans_eq (congrArg exp hL)
  have hnorm : ‖∑ y ∈ t, c y • sumKernelChain (K y) v m z‖ ≤ exp (x ^ 60 + L) := by
    calc
      _ ≤ ∑ y ∈ t, ‖c y‖ * exp L := norm_sum_le_of_le t fun y hy ↦
        (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hsum y hy) (norm_nonneg _))
      _ ≤ exp (x ^ 60 + L) := by
        rw [← sum_mul, exp_add (x ^ 60) L]
        exact mul_le_mul_of_nonneg_right hc (exp_nonneg _)
  have hcore := restrictedChain_overhead_le hb hb' hf hm hg hl hl'
  calc
    _ ≤ exp (x ^ 70 - S * l) * exp (x ^ 60 + L) ^ 2 := by
      refine (hR _).trans ?_
      gcongr
    _ = exp (x ^ 70 - S * l + (x ^ 60 + L) + (x ^ 60 + L)) := by
      simp only [exp_add, pow_two]
      ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      dsimp only [L]
      nlinarith only [hrow, hcore, mul_le_mul_of_nonneg_right hS hl]

end TauCeti.ThetaLift
