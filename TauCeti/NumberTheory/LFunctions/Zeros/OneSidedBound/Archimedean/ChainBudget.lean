/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Archimedean.Chain
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Archimedean.Cost
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host

/-!
# The archimedean size budget of a finite theta-lift chain on admissible data

The abstract norm aggregation `norm_sq_le_exp_of_kernel_chain` bounds the restricted value of a
finite theta-lift combination by `exp (B + reference + A · (log b)^3)`, with the row costs,
the restriction saving, and the reference exponent left as parameters. On admissible data those
parameters are fixed: the row costs are the lift-diagram costs `liftRowCost` at the auxiliary
jet scale `log (p₀ p₁ / Ω)`, the saving is the restriction gain `#Φ_a · a · log N`, and the
reference exponent is the main amount minus the weighted total remainder plus the doubled
log-weighted prime gains. The arithmetic that assembles these —
`sum_liftRowCost_sub_card_aPlaces_mul_log_N_le` — then closes the exponent to the size budget
`β = h_main − m · rem + 2 Σ_p gain(p) log p + f · a · (log b)^3`.

This is the exponent of `New.Data.weylNormSq_restrictedChain_le` and
`New.Data.weylNormSq_compositeLift_le` in
[`New/UpperBound/Size/ArchimedeanSize.lean` of lsernau/grh-lean][short-proof]: once the chain's
lift kernels, their jet maps and the restriction to `Y_m` are built on this model, the size bound of
one restricted chain (ShortGRH `CompositeThetaLiftsAndShortForms` §5.4) is this lemma applied to
them, with `B` the squared-norm bound on the source form `φ`.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Finset NumberField Real
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- **The archimedean size budget of a chain on admissible data.** Fix admissible data `D` and a
finite theta-lift chain of `m = 2 ^ D.e` steps: at each class representative the value at step
`j + 1` is the finite sum `∑ p ∈ classes j, K r j q p (u r j p)` of the kernel `K` applied over the
classes (`hstep`), the values on the first classes have squared norm at most `exp B` (`hinit`),
each stage has at most `exp (x ^ 30)` classes (`hclasses`), the coefficients `c` have `ℓ¹`-norm at
most `exp (x ^ 60)` (`hcoeff`), and each kernel step multiplies the norm by at most
`exp (x ^ 50 + liftRowCost c₀ j / 2)` at the auxiliary jet scale
`c₀ = log (p₀ p₁ / jetScale)` (`hK`). If the restricted vector `y` recovers the combined value with
the restriction gain `#Φ_a · a · log N` (`hrestrict`), then its squared norm is at most
`exp (B + β)` with the size budget
`β = mainAmount − m · totalRemainder + 2 Σ_p gain(p) log p + f · a · (log b)^3`, where `f` is the
number of infinite places of the host field, `a = x · b`, and the gain sum runs over the primes
`p < x₁` below `a` that do not split in `ℚ(√-d)`. This assembles the abstract aggregation
`norm_sq_le_exp_of_kernel_chain` with the row-cost comparison
`sum_liftRowCost_sub_card_aPlaces_mul_log_N_le`; it is the exponent of the size bound for one
restricted chain of `New.Data.weylNormSq_restrictedChain_le`. -/
theorem norm_sq_le_exp_budget_of_kernel_chain (D : AdmissibleData P vacuumBound x)
    {η Y : Type*} {X V : ℕ → Type*} [∀ j, SeminormedAddCommGroup (V j)]
    [SMulZeroClass ℂ (V (2 ^ D.e))] [IsBoundedSMul ℂ (V (2 ^ D.e))] [SeminormedAddCommGroup Y]
    (classes : ∀ j, Finset (X j)) (t : Finset η) (c : η → ℂ)
    (u : η → ∀ j, X j → V j) (K : η → ∀ j, X (j + 1) → X j → V j → V (j + 1))
    (q : X (2 ^ D.e)) (y : Y) {B : ℝ}
    (hstep : ∀ r ∈ t, ∀ j < 2 ^ D.e, ∀ q,
      u r (j + 1) q = ∑ p ∈ classes j, K r j q p (u r j p))
    (hinit : ∀ r ∈ t, ∀ p ∈ classes 0, ‖u r 0 p‖ ^ 2 ≤ exp B)
    (hclasses : ∀ j < 2 ^ D.e, ((classes j).card : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hcoeff : ∑ r ∈ t, ‖c r‖ ≤ exp ((x : ℝ) ^ 60))
    (hK : ∀ r ∈ t, ∀ j < 2 ^ D.e, ∀ q p, p ∈ classes j →
      ‖K r j q p (u r j p)‖ ≤
        exp ((x : ℝ) ^ 50 +
          D.liftRowCost (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))) j / 2) *
          ‖u r j p‖)
    (hrestrict : ‖y‖ ^ 2 ≤
      exp ((x : ℝ) ^ 70 + x ^ 56 - D.aPlaces.card * ((x * D.b : ℕ) : ℝ) * log (D.N : ℝ)) *
        ‖∑ r ∈ t, c r • u r (2 ^ D.e) q‖ ^ 2) :
    ‖y‖ ^ 2 ≤ exp (B + (D.mainAmount -
      (2 ^ D.e : ℕ) * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x * D.b : ℕ) : ℝ) x D.x₁ +
      2 * (∑ p ∈ (Nat.primesLE (x * D.b)).filter (fun p ↦ p < D.x₁ ∧ legendreSym P.d p ≠ 1),
        chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces
          ((x * D.b : ℕ) : ℝ) (fun τ ↦ (D.cutoffWeight τ : ℝ))
          (fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ) p * log p)) +
      (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) * ((x * D.b : ℕ) : ℝ) *
        log (D.b : ℝ) ^ 3) := by
  have hcard : (Fintype.card (InfinitePlace (P.hostField (22 * D.e))) : ℝ) =
      Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ := by
    rw [Fintype.card_congr (P.hostPlaceEquiv (22 * D.e))]
  -- The row-cost comparison closes the exponent once the host places are counted by `(ZMod q₁)ˣ`.
  have h := D.norm_sq_le_exp_of_kernel_chain classes t c u K q y
    (D.liftRowCost (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))))
    (saving := D.aPlaces.card * ((x * D.b : ℕ) : ℝ) * log (D.N : ℝ))
    (reference := D.mainAmount -
      (2 ^ D.e : ℕ) * P.totalRemainder (22 * D.e) D.bPlaces (x * D.b) ((x * D.b : ℕ) : ℝ) x D.x₁ +
      2 * (∑ p ∈ (Nat.primesLE (x * D.b)).filter (fun p ↦ p < D.x₁ ∧ legendreSym P.d p ≠ 1),
        chainPrimeGain P.d (x * D.b) (2 ^ D.e) (3 ^ D.e' + 1 - 2 ^ D.e) D.aPlaces
          ((x * D.b : ℕ) : ℝ) (fun τ ↦ (D.cutoffWeight τ : ℝ))
          (fun n τ ↦ P.placeOfInt (22 * D.e) (-(n : ℤ)) * τ) p * log p))
    hstep hinit hclasses hcoeff hK hrestrict ?_
  · simpa only [] using h
  · intro A
    have hcost := D.sum_liftRowCost_sub_card_aPlaces_mul_log_N_le
    simp only [A, hcard]
    simp only [] at hcost
    linarith only [hcost]

end TauCeti.OneSidedBound.AdmissibleData
