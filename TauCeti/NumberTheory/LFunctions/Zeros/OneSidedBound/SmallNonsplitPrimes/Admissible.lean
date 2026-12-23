/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ExceptionalPrimes.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SmallNonsplitPrimes

/-!
# Small nonsplit primes and the loss on admissible data

Let `D` be admissible data with chain length `m = 2 ^ D.e`, `f` cyclotomic place labels and long
order `a = x * b`. At a natural number `p`:

* `p` is *small nonsplit* if `p < x₁` and `p` does not split in the quadratic base, that is, for
  a prime `p`, if `p ∈ smallNonsplitPrimes P.d x₁`;
* the *loss* `D.primeLoss p` is `f a (log b)² / p`, multiplied by `m` if `p ≡ ±1 (mod m)`: the
  generic `OneSidedBound.primeLoss` on the datum. At a small nonsplit prime the allowed loss
  `allowedLoss` is twice the loss (`allowedLoss_of_prime_of_lt_of_legendreSym_ne_one`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.IsSmallNonsplit`
* `TauCeti.OneSidedBound.AdmissibleData.primeLoss`

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.isSmallNonsplit_iff_mem_smallNonsplitPrimes`: a prime is
  small nonsplit exactly when it lies in `smallNonsplitPrimes`.
* `TauCeti.OneSidedBound.AdmissibleData.div_le_primeLoss`: `f a (log b)² / p ≤ loss(p)`.
* `TauCeti.OneSidedBound.AdmissibleData.IsExceptional.primeLoss_eq`: the loss at an exceptional
  prime is not amplified.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/UpperBound/Size/ShortColumns.lean`, declarations `New.Data.IsSmallNonsplit` and
`New.Data.loss`, and file `grh/src/New/UpperBound/Divisibility/JetExponent.lean`, declaration
`New.Data.le_loss`.
-/

public noncomputable section

open Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- `p` is *small nonsplit*: below the second cutoff and not split in the quadratic base. -/
def IsSmallNonsplit (p : ℕ) : Prop := p < D.x₁ ∧ legendreSym P.d p ≠ 1

/-- Unfold the small nonsplit condition. -/
theorem isSmallNonsplit_iff (p : ℕ) :
    D.IsSmallNonsplit p ↔ p < D.x₁ ∧ legendreSym P.d p ≠ 1 := Iff.rfl

/-- A prime is small nonsplit exactly when it lies in the normalization's small-prime set. -/
theorem isSmallNonsplit_iff_mem_smallNonsplitPrimes {p : Nat.Primes} :
    D.IsSmallNonsplit p.val ↔ p ∈ smallNonsplitPrimes P.d D.x₁ :=
  mem_smallNonsplitPrimes.symm

/-- The loss at `p`: `f a (log b)² / p`, with `f` the number of place labels and `a = x * b`,
multiplied by the chain length `2 ^ D.e` when `p ≡ ±1` modulo it. -/
def primeLoss (p : ℕ) : ℝ :=
  OneSidedBound.primeLoss (2 ^ D.e) (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p

/-- The loss is the generic local loss at the parameters of the datum. -/
theorem primeLoss_def (p : ℕ) : D.primeLoss p =
    OneSidedBound.primeLoss (2 ^ D.e) (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p :=
  (rfl)

/-- The loss is nonnegative. -/
theorem primeLoss_nonneg (p : ℕ) : 0 ≤ D.primeLoss p := OneSidedBound.primeLoss_nonneg _ _ _ _ _

/-- The loss is at least `f a (log b)² / p`; it is this quantity, multiplied by the chain length
`2 ^ D.e ≥ 1` when `p ≡ ±1` modulo it. -/
theorem div_le_primeLoss (p : ℕ) :
    (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (x * D.b : ℕ) * log D.b ^ 2 / p ≤
      D.primeLoss p :=
  OneSidedBound.div_le_primeLoss Nat.one_le_two_pow _ _ _ _

/-- At an exceptional prime, which is not `±1` modulo the chain length, the loss is not
amplified. -/
theorem IsExceptional.primeLoss_eq {D : AdmissibleData P vacuumBound x} {p : ℕ}
    (h : D.IsExceptional p) :
    D.primeLoss p = (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * (x * D.b : ℕ) *
      log D.b ^ 2 / p :=
  primeLoss_of_not_dvd _ _ _ (not_or.mpr ⟨h.not_dvd_sub_one, h.not_dvd_add_one⟩)

end TauCeti.OneSidedBound.AdmissibleData
