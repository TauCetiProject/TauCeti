/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.WildPrimes
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Specialization cusps of hypergeometric data

The valuations of a rational parameter `t` and `t - 1` determine whether its reduction approaches
the cusp zero, infinity, or one. The zero cusp has positive valuation of `t`, the infinity cusp
has negative valuation, and the one cusp has valuation zero for `t` and positive valuation for
`t - 1`. These conventions identify which local monodromy enters a tame conductor calculation.

For cyclotomic data, a prime is tame when it is not wild and a cusp occurs; it is good when it
is not wild and no cusp occurs. Inversion exchanges the zero and infinity cusps, fixes the one
cusp, and preserves the good and tame predicates, including when the datum is swapped.

The definitions are total: Mathlib assigns valuation zero to zero, so both `t = 0` and `t = 1`
have no cusp. Arithmetic applications to traces must separately require `t ≠ 0`. Away from
`t = 1`, good primes are exactly the non-wild primes where `t` and `t - 1` have valuation zero.

## References

* D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives*, Notices Amer. Math. Soc.
  69 (2022), §§10 and 13, especially equation (13.1).
-/

public section

namespace TauCeti.Hypergeometric

/-- The three punctures of the hypergeometric parameter line. -/
inductive Cusp
  /-- The puncture at zero. -/
  | zero
  /-- The puncture at infinity. -/
  | inf
  /-- The puncture at one. -/
  | one
  deriving DecidableEq

namespace Cusp

/-- The permutation of cusps induced by inversion of the parameter. -/
def inv : Cusp → Cusp
  | zero => inf
  | inf => zero
  | one => one

@[simp]
theorem inv_zero : zero.inv = inf := (rfl)

@[simp]
theorem inv_inf : inf.inv = zero := (rfl)

@[simp]
theorem inv_one : one.inv = one := (rfl)

@[simp]
theorem inv_inv (c : Cusp) : c.inv.inv = c := by
  cases c <;> rfl

end Cusp

/-- The specialization cusp at `p`, or `none` if neither `t` nor `t - 1` approaches a cusp.
At zero and one the totalized valuation convention gives `none`. -/
noncomputable def cuspAt (t : ℚ) (p : ℕ) : Option Cusp :=
  if 0 < padicValRat p t then some .zero
  else if padicValRat p t < 0 then some .inf
  else if 0 < padicValRat p (t - 1) then some .one
  else none

variable {t : ℚ} {p : ℕ}

/-- Reduction to the zero cusp is positive valuation of the parameter. -/
@[simp]
theorem cuspAt_eq_some_zero_iff : cuspAt t p = some .zero ↔ 0 < padicValRat p t := by
  unfold cuspAt
  split_ifs <;> simp_all

/-- Reduction to infinity is negative valuation of the parameter. -/
@[simp]
theorem cuspAt_eq_some_inf_iff : cuspAt t p = some .inf ↔ padicValRat p t < 0 := by
  unfold cuspAt
  split_ifs <;> simp_all
  omega

/-- Reduction to the one cusp requires valuation zero for `t` and positive valuation for
`t - 1`. -/
@[simp]
theorem cuspAt_eq_some_one_iff : cuspAt t p = some .one ↔
    padicValRat p t = 0 ∧ 0 < padicValRat p (t - 1) := by
  unfold cuspAt
  split_ifs <;> simp_all <;> omega

/-- No cusp occurs exactly when `t` has valuation zero and `t - 1` has nonpositive valuation. -/
@[simp]
theorem cuspAt_eq_none_iff : cuspAt t p = none ↔
    padicValRat p t = 0 ∧ padicValRat p (t - 1) ≤ 0 := by
  unfold cuspAt
  split_ifs <;> simp_all <;> omega

/-- The totalized value at the excluded parameter zero has no cusp. -/
@[simp]
theorem cuspAt_zero (p : ℕ) : cuspAt 0 p = none := by
  simp [cuspAt]

/-- The special parameter one has no cusp under the valuation convention. -/
@[simp]
theorem cuspAt_one (p : ℕ) : cuspAt 1 p = none := by
  simp [cuspAt]

section Prime

variable [Fact p.Prime]

/-- At a prime, absence of a cusp means that both `t` and `t - 1` have valuation zero.
This includes the totalized parameters zero and one. -/
theorem cuspAt_eq_none_iff_of_prime : cuspAt t p = none ↔
    padicValRat p t = 0 ∧ padicValRat p (t - 1) = 0 := by
  by_cases ht : t = 1
  · simp [ht]
  rw [cuspAt_eq_none_iff]
  constructor
  · rintro ⟨hv, hle⟩
    have hmin := padicValRat.min_le_padicValRat_add (p := p)
      (q := t) (r := -1) (by simpa only [← sub_eq_add_neg] using sub_ne_zero.mpr ht)
    simp only [padicValRat.neg, padicValRat.one, hv, min_self] at hmin
    exact ⟨hv, le_antisymm hle (by simpa [sub_eq_add_neg] using hmin)⟩
  · rintro ⟨hv, hsub⟩
    exact ⟨hv, hsub.le⟩

/-- Inversion exchanges the zero and infinity cusps and fixes the one cusp. This also holds
at the totalized parameter zero. -/
@[simp]
theorem cuspAt_inv (t : ℚ) : cuspAt t⁻¹ p = (cuspAt t p).map Cusp.inv := by
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  by_cases hv : padicValRat p t = 0
  · have heq : t⁻¹ - 1 = -(t - 1) / t := by field_simp; ring
    have hsub : padicValRat p (t⁻¹ - 1) = padicValRat p (t - 1) := by
      rw [heq, padicValRat.div (neg_ne_zero.mpr (sub_ne_zero.mpr ht1)) ht0,
        padicValRat.neg, hv, sub_zero]
    simp [cuspAt, hv, hsub]
  · rcases lt_or_gt_of_ne hv with hneg | hpos
    · simp [cuspAt, hneg, not_lt_of_gt hneg]
    · simp [cuspAt, hpos, not_lt_of_gt hpos]

end Prime

namespace CyclotomicData

variable (D : CyclotomicData)

/-- A tame prime is non-wild and the specialization approaches one of the three cusps. -/
def IsTame (t : ℚ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ D.IsWild p ∧ cuspAt t p ≠ none

/-- A good prime is non-wild and the specialization approaches none of the three cusps. -/
def IsGood (t : ℚ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ D.IsWild p ∧ cuspAt t p = none

/-- Tameness is equivalent to being a non-wild prime with a specialization cusp. -/
theorem isTame_iff_cuspAt_ne_none : D.IsTame t p ↔
    p.Prime ∧ ¬ D.IsWild p ∧ cuspAt t p ≠ none := (Iff.rfl)

/-- Goodness is equivalent to being a non-wild prime without a specialization cusp. -/
theorem isGood_iff_cuspAt_eq_none : D.IsGood t p ↔
    p.Prime ∧ ¬ D.IsWild p ∧ cuspAt t p = none := (Iff.rfl)

/-- Tameness is the non-wild valuation criterion. In particular no prime is tame at `t = 1`. -/
theorem isTame_iff : D.IsTame t p ↔
    p.Prime ∧ ¬ D.IsWild p ∧ (padicValRat p t ≠ 0 ∨ 0 < padicValRat p (t - 1)) := by
  simp only [IsTame, ne_eq, cuspAt_eq_none_iff, not_and_or, not_le]

/-- Goodness is absence of wildness together with the no-cusp valuation criterion. -/
theorem isGood_iff : D.IsGood t p ↔
    p.Prime ∧ ¬ D.IsWild p ∧ padicValRat p t = 0 ∧ padicValRat p (t - 1) ≤ 0 := by
  simp [IsGood, cuspAt_eq_none_iff]

/-- At a prime, goodness means absence of wildness and valuation zero for `t` and `t - 1`. -/
theorem isGood_iff_of_prime (hp : p.Prime) : D.IsGood t p ↔
    ¬ D.IsWild p ∧ padicValRat p t = 0 ∧ padicValRat p (t - 1) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [IsGood, hp, true_and, cuspAt_eq_none_iff_of_prime]

/-- Every prime is good, tame, or wild. -/
theorem isGood_or_isTame_or_isWild (t : ℚ) (hp : p.Prime) :
    D.IsGood t p ∨ D.IsTame t p ∨ D.IsWild p := by
  by_cases hw : D.IsWild p
  · exact Or.inr (Or.inr hw)
  by_cases hc : cuspAt t p = none
  · exact Or.inl ⟨hp, hw, hc⟩
  · exact Or.inr (Or.inl ⟨hp, hw, hc⟩)

/-- A prime is good exactly when it is neither tame nor wild. -/
theorem isGood_iff_not_isTame_and_not_isWild (hp : p.Prime) :
    D.IsGood t p ↔ ¬ D.IsTame t p ∧ ¬ D.IsWild p := by
  simp only [IsGood, IsTame, hp, true_and]
  tauto

/-- A prime is tame exactly when it is neither good nor wild. -/
theorem isTame_iff_not_isGood_and_not_isWild (hp : p.Prime) :
    D.IsTame t p ↔ ¬ D.IsGood t p ∧ ¬ D.IsWild p := by
  simp only [IsGood, IsTame, hp, true_and]
  tauto

/-- No prime is tame at the special parameter one. -/
@[simp]
theorem not_isTame_one (p : ℕ) : ¬ D.IsTame 1 p := by
  simp [IsTame]

/-- At one the good primes are exactly the non-wild primes. -/
@[simp]
theorem isGood_one_iff : D.IsGood 1 p ↔ p.Prime ∧ ¬ D.IsWild p := by
  simp [IsGood]

/-- Swapping the cyclotomic indices preserves tameness. -/
@[simp]
theorem isTame_swap : D.swap.IsTame t p ↔ D.IsTame t p := by
  simp [IsTame]

/-- Swapping the cyclotomic indices preserves goodness. -/
@[simp]
theorem isGood_swap : D.swap.IsGood t p ↔ D.IsGood t p := by
  simp [IsGood]

/-- Inversion of the specialization parameter preserves goodness. -/
@[simp]
theorem isGood_inv : D.IsGood t⁻¹ p ↔ D.IsGood t p := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp [IsGood, cuspAt_inv]
  · simp [IsGood, hp]

/-- Inversion of the specialization parameter preserves tameness. -/
@[simp]
theorem isTame_inv : D.IsTame t⁻¹ p ↔ D.IsTame t p := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    simp [IsTame, cuspAt_inv]
  · simp [IsTame, hp]

end CyclotomicData

end TauCeti.Hypergeometric
