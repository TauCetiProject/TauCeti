/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import TauCeti.NumberTheory.SelbergSieve.Prime.Interval
public import TauCeti.NumberTheory.SelbergSieve.RemainderMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The level of distribution of a sieve family

A family `F : ℝ → BoundingSieve` of sieves indexed by a real parameter `x` has *level of
distribution* `θ > 0` if its approximate masses `X(x)` are nonnegative for `x ≥ 2` and its
remainders are small on average up to almost `x ^ θ`: for every `A > 0` there are `B, C > 0`
and `x₀ ≥ 2` such that, for all `x ≥ x₀`,
`∑_{d ∣ P(x), d < x ^ θ / (log x) ^ B} |R_d(x)| ≤ C X(x) / (log x) ^ A`.
The sum is the truncated remainder mass `BoundingSieve.remainderMass` of `F x`. The family and
the level are fixed before `A`, and `B`, `C`, `x₀` depend only on `F`, `θ` and `A`, never on the
varying `x`. This is the hypothesis under which a combinatorial sieve, applied with sifting range
a small power of `x`, has an error term smaller than its main term by any power of `log x`.

The remainder mass is an absolute divisor sum with a strict cutoff, and includes the remainder
`R_1 = A_1 - X` of the mass normalization, so a family whose masses misestimate the population
by a bounded but nonvanishing amount has no positive level
(`TauCeti.not_hasSieveLevel_of_le_abs_rem_one`). The predicate concerns a weighted sieve family;
it is not the level of distribution of the primes in arithmetic progressions.

## Main definitions

* `TauCeti.HasSieveLevel F θ`: the family `F` has level of distribution `θ`.

## Main results

* `TauCeti.hasSieveLevel_iff`: the predicate is the displayed quantified estimate together with
  `0 < θ` and the nonnegativity of the masses.
* `TauCeti.HasSieveLevel.mono`: a family of level `θ` has every level `0 < η ≤ θ`.
* `TauCeti.HasSieveLevel.exists_remainderMass_rpow_le`: below its level, at the cutoff `x ^ η`
  with `η < θ`, the remainder mass is `O(X(x) / (log x) ^ A)` for every real `A`, with no
  logarithmic loss in the cutoff.
* `TauCeti.HasSieveLevel.exists_abs_rem_one_le`: the mass normalization error `R_1` of a family
  with a level is `O(X(x) / (log x) ^ A)` for every real `A`.
* `TauCeti.HasSieveLevel.of_abs_rem_le`: a family whose remainders are bounded by `c` and whose
  masses satisfy `c x ^ θ ≤ M X(x)` has level `θ`.
* `TauCeti.hasSieveLevel_of_rem_eq_zero`: an exact family, with nonnegative masses and all
  remainders zero, has every positive level.
* `TauCeti.hasSieveLevel_primeInterval`: sifting the integers of an interval `(a(x), a(x) + x]`
  with `a(x) ≥ 0`, by the primes up to any cutoff `z(x)`, gives a family of level one.
* `TauCeti.not_hasSieveLevel_of_le_abs_rem_one`: a family with bounded masses whose remainder
  at `1` stays at least `c > 0` has no level.

## References

* K. S. Kedlaya, *Notes on analytic number theory*, Chapter 12, §12.1 (the discussion of the
  remainder terms) and §12.2 (the remainder sum `R(x, y)`).
-/

public section

open Filter BoundingSieve

namespace TauCeti

variable {F : ℝ → BoundingSieve} {θ η : ℝ}

/-- A family of sieves `F`, indexed by a real parameter `x`, has *level of distribution* `θ` if
`θ > 0`, its approximate masses `X(x) = (F x).totalMass` are nonnegative for `x ≥ 2`, and for every
`A > 0` there are `B > 0`, `C > 0` and `x₀ ≥ 2` such that for all `x ≥ x₀` the remainder mass
`∑_{d ∣ P(x), d < x ^ θ / (log x) ^ B} |R_d(x)|` is at most `C X(x) / (log x) ^ A`. -/
structure HasSieveLevel (F : ℝ → BoundingSieve) (θ : ℝ) : Prop where
  /-- The level of a sieve family is positive. -/
  pos : 0 < θ
  /-- The approximate masses of a family with a level are nonnegative from `x = 2` on. -/
  totalMass_nonneg : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass
  /-- The remainder estimate of a family with a level: for each `A > 0`, one choice of `B`, `C`
  and `x₀` serves every `x ≥ x₀`. -/
  exists_remainderMass_le : ∀ A : ℝ, 0 < A →
    ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ), ∀ x ≥ x₀,
      (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A

/-- The level of distribution of a sieve family, written out as one quantified statement. -/
theorem hasSieveLevel_iff :
    HasSieveLevel F θ ↔ 0 < θ ∧ (∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass) ∧
      ∀ A : ℝ, 0 < A → ∃ B > (0 : ℝ), ∃ C > (0 : ℝ), ∃ x₀ ≥ (2 : ℝ),
        ∀ x ≥ x₀,
          (F x).remainderMass (x ^ θ / Real.log x ^ B) ≤ C * (F x).totalMass / Real.log x ^ A :=
  ⟨fun h ↦ ⟨h.pos, h.totalMass_nonneg, h.exists_remainderMass_le⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- A sieve family of level `θ` has every smaller positive level `η`: the remainder mass is
monotone in the cutoff, and `x ^ η ≤ x ^ θ` for `x ≥ 1`. -/
theorem HasSieveLevel.mono (h : HasSieveLevel F θ) (hη : 0 < η) (hηθ : η ≤ θ) :
    HasSieveLevel F η where
  pos := hη
  totalMass_nonneg := h.totalMass_nonneg
  exists_remainderMass_le A hA := by
    obtain ⟨B, hB, C, hC, x₀, hx₀, hbound⟩ := h.exists_remainderMass_le A hA
    refine ⟨B, hB, C, hC, x₀, hx₀, fun x hx ↦ (remainderMass_mono _ ?_).trans (hbound x hx)⟩
    have hx1 : 1 ≤ x := by linarith
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 hηθ)
      (Real.rpow_nonneg (Real.log_nonneg hx1) B)

/-- **Remainder mass below the level.** If a sieve family has level `θ` and `η < θ`, then for
every real `A` the remainder mass below the cutoff `x ^ η` is eventually at most
`C X(x) / (log x) ^ A`: the factor `(log x) ^ B` lost in the cutoff of the level is absorbed by
the power saving `x ^ (θ - η)`. -/
theorem HasSieveLevel.exists_remainderMass_rpow_le (h : HasSieveLevel F θ) (hη : η < θ)
    (A : ℝ) :
    ∃ C > 0, ∀ᶠ x in atTop,
      (F x).remainderMass (x ^ η) ≤ C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨B, -, C, hC, x₀, hx₀, hbound⟩ :=
    h.exists_remainderMass_le (max A 1) (lt_max_of_lt_right one_pos)
  refine ⟨C, hC, ?_⟩
  filter_upwards [(isLittleO_log_rpow_rpow_atTop B (sub_pos.2 hη)).eventuallyLE,
    eventually_ge_atTop x₀, eventually_ge_atTop (Real.exp 1)] with x hlog hx hxe
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hL : 0 < Real.log x ^ B := Real.rpow_pos_of_pos (by linarith) B
  refine ((remainderMass_mono _ ?_).trans (hbound x hx)).trans ?_
  · -- the cutoff `x ^ η` lies below the cutoff `x ^ θ / (log x) ^ B` of the level
    rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hlog
    rw [le_div_iff₀ hL]
    calc x ^ η * Real.log x ^ B ≤ x ^ η * x ^ (θ - η) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hx0.le η)
      _ = x ^ θ := by rw [← Real.rpow_add hx0, add_sub_cancel]
  · -- the saving `(log x) ^ (max A 1)` is at least `(log x) ^ A`
    exact div_le_div_of_nonneg_left (mul_nonneg hC.le (h.totalMass_nonneg x (by linarith)))
      (Real.rpow_pos_of_pos (by linarith) A)
      (Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_left A 1))

/-- **The mass normalization error of a family with a level.** If a sieve family has a level,
then for every real `A` its remainder `R_1 = A_1 - X` at the divisor `1` is eventually at most
`C X(x) / (log x) ^ A` in absolute value. -/
theorem HasSieveLevel.exists_abs_rem_one_le (h : HasSieveLevel F θ) (A : ℝ) :
    ∃ C > 0, ∀ᶠ x in atTop, |(F x).rem 1| ≤ C * (F x).totalMass / Real.log x ^ A := by
  obtain ⟨C, hC, hev⟩ := h.exists_remainderMass_rpow_le (half_lt_self h.pos) A
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_gt_atTop 1] with x hx hx1
  refine (abs_rem_le_remainderMass _ (one_dvd _) ?_).trans hx
  rw [Nat.cast_one]
  exact Real.one_lt_rpow hx1 (half_pos h.pos)

/-- **A criterion for a level.** Let `θ > 0`. If the masses of a sieve family are nonnegative for
`x ≥ 2`, its remainders at the divisors of the sifting product are bounded by `c` in absolute value,
and `c x ^ θ ≤ M X(x)`, then the family has level `θ`: the remainder mass below
`x ^ θ / (log x) ^ A` is at most `c x ^ θ / (log x) ^ A ≤ M X(x) / (log x) ^ A`. -/
theorem HasSieveLevel.of_abs_rem_le {c M : ℝ} (hθ : 0 < θ)
    (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hrem : ∀ x : ℝ, 2 ≤ x → ∀ d, d ∣ (F x).prodPrimes → |(F x).rem d| ≤ c)
    (hcM : ∀ x : ℝ, 2 ≤ x → c * x ^ θ ≤ M * (F x).totalMass) :
    HasSieveLevel F θ where
  pos := hθ
  totalMass_nonneg := hX
  exists_remainderMass_le A hA := by
    have hc : 0 ≤ c := (abs_nonneg _).trans (hrem 2 le_rfl 1 (one_dvd _))
    refine ⟨A, hA, max M 1, lt_max_of_lt_right one_pos, 2, le_rfl, fun x hx ↦ ?_⟩
    have hL : 0 < Real.log x ^ A := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) A
    calc (F x).remainderMass (x ^ θ / Real.log x ^ A)
        ≤ c * (x ^ θ / Real.log x ^ A) :=
          (F x).remainderMass_le_mul hc (by positivity) fun d hd _ ↦ hrem x hx d hd
      _ = c * x ^ θ / Real.log x ^ A := (mul_div_assoc _ _ _).symm
      _ ≤ M * (F x).totalMass / Real.log x ^ A :=
          div_le_div_of_nonneg_right (hcM x hx) hL.le
      _ ≤ max M 1 * (F x).totalMass / Real.log x ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left M 1) (hX x hx)) hL.le

/-- An exact sieve family, with nonnegative masses and every remainder zero from `x = 2` on, has
every positive level. -/
theorem hasSieveLevel_of_rem_eq_zero (hθ : 0 < θ) (hX : ∀ x : ℝ, 2 ≤ x → 0 ≤ (F x).totalMass)
    (hrem : ∀ x : ℝ, 2 ≤ x → ∀ d, d ∣ (F x).prodPrimes → (F x).rem d = 0) :
    HasSieveLevel F θ :=
  HasSieveLevel.of_abs_rem_le (c := 0) (M := 0) hθ hX
    (fun x hx d hd ↦ by rw [hrem x hx d hd, abs_zero]) fun _ _ ↦ by simp

/-- **The interval sieve has level one.** Sifting the integers of the interval `(a(x), a(x) + x]`
with unit weights, density `1 / d`, mass `x` and any prime cutoff `z(x)` gives a sieve family of
level one, provided the left endpoints satisfy `a(x) ≥ 0` for `x ≥ 2`: every remainder is less
than one, so the remainder mass below `x / (log x) ^ A` is at most `x / (log x) ^ A`. -/
theorem hasSieveLevel_primeInterval (a z : ℝ → ℝ) (ha : ∀ x : ℝ, 2 ≤ x → 0 ≤ a x) :
    HasSieveLevel (fun x ↦ primeInterval (a x) x (z x)) 1 :=
  HasSieveLevel.of_abs_rem_le (c := 1) (M := 1) one_pos
    (fun x hx ↦ by rw [primeInterval_totalMass]; linarith)
    (fun x hx d _ ↦ (abs_rem_primeInterval_lt_one _ _ _ (ha x hx) (by linarith) d).le)
    fun x _ ↦ by rw [primeInterval_totalMass, Real.rpow_one]

/-- **A family with a persistent normalization error has no level.** If the masses of a sieve
family are eventually at most `M` and its remainder `R_1 = A_1 - X` at the divisor `1` is
eventually at least `c > 0` in absolute value, then the family has no level of distribution:
`R_1` would have to be `O(M / log x)`. -/
theorem not_hasSieveLevel_of_le_abs_rem_one {M c : ℝ} (hc : 0 < c)
    (hX : ∀ᶠ x in atTop, (F x).totalMass ≤ M) (hR : ∀ᶠ x in atTop, c ≤ |(F x).rem 1|) :
    ¬HasSieveLevel F θ := by
  intro h
  obtain ⟨C, hC, hev⟩ := h.exists_abs_rem_one_le 1
  have ht : Tendsto (fun x ↦ C * M / Real.log x ^ (1 : ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨x, hx, hXx, hRx, hsmall, hx1⟩ := (hev.and <| hX.and <| hR.and <|
    (ht.eventually (gt_mem_nhds hc)).and (eventually_gt_atTop 1)).exists
  have hL : 0 < Real.log x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact Real.log_pos hx1
  have hCM : C * (F x).totalMass / Real.log x ^ (1 : ℝ) ≤ C * M / Real.log x ^ (1 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hXx hC.le) hL.le
  linarith

end TauCeti
