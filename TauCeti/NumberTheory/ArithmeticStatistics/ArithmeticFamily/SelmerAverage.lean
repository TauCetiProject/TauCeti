/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Selmer.NumberField
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.Average
public import TauCeti.NumberTheory.ArithmeticStatistics.ArithmeticFamily.EllipticCurve
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Rank density from Selmer averages

Order rational elliptic curves by naive height, counting each isomorphism class once.
For a positive integer `n`, `SelmerAverageConjecture n` asserts that the average size of the
`n`-Selmer group exists and equals the sum of the divisors of `n`. We verify this at
`n = 1`. At any single level satisfying the conjecture, the upper density of curves of
rank at least `r` is at most `σ(n) / n^r`. Consequently, if the conjecture holds at
infinitely many levels, curves of rank at least two have density zero.

## Main results

* `TauCeti.EllipticFamily.pow_rank_le_selmerSize`: for `n > 0`, the `n`-Selmer group with
  local conditions at all places has order at least `n` to the Mordell–Weil rank.
* `TauCeti.EllipticFamily.selmerAverageConjecture_one` gives the first case of Conjecture 4.
* `TauCeti.EllipticFamily.SelmerAverageConjecture.upperDensity_ofRankAtLeast_le`: if the
  conjecture holds at level `n`, curves of rank at least `r` have upper density at most
  `σ(n) / n^r`.
* `TauCeti.EllipticFamily.hasDensity_zero_setOf_two_le_rank_of_selmerAverageConjecture`
  is Proposition 5.

## Argument

For positive `n`, the Kummer map embeds `E(ℚ) / nE(ℚ)` into the Selmer group.
Counting the quotient directly gives `n^rank` times the order of the rational
`n`-torsion subgroup, without choosing generators of the free part. Each curve
of rank at least two therefore contributes at least `n²` to the Selmer sum.

Markov's inequality for arithmetic families gives the counting step in Proposition 5. The
averages use strict cutoffs, whereas upper density uses inclusive ones. For a
fixed level, a sufficiently small increase in the cutoff lets a strict count
recover the inclusive sample. Once we have taken the upper limit in height,
the estimate `σ(n) = O(n^(3/2))` suffices to make the bound tend to zero as
the level grows. No uniform rate of convergence in height is needed.

## References

Manjul Bhargava and Arul Shankar, *The average number of elements in the 4-Selmer
groups of elliptic curves is 7*, [arXiv:1312.7333v1](https://arxiv.org/abs/1312.7333v1),
§1, Conjecture 4 and Proposition 5, p. 2.
-/

public section

noncomputable section

namespace TauCeti.EllipticFamily

open Filter
open scoped Topology

/-! ### Selmer sizes -/

/-- The size of the `n`-Selmer group over `ℚ`, as a real-valued statistic for
height averages. The local conditions run over all finite and infinite places.
The value at level zero is set to zero. -/
def selmerSize (n : ℕ) (E : Carrier) : ℝ :=
  if n = 0 then 0 else
    (Nat.card ((E.model.baseChange ℚ).selmerGroup
      (fun v : GlobalNumberFields.Place ℚ ↦
        IsSepClosed.lift (M := SeparableClosure v.Completion)) n) : ℝ)

/-- Any choice of embeddings of separable closures at the places of `ℚ` gives
the same statistic. At a positive level this is the order of the group
cut out by the local conditions for those embeddings. -/
theorem selmerSize_apply (n : ℕ) (E : Carrier)
    (τ : ∀ v : GlobalNumberFields.Place ℚ, SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion) :
    selmerSize n E =
      if n = 0 then 0 else (Nat.card ((E.model.baseChange ℚ).selmerGroup τ n) : ℝ) := by
  rw [selmerSize, (E.model.baseChange ℚ).selmerGroup_eq_selmerGroup _ τ n]

/-- At level zero the statistic vanishes by convention. -/
@[simp]
theorem selmerSize_zero (E : Carrier) : selmerSize 0 E = 0 := by
  simp [selmerSize]

/-- At a positive level `n`, the order of the Selmer group is at least `n`
raised to the Mordell–Weil rank. -/
theorem pow_rank_le_selmerSize {n : ℕ} (hn : 0 < n) (E : Carrier) :
    (n : ℝ) ^ E.rank ≤ selmerSize n E := by
  let W := E.model.baseChange ℚ
  let τ (v : GlobalNumberFields.Place ℚ) : SeparableClosure ℚ →ₐ[ℚ] SeparableClosure v.Completion :=
    IsSepClosed.lift
  have : NeZero n := ⟨hn.ne'⟩
  have h := W.pow_rank_mul_card_ker_le_card_selmerGroup_place n τ
  rw [natCard_ker_nsmulAddMonoidHom_eq_natCard_torsionBy] at h
  have := W.finite_torsionBy (Int.natCast_ne_zero.mpr hn.ne')
  rw [E.rank_def, selmerSize_apply n E τ, ite_eq_right hn.ne']
  exact_mod_cast (Nat.le_mul_of_pos_right _ Nat.card_pos).trans h

/-- The Selmer size is positive exactly at the positive levels. -/
@[simp]
theorem selmerSize_pos_iff {n : ℕ} {E : Carrier} :
    0 < selmerSize n E ↔ 0 < n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact iff_of_true (lt_of_lt_of_le (by positivity) (pow_rank_le_selmerSize hn E)) hn

/-- The Selmer size is nonnegative at every level. -/
@[simp]
theorem selmerSize_nonneg (n : ℕ) (E : Carrier) : 0 ≤ selmerSize n E := by
  rw [selmerSize]
  split <;> positivity

/-- The level-one Selmer group is trivial, so its size is one on every curve. -/
@[simp]
theorem selmerSize_one (E : Carrier) : selmerSize 1 E = 1 := by
  simp [selmerSize]

/-! ### The Selmer average conjecture -/

/-- Bhargava and Shankar's Conjecture 4 at level `n`: the level is positive, and the
average of the `n`-Selmer size over all minimal pairs of naive height below `X` tends
to the divisor sum `σ(n)` as `X` tends to infinity. -/
structure SelmerAverageConjecture (n : ℕ) : Prop where
  /-- The level is positive. -/
  pos : 0 < n
  /-- The first moment of the Selmer size is the divisor sum. -/
  hasAverage : family.HasAverage (selmerSize n) (ArithmeticFunction.sigma 1 n : ℝ)

/-- The conjecture holds at level `n` exactly when `n` is positive and the `n`-Selmer
size has average `σ(n)`. -/
theorem selmerAverageConjecture_iff {n : ℕ} :
    SelmerAverageConjecture n ↔
      0 < n ∧ family.HasAverage (selmerSize n) (ArithmeticFunction.sigma 1 n : ℝ) :=
  ⟨fun h ↦ ⟨h.pos, h.hasAverage⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Level zero cannot witness the Selmer average conjecture. -/
@[simp]
theorem not_selmerAverageConjecture_zero : ¬ SelmerAverageConjecture 0 := by
  simp [selmerAverageConjecture_iff]

/-- **Conjecture 4 at level one.** The conjecture holds at level one: the average
size of the `1`-Selmer group is `σ(1) = 1`. -/
@[simp]
theorem selmerAverageConjecture_one : SelmerAverageConjecture 1 := by
  rw [selmerAverageConjecture_iff, ArithmeticFunction.sigma_one, Nat.cast_one,
    funext selmerSize_one]
  exact ⟨one_pos, family.hasAverage_const 1⟩

/-! ### Rank thresholds -/

/-- At a positive level `n`, a curve of rank at least `r` has Selmer size at least `n^r`. -/
theorem pow_le_selmerSize_of_le_rank {n r : ℕ} {E : Carrier} (hn : 0 < n) (hE : r ≤ E.rank) :
    (n : ℝ) ^ r ≤ selmerSize n E :=
  (pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) hE).trans
    (pow_rank_le_selmerSize hn E)

/-- **The single-level bound.** If the conjecture holds at level `n`, the upper
density of curves of rank at least `r` is at most `σ(n) / n^r`. -/
theorem SelmerAverageConjecture.upperDensity_ofRankAtLeast_le {n : ℕ}
    (h : SelmerAverageConjecture n) (r : ℕ) :
    family.upperDensity (ofRankAtLeast r) Set.univ ≤
      (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ r := by
  have hn := h.pos
  exact h.hasAverage.upperDensity_le_div (selmerSize_nonneg n) (by positivity)
    fun _ hE ↦ pow_le_selmerSize_of_le_rank hn (mem_ofRankAtLeast.mp hE)

/-- If the conjecture holds at level five, the upper density of curves of rank at least
two is at most `6/25`. -/
example (h : SelmerAverageConjecture 5) :
    family.upperDensity (ofRankAtLeast 2) Set.univ ≤ 6 / 25 := by
  refine (h.upperDensity_ofRankAtLeast_le 2).trans_eq ?_
  norm_num [ArithmeticFunction.sigma_one_apply, Nat.prime_five.divisors]

/-! ### Infinitely many levels

For each admissible level, the single-level bound controls the same real number,
the upper density. The set of admissible levels can be arbitrarily sparse.
It suffices that the bounds tend to zero along this set.
-/

/-- **Bhargava and Shankar, Proposition 5.** If the conjectured Selmer average
holds at every level in an infinite set of positive integers, then rational
elliptic curves of Mordell–Weil rank at least two have density zero when ordered
by naive height. No uniformity in the rates of convergence is required. -/
theorem hasDensity_zero_setOf_two_le_rank_of_selmerAverageConjecture
    {N : Set ℕ} (hN : N.Infinite) (h : ∀ n ∈ N, SelmerAverageConjecture n) :
    family.HasDensity
      {E : Carrier | 2 ≤ Module.finrank ℤ (E.model.baseChange ℚ).toAffine.Point}
      Set.univ 0 := by
  rw [← ofRankAtLeast_eq_setOf]
  -- The divisor estimate gives a common majorant for the single-level bounds.
  let C := ∑' d : ℕ, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hlim : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have hpow := isLittleO_rpow_rpow_atTop (by norm_num : (3 / 2 : ℝ) < 2)
    simpa only [Function.comp_def, Real.rpow_two] using
      ((hpow.const_mul_left C).comp_tendsto tendsto_natCast_atTop_atTop).tendsto_div_nhds_zero
  have hu : family.upperDensity (ofRankAtLeast 2) Set.univ ≤ 0 := by
    apply ge_of_tendsto_of_frequently hlim
    have hfreq : ∃ᶠ n in atTop, n ∈ N := Nat.frequently_atTop_iff_infinite.mpr hN
    refine hfreq.mono fun n hn ↦ ((h n hn).upperDensity_ofRankAtLeast_le 2).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [mul_comm]
    exact sigma_le_rpow_mul_tsum 1 (by norm_num) (by norm_num) n
  have hl := family.lowerDensity_nonneg (ofRankAtLeast 2) Set.univ
  have hle := family.lowerDensity_le_upperDensity (ofRankAtLeast 2) Set.univ
  exact ArithmeticFamily.hasDensity_iff_lowerDensity_eq_and_upperDensity_eq.mpr
    ⟨(hle.trans hu).antisymm hl, hu.antisymm (hl.trans hle)⟩

end TauCeti.EllipticFamily
