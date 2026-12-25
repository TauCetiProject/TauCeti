/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Entire
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Complex.LocalLogDeriv
import TauCeti.Analysis.Meromorphic.Divisor
import TauCeti.Analysis.Meromorphic.FactorizedRational
import TauCeti.Analysis.SpecialFunctions.Log.GrowthScale
import TauCeti.NumberTheory.DirichletCharacter.LFunction.PoleClearedGrowth

/-!
# The level-uniform local expansion of `L′/L(s, χ)`

Let `χ` be a nonprincipal Dirichlet character of level `N`. Fix a real `σ₀ > 1` and
radii `r < r'`. There is a constant `C`, depending only on `σ₀, r, r'` and not on `N` or `χ`,
such that for every centre `s₀` with `Re s₀ = σ₀` and every `s` with `‖s - s₀‖ ≤ r` and
`L(s, χ) ≠ 0`,
`‖L′/L(s, χ) - ∑_{‖ρ - s₀‖ ≤ r'} m(ρ)/(s - ρ)‖ ≤ C log(N (|Im s₀| + 2))`.
The sum runs over every zero `ρ` of `L(s, χ)` in the closed disc, trivial zeros included, weighted
by its analytic order `m(ρ)`. With the same uniformity, the zeros in such a disc, counted with
order, number `O(log(N (|Im s₀| + 2)))`; this count holds for discs centred on any vertical line.

These are the level-uniform zero count and local logarithmic derivative used, for primitive
characters of conductor `N`, in Landau's and Siegel's arguments, in the zero-free regions and in
the explicit formula. The case `N = 1`, where `L(s, χ) = ζ(s)` has a pole, is
`TauCeti.riemannZeta_local_logDeriv`.

## Main results

* `DirichletCharacter.divisor_LFunction_closedBall_apply`: for `χ ≠ 1`, the divisor of
  `L(·, χ)` on a closed disc records the orders of its zeros in the disc.
* `DirichletCharacter.finsum_subtype_LFunction_eq_finsum_divisor`: an order-weighted sum over the
  zeros of `L(·, χ)` in a closed disc is the corresponding divisor sum.
* `DirichletCharacter.exists_sum_divisor_entireLFunction_le`: for every character of level `q`,
  the zeros of the pole-cleared L-function in a closed disc of fixed radius centred on a line
  `Re z = σ` number `O(log(q (|Im z| + 2)))`.
* `DirichletCharacter.re_lt_one_of_divisor_entireLFunction_ne_zero`: every point of the divisor
  of the pole-cleared L-function lies left of `Re s = 1`.
* `TauCeti.exists_norm_LFunction_le_rpow_mul`: on discs centred on a line `Re s₀ = σ₀ > 1`,
  `‖L(w, χ)‖ ≤ (N (|Im s₀| + 2)) ^ D ‖L(s₀, χ)‖`, uniformly in `N` and `χ`.
* `TauCeti.exists_finsum_analyticOrderAt_LFunction_le`: the zeros of `L(·, χ)` in a closed disc
  of fixed radius centred on a line `Re s₀ = σ₀` number `O(log(N (|Im s₀| + 2)))`.
* `TauCeti.entireLFunction_local_logDeriv`: the local expansion of `E_χ′/E_χ(s)` for every
  character, principal or not.
* `Real.exists_norm_logDeriv_entireLFunction_sub_div_le_of_separation`: for every character,
  `E_χ′/E_χ(s) - m/(s - β) = O((1 + δ⁻¹) log(N (|Im s₀| + 2)))` for `s` in a disc about `s₀` with
  `Re s₀ = σ₀`, at distance at least `δ > 0` from the zeros other than `β` of `E_χ` in a larger
  disc, where `m` is the order of `E_χ` at `β`, or `0` if `β` is outside the larger disc.
* `Real.exists_norm_logDeriv_entireLFunction_le_of_separation`: for every character,
  `E_χ′/E_χ(s) = O((1 + δ⁻¹) log(N (|Im s₀| + 2)))` for `s` in a disc about `s₀` with
  `Re s₀ = σ₀`, at distance at least `δ > 0` from the zeros of `E_χ` in a larger disc.
* `TauCeti.LFunction_local_logDeriv`: the local expansion of `L′/L(s, χ)`.

## Implementation notes

For `χ ≠ 1` the function `L(·, χ)` is entire and equals `DirichletCharacter.entireLFunction`, so
the relative growth bound `TauCeti.exists_norm_LFunction_le_rpow_mul` is the nonprincipal case of
the level-uniform bound `TauCeti.exists_norm_entireLFunction_le_rpow_mul` for all characters.
Jensen's bound `AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset` on a larger disc
about `2 + i Im z` counts the zeros of the pole-cleared L-function, and Landau's local lemma, in
the uniform form `TauCeti.exists_norm_logDeriv_sub_finsum_divisor_le`, on the discs of radii `r'`
and `r' + 1` gives the expansion. The divisor translations are instances of
`AnalyticOnNhd.divisor_closedBall_apply` and `AnalyticOnNhd.finsum_subtype_eq_finsum_divisor`.

The bound `Real.exists_norm_logDeriv_entireLFunction_sub_div_le_of_separation` combines the local
expansion with the zero count divided by the separation. At `β = s` the term `m/(s - β)` is `0`,
which gives `Real.exists_norm_logDeriv_entireLFunction_le_of_separation`. The bound
`TauCeti.exists_norm_logDeriv_LFunction_le_of_ordinate_separation`, for primitive `χ ≠ 1` and
`|Im s|` separated from the absolute ordinates of the nontrivial zeros, is derived from the latter.

## References

* D. Koukoulopoulos, *The Distribution of Prime Numbers*, Lemma 8.6, pp.90–91, and Lemmas 11.2
  and 11.4, pp.113–115.
* H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 16.
-/

public section

open Complex Metric Set

namespace DirichletCharacter

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

/-- For a nonprincipal character `χ`, the divisor of the entire function `L(·, χ)` on a closed
disc is the analytic order of `L(·, χ)` at its zeros in the disc, and zero elsewhere. -/
theorem divisor_LFunction_closedBall_apply (hχ : χ ≠ 1) (s₀ ρ : ℂ) (r : ℝ) :
    MeromorphicOn.divisor χ.LFunction (closedBall s₀ r) ρ =
      if ‖ρ - s₀‖ ≤ r ∧ χ.LFunction ρ = 0 then ((analyticOrderAt χ.LFunction ρ).toNat : ℤ)
      else 0 :=
  AnalyticOnNhd.divisor_closedBall_apply (fun _ _ ↦ χ.analyticAt_LFunction (.inr hχ)) ρ

/-- For a nonprincipal character `χ`, a sum over the zeros of `L(·, χ)` in a closed disc, each
weighted by its analytic order, is the corresponding sum against the divisor of `L(·, χ)` on that
disc. -/
theorem finsum_subtype_LFunction_eq_finsum_divisor {R : Type*} [Ring R] (hχ : χ ≠ 1) (s₀ : ℂ)
    (r : ℝ) (w : ℂ → R) :
    ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r ∧ χ.LFunction z = 0},
        ((analyticOrderAt χ.LFunction ρ.val).toNat : R) * w ρ.val =
      ∑ᶠ ρ, (MeromorphicOn.divisor χ.LFunction (closedBall s₀ r) ρ : R) * w ρ :=
  AnalyticOnNhd.finsum_subtype_eq_finsum_divisor (fun _ _ ↦ χ.analyticAt_LFunction (.inr hχ)) w

/-- **Level-uniform count of zeros in discs, for all characters.** On a closed disc of fixed
radius centred on any fixed vertical line, the number of zeros, counted with multiplicity, of the
pole-cleared L-function is at most `C log(q (|Im z| + 2))`, uniformly in the ambient level `q`
and the character. The divisor counts the zeros of the deleted Euler factors and has no
contribution from the pole at `1`. -/
theorem exists_sum_divisor_entireLFunction_le (σ b : ℝ) :
    ∃ C : ℝ, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ}, z.re = σ →
      ((∑ᶠ ρ, MeromorphicOn.divisor χ.entireLFunction (closedBall z b) ρ : ℤ) : ℝ) ≤
        C * Real.log (q * (|z.im| + 2)) := by
  let r := max 1 b + |σ - 2|
  obtain ⟨D, hD⟩ := TauCeti.exists_norm_entireLFunction_le_rpow_mul one_lt_two (r + 1)
  refine ⟨D / Real.log ((r + 1) / r), fun {q} _ χ {z} hz ↦ ?_⟩
  let c : ℂ := 2 + z.im * I
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = z.im := by simp [c]
  have hr : 0 < r := by dsimp [r]; linarith [le_max_left (1 : ℝ) b, abs_nonneg (σ - 2)]
  have hsub : closedBall z b ⊆ closedBall c r := closedBall_subset_closedBall' (by
    rw [Complex.dist_of_im_eq hcim.symm, hz, hc, Real.dist_eq]
    exact add_le_add (le_max_right 1 b) le_rfl)
  have h := AnalyticOnNhd.sum_divisor_le_log_div_log_of_closedBall_subset
    (fun w _ ↦ χ.analyticAt_entireLFunction w) hr (lt_add_one r)
    (χ.entireLFunction_ne_zero_of_one_le_re (by simp [hc]))
    (fun w hw ↦ hD χ hc (mem_sphere_iff_norm.mp hw).le) hsub
  have hpos : 0 < (q : ℝ) * (|c.im| + 2) := by have := NeZero.pos q; positivity
  rw [Real.log_rpow hpos, hcim] at h
  exact h.trans_eq (by ring)

/-- Every point counted by the divisor of the pole-cleared L-function lies strictly
left of the line `Re s = 1`. In particular the pole at `1` contributes no zero. -/
theorem re_lt_one_of_divisor_entireLFunction_ne_zero {U : Set ℂ} {ρ : ℂ}
    (hρ : MeromorphicOn.divisor χ.entireLFunction U ρ ≠ 0) : ρ.re < 1 := by
  by_contra! h
  exact hρ ((χ.analyticAt_entireLFunction ρ).divisor_apply_eq_zero
    (χ.entireLFunction_ne_zero_of_one_le_re h))

end DirichletCharacter

open DirichletCharacter

namespace TauCeti

/-- **Level-uniform relative growth on discs.** For real `σ₀ > 1` and a radius `R` there is
an exponent `D` such that every nonprincipal Dirichlet character `χ` of level `N`
satisfies `‖L(w, χ)‖ ≤ (N (|Im s₀| + 2)) ^ D ‖L(s₀, χ)‖` for every centre `s₀` with
`Re s₀ = σ₀` and every `w` with `‖w - s₀‖ ≤ R`. The exponent depends on `σ₀` and `R` alone. -/
theorem exists_norm_LFunction_le_rpow_mul {σ₀ : ℝ} (hσ₀ : 1 < σ₀) (R : ℝ) :
    ∃ D : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ w : ℂ, s₀.re = σ₀ → ‖w - s₀‖ ≤ R →
        ‖χ.LFunction w‖ ≤ (N * (|s₀.im| + 2)) ^ D * ‖χ.LFunction s₀‖ := by
  obtain ⟨D, hD⟩ := exists_norm_entireLFunction_le_rpow_mul hσ₀ R
  refine ⟨D, fun N _ χ hne s₀ w hs₀ hw ↦ ?_⟩
  simpa only [entireLFunction_of_ne_one hne] using hD χ hs₀ hw

/-- **Level-uniform count of zeros in discs.** For real `σ₀` and `r` there is a constant `C`
such that for every nonprincipal Dirichlet character `χ` of level `N` and every
centre `s₀` with `Re s₀ = σ₀`, the zeros of `L(·, χ)` in the closed disc of radius `r` about `s₀`,
counted with analytic order, number at most `C log(N (|Im s₀| + 2))`. -/
theorem exists_finsum_analyticOrderAt_LFunction_le (σ₀ r : ℝ) :
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ : ℂ, s₀.re = σ₀ →
        ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r ∧ χ.LFunction z = 0},
            ((analyticOrderAt χ.LFunction ρ.val).toNat : ℝ) ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨C, hC⟩ := exists_sum_divisor_entireLFunction_le σ₀ r
  refine ⟨C, fun N _ χ hne s₀ hs₀ ↦ ?_⟩
  have hsum := χ.finsum_subtype_LFunction_eq_finsum_divisor (R := ℝ) hne s₀ r fun _ ↦ 1
  simp only [mul_one] at hsum
  have hcast := map_finsum (Int.castRingHom ℝ)
    ((MeromorphicOn.divisor χ.LFunction (closedBall s₀ r)).finiteSupport (isCompact_closedBall _ _))
  simp only [eq_intCast] at hcast
  rw [hsum, ← hcast, ← entireLFunction_of_ne_one hne]
  exact hC χ hs₀

/-- **The level-uniform local expansion of `E_χ′/E_χ`.** For real `σ₀ > 1` and radii `r < r'`
there is a constant `C` such that for every Dirichlet character `χ` of level `N`, principal or not,
every `s₀` with `Re s₀ = σ₀` and every `s` with `‖s - s₀‖ ≤ r` and `E_χ(s) ≠ 0`, the logarithmic
derivative of the pole-cleared L-function `E_χ` at `s` differs from `∑ m(ρ)/(s - ρ)` over the
zeros `ρ` of `E_χ` with `‖ρ - s₀‖ ≤ r'`, the order `m(ρ)` read off the divisor of `E_χ` on that
disc, by at most `C log(N (|Im s₀| + 2))`. The constant depends on `σ₀, r, r'` alone. -/
theorem entireLFunction_local_logDeriv {σ₀ r r' : ℝ} (hσ₀ : 1 < σ₀) (hrr' : r < r') :
    ∃ C : ℝ, ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s₀ s : ℂ}, s₀.re = σ₀ →
      ‖s - s₀‖ ≤ r → χ.entireLFunction s ≠ 0 →
        ‖logDeriv χ.entireLFunction s -
            ∑ᶠ ρ, (MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ r') ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨D, hD⟩ := exists_norm_entireLFunction_le_rpow_mul hσ₀ (r' + 1)
  obtain ⟨A, hA⟩ := exists_norm_logDeriv_sub_finsum_divisor_le hrr' (lt_add_one r')
  refine ⟨A * D, fun {N} _ χ {s₀ s} hs₀ hs hE ↦ ?_⟩
  have hX : 0 < (N : ℝ) * (|s₀.im| + 2) := by have := NeZero.pos N; positivity
  have key := hA (fun w _ ↦ χ.analyticAt_entireLFunction w)
    (fun w hw ↦ hD χ hs₀ (by rw [mem_sphere, dist_eq_norm] at hw; exact hw.le))
    (χ.entireLFunction_ne_zero_of_one_le_re (by linarith)) hs hE
  rw [Real.log_rpow hX] at key
  exact key.trans_eq (by ring)

/-- The case `σ₀ = 2` of
`Real.exists_norm_logDeriv_entireLFunction_sub_div_le_of_separation`. -/
private theorem exists_norm_logDeriv_entireLFunction_sub_div_le_of_re_eq_two {r r' : ℝ}
    (hrr' : r < r') :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s₀ s β : ℂ} {δ : ℝ},
      s₀.re = 2 → ‖s - s₀‖ ≤ r → 0 < δ →
      (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ r' → χ.entireLFunction ρ = 0 → ρ ≠ β → δ ≤ ‖s - ρ‖) →
        ‖logDeriv χ.entireLFunction s -
            (MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ r') β : ℂ) / (s - β)‖ ≤
          C * (1 + δ⁻¹) * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨A, hA⟩ := entireLFunction_local_logDeriv one_lt_two hrr'
  obtain ⟨B, hB⟩ := exists_sum_divisor_entireLFunction_le 2 r'
  let M := max 1 (max A B)
  refine ⟨M, by positivity, fun {N} _ χ {s₀ s β δ} hs₀ hs hδ hsep ↦ ?_⟩
  let L := Real.log (N * (|s₀.im| + 2))
  have hL : 0 ≤ L :=
    Real.log_mul_add_two_nonneg (Nat.one_le_cast.mpr NeZero.one_le) (abs_nonneg _)
  by_cases hE : χ.entireLFunction s = 0
  · -- The separation forces `s = β`, and both terms on the left are `0`.
    have hsβ : s = β := by_contra fun h ↦
      hδ.not_ge (by simpa using hsep s (hs.trans hrr'.le) hE h)
    rw [logDeriv_apply, hE, hsβ, sub_self, div_zero, div_zero, sub_zero, norm_zero]
    positivity
  let D := MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ r')
  have hfin := D.finiteSupport (isCompact_closedBall s₀ r')
  have hsum : ‖∑ᶠ ρ, (D ρ : ℂ) / (s - ρ) - (D β : ℂ) / (s - β)‖ ≤ (∑ᶠ ρ, D ρ : ℤ) / δ := by
    have hcast := map_finsum (Int.castRingHom ℝ) hfin
    simp only [eq_intCast] at hcast
    rw [hcast]
    exact norm_finsum_div_sub_sub_div_sub_le
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg fun w _ ↦ χ.analyticAt_entireLFunction w)
      hfin hδ fun ρ hρ ↦ hsep ρ (mem_closedBall_iff_norm.mp (D.supportWithinDomain hρ))
        ((χ.analyticAt_entireLFunction ρ).apply_eq_zero_of_divisor_ne_zero hρ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <| (add_le_add (hA χ hs₀ hs hE)
    (hsum.trans (div_le_div_of_nonneg_right (hB χ hs₀) hδ.le))).trans ?_
  calc A * L + B * L / δ = A * L + B * (δ⁻¹ * L) := by ring
    _ ≤ M * L + M * (δ⁻¹ * L) := by gcongr <;> simp [M]
    _ = M * (1 + δ⁻¹) * L := by ring

/-- **`E_χ′/E_χ` near one possible zero.** For real `σ₀` and radii `r < r'` there is a constant
`C > 0` such that for every Dirichlet character `χ` of level `N`, principal or not, every `s₀` with
`Re s₀ = σ₀`, every `β`, every `δ > 0` and every `s` with `‖s - s₀‖ ≤ r` at distance at least `δ`
from each zero `ρ ≠ β` of the pole-cleared L-function `E_χ` with `‖ρ - s₀‖ ≤ r'`,
`‖E_χ′/E_χ(s) - m/(s - β)‖ ≤ C (1 + δ⁻¹) log(N (|Im s₀| + 2))`. Here `m` is the order of `E_χ` at
`β` if `‖β - s₀‖ ≤ r'`, and `0` otherwise, read off the divisor of `E_χ` on that disc. A quotient
with denominator `0` is `0`. The constant depends on `σ₀, r, r'` alone. -/
theorem _root_.Real.exists_norm_logDeriv_entireLFunction_sub_div_le_of_separation (σ₀ : ℝ)
    {r r' : ℝ} (hrr' : r < r') :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s₀ s β : ℂ} {δ : ℝ},
      s₀.re = σ₀ → ‖s - s₀‖ ≤ r → 0 < δ →
      (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ r' → χ.entireLFunction ρ = 0 → ρ ≠ β → δ ≤ ‖s - ρ‖) →
        ‖logDeriv χ.entireLFunction s -
            (MeromorphicOn.divisor χ.entireLFunction (closedBall s₀ r') β : ℂ) / (s - β)‖ ≤
          C * (1 + δ⁻¹) * Real.log (N * (|s₀.im| + 2)) := by
  -- Recentre at `c = 2 + i Im s₀`, where the discs about `s₀` lie in discs larger by `|σ₀ - 2|`.
  obtain ⟨C, hC₀, hC⟩ := exists_norm_logDeriv_entireLFunction_sub_div_le_of_re_eq_two
    (add_lt_add_left hrr' |σ₀ - 2|)
  have hκ : 0 < (r' - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hrr')
  refine ⟨C * (1 + (r' - r)⁻¹), by positivity, fun {N} _ χ {s₀ s β δ} hs₀ hs hδ hsep ↦ ?_⟩
  let c : ℂ := 2 + s₀.im * I
  have hc : c.re = 2 := by simp [c]
  have hcim : c.im = s₀.im := by simp [c]
  have hball {z : ℂ} {b : ℝ} (hz : ‖z - s₀‖ ≤ b) : ‖z - c‖ ≤ b + |σ₀ - 2| :=
    (norm_sub_le_norm_sub_add_norm_sub z s₀ c).trans <| add_le_add hz <| by
      rw [← dist_eq_norm, Complex.dist_of_im_eq hcim.symm, hs₀, hc, Real.dist_eq]
  -- Zeros outside the disc of radius `r'` about `s₀` are at distance at least `r' - r` from `s`.
  let d := min δ (r' - r)
  have hd : 0 < d := lt_min hδ (sub_pos.mpr hrr')
  have hdist {ρ : ℂ} (hρ : χ.entireLFunction ρ = 0) (h : ‖ρ - s₀‖ ≤ r' → ρ ≠ β) :
      d ≤ ‖s - ρ‖ := by
    rcases le_or_gt ‖ρ - s₀‖ r' with hr | hr
    · exact (min_le_left _ _).trans (hsep ρ hr hρ (h hr))
    · refine (min_le_right _ _).trans ?_
      linarith [norm_sub_le_norm_sub_add_norm_sub ρ s s₀, norm_sub_rev ρ s]
  have hd' : d⁻¹ ≤ δ⁻¹ + (r' - r)⁻¹ := by
    rcases min_choice δ (r' - r) with h | h <;> simp only [d, h] <;> linarith [inv_pos.mpr hδ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (?_ : C * (1 + d⁻¹) ≤ _)
    (Real.log_mul_add_two_nonneg (Nat.one_le_cast.mpr NeZero.one_le) (abs_nonneg _)))
  · have hm (U : Set ℂ) : MeromorphicOn χ.entireLFunction U :=
      fun w _ ↦ (χ.analyticAt_entireLFunction w).meromorphicAt
    by_cases hβ : β ∈ closedBall s₀ r'
    · have h := hC χ (β := β) hc (hball hs) hd fun ρ _ hρ hne ↦ hdist hρ fun _ ↦ hne
      rwa [(hm _).divisor_apply (mem_closedBall_iff_norm.mpr
        (hball (mem_closedBall_iff_norm.mp hβ))), ← (hm _).divisor_apply hβ, hcim] at h
    · -- The divisor vanishes at `β`, and no zero in the disc about `s₀` equals `β`.
      have h := hC χ (β := s) hc (hball hs) hd fun ρ _ hρ _ ↦ hdist hρ fun hr hne ↦
        hβ (hne ▸ mem_closedBall_iff_norm.mpr hr)
      rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hβ]
      simpa only [sub_self, div_zero, sub_zero, Int.cast_zero, zero_div, hcim] using h
  · rw [mul_assoc]
    gcongr
    linarith [mul_nonneg hκ.le (inv_pos.mpr hδ).le]

/-- **`E_χ′/E_χ` at points separated from the zeros.** For real `σ₀` and radii `r < r'` there is
a constant `C > 0` such that for every Dirichlet character `χ` of level `N`, principal or not, every
`s₀` with `Re s₀ = σ₀`, every `δ > 0` and every `s` with `‖s - s₀‖ ≤ r` at distance at least `δ`
from each zero `ρ` of the pole-cleared L-function `E_χ` with `‖ρ - s₀‖ ≤ r'`, `E_χ(s) ≠ 0` and
`‖E_χ′/E_χ(s)‖ ≤ C (1 + δ⁻¹) log(N (|Im s₀| + 2))`. The constant depends on `σ₀, r, r'` alone. For
`χ ≠ 1` the function `E_χ` is `L(·, χ)`. -/
theorem _root_.Real.exists_norm_logDeriv_entireLFunction_le_of_separation (σ₀ : ℝ) {r r' : ℝ}
    (hrr' : r < r') :
    ∃ C > (0 : ℝ), ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s₀ s : ℂ} {δ : ℝ},
      s₀.re = σ₀ → ‖s - s₀‖ ≤ r → 0 < δ →
      (∀ ρ : ℂ, ‖ρ - s₀‖ ≤ r' → χ.entireLFunction ρ = 0 → δ ≤ ‖s - ρ‖) →
      χ.entireLFunction s ≠ 0 ∧
        ‖logDeriv χ.entireLFunction s‖ ≤ C * (1 + δ⁻¹) * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨C, hC₀, hC⟩ :=
    Real.exists_norm_logDeriv_entireLFunction_sub_div_le_of_separation σ₀ hrr'
  refine ⟨C, hC₀, fun {N} _ χ {s₀ s δ} hs₀ hs hδ hsep ↦
    ⟨fun h ↦ hδ.not_ge (by simpa using hsep s (hs.trans hrr'.le) h), ?_⟩⟩
  simpa only [sub_self, div_zero, sub_zero] using
    hC χ (β := s) hs₀ hs hδ fun ρ hρ h _ ↦ hsep ρ hρ h

/-- **The level-uniform local expansion of `L′/L`.** For real `σ₀ > 1` and radii `r < r'`
there is a constant `C` such that for every nonprincipal Dirichlet character `χ` of
level `N`, every `s₀` with `Re s₀ = σ₀` and every `s` with `‖s - s₀‖ ≤ r` and `L(s, χ) ≠ 0`,
`L′/L(s, χ)` differs from `∑ m(ρ)/(s - ρ)` over the zeros `ρ` of `L(·, χ)` with
`‖ρ - s₀‖ ≤ r'`, counted with analytic order `m(ρ)`, by at most `C log(N (|Im s₀| + 2))`. The
constant depends on `σ₀, r, r'` alone. -/
theorem LFunction_local_logDeriv {σ₀ r r' : ℝ} (hσ₀ : 1 < σ₀) (hrr' : r < r') :
    ∃ C : ℝ, ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ s₀ s : ℂ, s₀.re = σ₀ → ‖s - s₀‖ ≤ r → χ.LFunction s ≠ 0 →
        ‖deriv χ.LFunction s / χ.LFunction s -
            ∑ᶠ ρ : {z : ℂ // ‖z - s₀‖ ≤ r' ∧ χ.LFunction z = 0},
              ((analyticOrderAt χ.LFunction ρ.val).toNat : ℂ) / (s - ρ.val)‖ ≤
          C * Real.log (N * (|s₀.im| + 2)) := by
  obtain ⟨C, hC⟩ := entireLFunction_local_logDeriv hσ₀ hrr'
  refine ⟨C, fun N _ χ hne s₀ s hs₀ hs hL ↦ ?_⟩
  have hsum := χ.finsum_subtype_LFunction_eq_finsum_divisor (R := ℂ) hne s₀ r' fun ρ ↦ 1 / (s - ρ)
  simp only [mul_one_div] at hsum
  have h := hC χ hs₀ hs (by rwa [entireLFunction_of_ne_one hne])
  rwa [entireLFunction_of_ne_one hne, logDeriv_apply, ← hsum] at h

end TauCeti
